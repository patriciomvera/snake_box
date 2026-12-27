import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s31814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 7046750245) (lf 963880281084444744) (lf 7046750245) (lf 7046750245)) (node (lf 7047028807) (lf 900819986267308086) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1130537662727225452) (lf 15638257865) (lf 15638257865))) (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 532527) (lf 7822284264148849655836) (lf 532527) (lf 532527)) (node (lf 61028197523471) (lf 1044920334828765192) (lf 61028197523471) (lf 61028197523471)) (node (lf 958517) (lf 8559964867118130970636) (lf 958517) (lf 958517))) (node (node (lf 79724190736521) (lf 1008905283517022260) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 963875879145439262) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1044920335634071572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 6789149499130388987926) (lf 3187075) (lf 3187075))) (node (node (lf 1515657) (lf 85771571281948) (lf 1515657) (lf 1515657)) (node (lf 17114341567) (lf 7896017207143898185774) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 891813891691561016) (lf 17248821469) (lf 17248821469)) (node (lf 3375425) (lf 7674728341350577111096) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 9664225310) (lf 1597575) (lf 1597575)) (node (lf 7046897673) (lf 1144031962760986710) (lf 7046897673) (lf 7046897673)) (node (lf 128107132035271) (lf 7896125303430559924288) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 9002641686692668473352) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 13086867486) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 1144000075715428380) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 738675560435449868) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 8560172032700990390284) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570224147) (lf 954868679756480547) (lf 5570224147) (lf 5570224147)) (node (lf 417835) (lf 963886874261880862) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 1062934734277804054) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 1153012775078117412) (lf 3326217) (lf 3326217))) (node (node (lf 52228882882575) (lf 139647641436190) (lf 52228882882575) (lf 52228882882575)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 936856485035114564) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 9003056044246666379320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 10939924558) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 6715389547731715719196) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 963880277192065096) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 918828887084204067) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 1008900880973791262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433429) (lf 1130534357749841932) (lf 7852433429) (lf 7852433429)) (node (lf 7986913385) (lf 7231952417295469838350) (lf 7986913385) (lf 7986913385))) (node (node (lf 12147990677) (lf 112163272900684) (lf 12147990677) (lf 12147990677)) (node (lf 2056347) (lf 7822230229749414133804) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 1044925283906158628) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 9002947946860493013028) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 918829991159496750) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 8265105211006091182126) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1130531063107223622) (lf 7852564549) (lf 7852564549)) (node (lf 3342681) (lf 9002947964452679057476) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617368583) (lf 774708756574732316) (lf 2617368583) (lf 2617368583)) (node (lf 7449468971) (lf 7895990175650529263644) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 698136016694919176) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723298000) (lf 1153030365385375752) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7527046286980976582788) (lf 918829986595848227) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015777091751) (lf 98961281417246) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667591) (lf 1044920335231418382) (lf 7986667591) (lf 7986667591)) (node (lf 2089087) (lf 8560117993903508357140) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 963886879429279828) (lf 12282159251) (lf 12282159251)) (node (lf 12685058205) (lf 9371846803936382615596) (lf 12685058205) (lf 12685058205)) (node (lf 6510338127) (lf 1130512369261789222) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 1153022670817132582) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 918834389206007862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 7896107282434980642868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1130537660848177232) (lf 7449927751) (lf 7449927751)) (node (lf 3244397) (lf 1153055658313941062) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 3825524745) (lf 954875280852942924) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 1008906378532208694) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 1099009161364930670) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004103) (lf 1144021518205829148) (lf 13490004103) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 7527172387765978988572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 1071941932593037320) (lf 53331750412365) (lf 53331750412365)) (node (lf 134706483601589) (lf 9002749775282748817420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697059465) (lf 864791194952532022) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543159) (lf 109956397858846) (lf 4362543159) (lf 4362543159)) (node (lf 6510272585) (lf 1071941933398343700) (lf 6510272585) (lf 6510272585)) (node (lf 3260675) (lf 9002839852772854530070) (lf 3260675) (lf 3260675))) (node (node (lf 253979) (lf 1144000076923781148) (lf 253979) (lf 253979)) (node (lf 1144019871287656622) (lf 7379517380278345973806) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 876645) (lf 1044936279022436408) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 9002893914660080746552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 95668451541038) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 810733698323562524) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 963875879145553984) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 8559928836122088685576) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 123156241842206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 8265105201110486532124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 828747552983023628) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 9076842996352382992396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46731190509587) (lf 1008911876090232867) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548459) (lf 1144037459110920222) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130538756467507222) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 8707691955289546227748) (lf 3162383) (lf 3162383))) (node (node (lf 1286289) (lf 864785696119324716) (lf 1286289) (lf 1286289)) (node (lf 1663171) (lf 7822320302841473335342) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062957274601717828) (lf 1990891) (lf 1990891)) (node (lf 3490125) (lf 1153051259327840312) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 116559172468820) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 774704903049543708) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 8265096218100487585864) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 7231952413996934955016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293082253) (lf 94568939372588) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 864786790262095902) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1130485979371716622) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986815033) (lf 8560172033800502018062) (lf 7986815033) (lf 7986815033))) (node (node (lf 14295670933) (lf 1008918477656555596) (lf 14295670933) (lf 14295670933)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 9003056033251550101540) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 1008901983707070510) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 7896026217641687826484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1098987171132375110) (lf 16443580645) (lf 16443580645)) (node (lf 3539291) (lf 9076843027138708570180) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 864780749122306076) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 7379508363183486566428) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 738675560167014408) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 1153035862943596552) (lf 1990771) (lf 1990771))) (node (node (lf 25840603750407) (lf 954858784151683107) (lf 25840603750407) (lf 25840603750407)) (node (lf 100617327796375) (lf 1144013269854748702) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 1153022669609173012) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14429905047) (lf 1144030862041055299) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 8265060173910305767468) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 3162419) (lf 8560226090190170095654) (lf 3162419) (lf 3162419))) (node (node (lf 100617059360903) (lf 1008906381753581622) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 1008905279020580916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 1062977065811017832) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 1153055658985029712) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 303113) (lf 116557896908878) (lf 303113) (lf 303113)) (node (lf 57729259970569) (lf 7527172407557188288576) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 140754334629998) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490069641) (lf 98966985670686) (lf 13490069641) (lf 13490069641)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 1513254010252525640) (lf 1107970729612066824) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 134706416484532) (lf 9002758782482003574796) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 14026940557) (lf 1144014371850010678) (lf 14026940557) (lf 14026940557)) (node (lf 466997) (lf 1144024264971190302) (lf 466997) (lf 466997)) (node (lf 794709) (lf 747682760361295894) (lf 794709) (lf 794709)) (node (lf 3350935) (lf 8707908120375079010326) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 100065222246430) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 7896026214343152943150) (lf 141300197744825) (lf 141300197744825)) (node (lf 843811) (lf 1071957876786708536) (lf 843811) (lf 843811)) (node (lf 3260741) (lf 8560181064089500958776) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 100066498052150) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 918820090991067164) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 8265096213702441074752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324303) (lf 7674584199774221926408) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 24740957888517) (lf 139646432993310) (lf 24740957888517) (lf 24740957888517)) (node (lf 103916265447589) (lf 810742494416699422) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 891797947766325260) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323383) (lf 1153055654421626892) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10182981059645553156114) (lf 918844280247222307) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564843) (lf 7527055302971760164908) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 7674728330355460833316) (lf 3277077) (lf 3277077))) (node (node (lf 1581201) (lf 954857688666898476) (lf 1581201) (lf 1581201)) (node (lf 97926681115943860034904130) (lf 7822338317239982850094) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1098986071620747332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244369) (lf 1153055657374416952) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 117657408553027) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 9371720694350722990108) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 963886874261880910) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 1153022668803866632) (lf 17248936169) (lf 17248936169))) (node (node (lf 112710479093893) (lf 1008913530458210348) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 954858784151683102) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 828747553117241358) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 860217) (lf 1153052356020912142) (lf 860217) (lf 860217))) (node (node (lf 117110136283269) (lf 116553870327875) (lf 117110136283269) (lf 117110136283269)) (node (lf 499765) (lf 7822284272944942678060) (lf 499765) (lf 499765)) (node (lf 15101305045) (lf 1130538757407031332) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 1153055656032239652) (lf 3473695) (lf 3473695))) (node (node (lf 99517413499013) (lf 918833289694380084) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 864790089736650804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 140754334302278) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 8560226107782356140102) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 918820090991370268) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 8264952078723155656732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 828747552714588168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 9076842994153359736840) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961593105863866925062) (lf 1008901980485607470) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135801968320663) (lf 954863182198259742) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1130493676355878932) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 1153035863748902932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10134659209) (lf 85771570888732) (lf 10134659209) (lf 10134659209)) (node (lf 4228309039) (lf 1008900880974069804) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130534359494672422) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 8707908129171172032550) (lf 3424565) (lf 3424565))) (node (node (lf 819750800901554310) (lf 105562780581952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 9371954894725486215220) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1099005862830047336) (lf 16577847527) (lf 16577847527)) (node (lf 3408249) (lf 1153056760107286632) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 89620667826204) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 963886878154211412) (lf 7046733833) (lf 7046733833)) (node (lf 7047028745) (lf 8265042170506912530496) (lf 7047028745) (lf 7047028745)) (node (lf 7315742797) (lf 6124949611188743929864) (lf 7315742797) (lf 7315742797))) (node (node (lf 2885787659) (lf 105557613084702) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 9371864809538799108124) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 698136016963354636) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 8560117989505461846028) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 918839882200670272) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1144026463994478622) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 891797948437413910) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 9664315422) (lf 10537312397) (lf 10537312397)) (node (lf 1153027620231151800) (lf 7527136368864564609070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 140749837656120) (lf 1925349) (lf 1925349)) (node (lf 3211591) (lf 8707800052675719594040) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 109964250185800) (lf 1409392645) (lf 1409392645)) (node (lf 3020251149) (lf 1008892084880654364) (lf 3020251149) (lf 3020251149)) (node (lf 1044949476249731208) (lf 918844280381472840) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503516619794991923246) (lf 1153011673687425032) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797121271134789636) (lf 878300894926897196) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 103915996881045) (lf 918828887084204062) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 1144050111280365750) (lf 6789149494732342476814) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12147925139) (lf 963880282359513160) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 8707755005684329529380) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 810743600102408238) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 1008901980485697582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 140754334285892) (lf 7047258181) (lf 7047258181)) (node (lf 3342675) (lf 9002902928456405270596) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1543577607) (lf 123158389719136) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 7379481341585722294300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 1144037459110920270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709713) (lf 9002893888271801679880) (lf 15906709713) (lf 15906709713))) (node (node (lf 7526974222789667537028) (lf 864786790262095907) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 819754091852234782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 891797947900542990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 6789149498030877360148) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 117660831105102) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 7527172396562072010796) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 1130504672680280102) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 8560118003799113007142) (lf 3227941) (lf 3227941))) (node (node (lf 810742502000967812) (lf 1008905282241953844) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834057990151) (lf 9371810779537410097204) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 1130533262801600592) (lf 15369543845) (lf 15369543845)) (node (lf 3195235) (lf 8707908146763358076998) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 954848888547205148) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 8264961085922410414108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806791) (lf 891797947497889800) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 1153051256106614792) (lf 2007157) (lf 2007157))) (node (node (lf 79174434898054) (lf 864790095440904244) (lf 79174434898054) (lf 79174434898054)) (node (lf 9076626847213796245654) (lf 900825483422728222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 1130511268542185492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067201) (lf 9076861015148939018260) (lf 17249067201) (lf 17249067201))) (node (node (lf 12416376969) (lf 819740903752515612) (lf 12416376969) (lf 12416376969)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 140748629696550) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 9076861025044543668262) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707295297670) (lf 1144019868133081152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 7822284278442500816950) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 140754334580840) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 1153056760912593012) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 466983) (lf 1008916277358231624) (lf 466983) (lf 466983)) (node (lf 4899528713) (lf 7896107283534492270646) (lf 4899528713) (lf 4899528713)) (node (lf 15638241481) (lf 1108015261108060268) (lf 15638241481) (lf 15638241481))) (node (node (lf 1188989884648439812) (lf 1008895937198424092) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 532525) (lf 7896071240443822080028) (lf 532525) (lf 532525)) (node (lf 100948774286038799349235726) (lf 1130531058946473992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852433461) (lf 6125057699778824273932) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956877) (lf 1008905279020490804) (lf 9731956877) (lf 9731956877)) (node (lf 3825655861) (lf 1008911876090232862) (lf 3825655861) (lf 3825655861)) (node (lf 6510272597) (lf 1130531059751780372) (lf 6510272597) (lf 6510272597)) (node (lf 3195139) (lf 8560036930209727168534) (lf 3195139) (lf 3195139))) (node (node (lf 101165137297544) (lf 954848892573876252) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 1130512370469748792) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 8560172056890246201400) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 94568939913260) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1144037460319125600) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8265060184905422045248) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 1152998479547695112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 116559171977246) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 7896161312436369653788) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 1130493675819008012) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 8707754992490189996044) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 954868685058244672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455200006170) (lf 1008922871206674462) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810635) (lf 1071941933532561430) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 7231952429390097743908) (lf 3195149) (lf 3195149))) (node (node (lf 10551960965571011592206) (lf 783720902826508332) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 9371810776238875213870) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130517868833275972) (lf 1990887) (lf 1990887)) (node (lf 3293515) (lf 9076843020541638803512) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 9664315459) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 7084324429206577840156) (lf 7315234829) (lf 7315234829)) (node (lf 15772246155) (lf 1008916274136858696) (lf 15772246155) (lf 15772246155)) (node (lf 17114718383) (lf 8707610875103090622472) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 1144008871808172062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 1130537656284774412) (lf 51132995510293) (lf 51132995510293)) (node (lf 974965) (lf 8560117990604973473806) (lf 974965) (lf 974965))) (node (node (lf 14295474325) (lf 954875276826345539) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794717) (lf 1130531060825522212) (lf 794717) (lf 794717)) (node (lf 3440925) (lf 9076734923155465437220) (lf 3440925) (lf 3440925))) (node (node (lf 1351843) (lf 95667175931950) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 9371954891426951331886) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1062958374113345606) (lf 7852564517) (lf 7852564517)) (node (lf 3359067) (lf 1153035866970128452) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 783715955829489692) (lf 4764852231) (lf 4764852231)) (node (lf 3154436111) (lf 8264925057125391384604) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 1130481580922486792) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753462198480) (lf 8560226073697495678984) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 954862082686615582) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 1130531059349127182) (lf 5839052823) (lf 5839052823)) (node (lf 1720444884563509310) (lf 8707691946493453205524) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429642899) (lf 963886881576763476) (lf 14429642899) (lf 14429642899)) (node (lf 12684992669) (lf 918828887218683948) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 936839992360697894) (lf 8523620447) (lf 8523620447)) (node (lf 3457325) (lf 7674728331454972461094) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 100065222443062) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9371846808334429126708) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1130538760359821392) (lf 7449927719) (lf 7449927719)) (node (lf 3309933) (lf 9003056057440805912656) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 7046897703) (lf 963882480107700300) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 8265096208204882935862) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 1130537662861443182) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907717) (lf 94568939094046) (lf 9731907717) (lf 9731907717)) (node (lf 12282405043) (lf 900805692616146972) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 1130534357481406472) (lf 53331750412361) (lf 53331750412361)) (node (lf 134705544077493) (lf 1153011673955860492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14026940559) (lf 963870386754863158) (lf 14026940559) (lf 14026940559)) (node (lf 466999) (lf 954873077803057182) (lf 466999) (lf 466999)) (node (lf 794711) (lf 1130537656821645332) (lf 794711) (lf 794711)) (node (lf 3293443) (lf 9076626829067826954262) (lf 3293443) (lf 3293443))) (node (node (lf 1286299) (lf 94567664025630) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 7527091332868290822190) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1130531062167699512) (lf 942181) (lf 942181)) (node (lf 3178821) (lf 9076680890955053170744) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 107214061830190) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 819740897712521244) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1008911876090347584) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 1152999579059339272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 123151745310750) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 9371909845535072895004) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1130504670935449612) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421687) (lf 1153049057351761932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465157) (lf 1008911876090257472) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548443) (lf 6715398563727063498796) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 140754333909014) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 9002839860469435924516) (lf 3211535) (lf 3211535))) (node (node (lf 1581213) (lf 900814493138354220) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1130533261996294212) (lf 1925315) (lf 1925315)) (node (lf 3457359) (lf 9003083065844430651448) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10000375941) (lf 116557896908867) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 9371900862525073948744) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960233) (lf 7674674271766769500168) (lf 16040960233) (lf 16040960233))) (node (node (lf 112710479126669) (lf 107213927071788) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772796951) (lf 900815587817930782) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 738675560569667598) (lf 134705007206597) (lf 134705007206597)) (node (lf 974905) (lf 9003056021156922195982) (lf 974905) (lf 974905))) (node (node (lf 99516339626117) (lf 1008918479804039244) (lf 99516339626117) (lf 99516339626117)) (node (lf 532541) (lf 7379562415175108132908) (lf 532541) (lf 532541)) (node (lf 761933) (lf 1130534359360454692) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 1153049058962374692) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 1144009972528431150) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 8264961099116549947444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 1153049061109858372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 900805692213452828) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 7527082315773431414812) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 8707908112678497615880) (lf 7986913395) (lf 7986913395))) (node (node (lf 43432789794823) (lf 954858784151855150) (lf 43432789794823) (lf 43432789794823)) (node (lf 135801968418983) (lf 864791188308672542) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1130537656418992142) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358953151) (lf 8560172037099036901396) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 118209782145171) (lf 1008923977362178134) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 9371864818334892130348) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 1062940781927301158) (lf 8523604047) (lf 8523604047)) (node (lf 3195187) (lf 8707800042780114944038) (lf 3195187) (lf 3195187))) (node (node (lf 127005875364007) (lf 1144014370574942262) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 1144013269854961716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375)) (node (lf 3309935) (lf 9076861061328427384936) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 860197) (lf 117657408553038) (lf 860197) (lf 860197)) (node (lf 7047094345) (lf 900825483825446976) (lf 7047094345) (lf 7047094345)) (node (lf 16040943819) (lf 1130538762775740532) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 100066497314846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16308953267) (lf 9371846795140289593372) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060552) (lf 1130538755527983112) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1103514964915290292) (lf 1153012773467504652) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14026940553) (lf 900825483422728227) (lf 14026940553) (lf 14026940553)) (node (lf 532537) (lf 954875276826345502) (lf 532537) (lf 532537)) (node (lf 696393) (lf 1130494776001740822) (lf 696393) (lf 696393)) (node (lf 3449251) (lf 9003056025554968707094) (lf 3449251) (lf 3449251))) (node (node (lf 33537050976269) (lf 105562780467230) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559225) (lf 8264961095818015064110) (lf 12953559225) (lf 12953559225)) (node (lf 942147) (lf 1130534360702631992) (lf 942147) (lf 942147)) (node (lf 3293509) (lf 9002902921859335503928) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 105564056191040) (lf 1409359877) (lf 1409359877)) (node (lf 15771984011) (lf 85767141703708) (lf 15771984011) (lf 15771984011)) (node (lf 8560226109437932765320) (lf 9371900858127027437632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61030076637231) (lf 8560027915313891016712) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 42333143932933) (lf 783720904101576748) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716973625493) (lf 819749693805658142) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 936833944040112140) (lf 14295916691) (lf 14295916691)) (node (lf 140204310192311) (lf 6125057700878335901710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10182981059645083369476) (lf 918844288233209928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 783720898397323308) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 3293461) (lf 8560172045895129923620) (lf 3293461) (lf 3293461))) (node (node (lf 1843345) (lf 963864887921655852) (lf 1843345) (lf 1843345)) (node (lf 97926090784102505085681668) (lf 8265060175009817395246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1130537660042870852) (lf 1876069) (lf 1876069)) (node (lf 3162451) (lf 7674737355146901635140) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 117660831580246) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 6641611578635998052380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1008922871206674510) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927441) (lf 7305793433487435923464) (lf 16040927441) (lf 16040927441))) (node (node (lf 112711552835717) (lf 1144008874291871788) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258007) (lf 963865983540641822) (lf 65424633258007) (lf 65424633258007)) (node (lf 990909030104334484) (lf 1130504671069667342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693418338862825528) (lf 6125057704176870785044) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7822230220957683957892) (lf 116561319460942) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 7896071249239915102252) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 140748495478820) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 7231952430489609371686) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 98965710815284) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1044949473161969744) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 8707800060372300988486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 85767142006812) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 9371756723147742019612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132620) (lf 1130504670667014152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 1153049057083326472) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387275) (lf 1008913530592428078) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010591510958326464662) (lf 963870381587218462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 747682760227078164) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099197104318) (lf 9003056024455457079316) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416376981) (lf 774704907478728732) (lf 12416376981) (lf 12416376981)) (node (lf 4228309023) (lf 8265096202707324796972) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 1098969578946330662) (lf 17114603743) (lf 17114603743)) (node (lf 3408183) (lf 8781695105466144456742) (lf 3408183) (lf 3408183))) (node (node (lf 1035927981531652258) (lf 954868683783176256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047)) (node (lf 3424633) (lf 9076870070726705397868) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 85771571191836) (lf 1138823) (lf 1138823)) (node (lf 466953) (lf 1008922874427998292) (lf 466953) (lf 466953)) (node (lf 114912455614661) (lf 9371846814931498893376) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 7231754255613330292744) (lf 7315497005) (lf 7315497005))) (node (node (lf 5033271307) (lf 109964249595934) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 954848888547295260) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206733) (lf 1130481581190922252) (lf 15101206733) (lf 15101206733)) (node (lf 8523800691) (lf 8707691942095406694412) (lf 8523800691) (lf 8523800691))) (node (node (lf 3422724115) (lf 105558351282211) (lf 3422724115) (lf 3422724115)) (node (lf 12953526453) (lf 117653516173342) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1130512368188047382) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 116557896908830) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 864786791201767470) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 140754334187576) (lf 1990885) (lf 1990885)) (node (lf 3227975) (lf 9002947957855609290808) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 112159850332195) (lf 4630618117) (lf 4630618117)) (node (lf 7315234859) (lf 1144000075715035164) (lf 7315234859) (lf 7315234859)) (node (lf 5302231115) (lf 7896125307828606435400) (lf 5302231115) (lf 5302231115)) (node (lf 17114718443) (lf 6789149491433807593480) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743115) (lf 819749701120606252) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 94563234840606) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 1062934733606715404) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050111280234678) (lf 7674593210272011567118) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14295408787) (lf 963880284506996808) (lf 14295408787) (lf 14295408787)) (node (lf 2056371) (lf 7379508371979579588652) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 8560226089090658467876) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 819750799357165614) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 7896161322331974303790) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 936857584546742342) (lf 7852630117) (lf 7852630117)) (node (lf 3178841) (lf 1153030369411907652) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617319431) (lf 139648916652158) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 7527055294175667142684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 9371954913417183887446) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919761) (lf 1153029265873731592) (lf 17248919761) (lf 17248919761))) (node (node (lf 7527046280383705464964) (lf 864786796906020910) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104703966975552176150) (lf 864790088797028382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653250196) (lf 1130512367651176462) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994659388) (lf 8560036929110215540756) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10256632915856606773254) (lf 123151745400899) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 900814488709169196) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 882796796832153638) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 8707691956389057855526) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682631049378) (lf 1144013271063314484) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768226848834) (lf 7527172400960118521908) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 1071971070926241872) (lf 1892455) (lf 1892455)) (node (lf 3309923) (lf 9003056051943247773766) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 954870333855924252) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 7379562406379015110684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1130512367248523272) (lf 44535523106831) (lf 44535523106831)) (node (lf 958579) (lf 1153055654153191432) (lf 958579) (lf 958579))) (node (node (lf 95667176464522) (lf 954862087988478004) (lf 95667176464522) (lf 95667176464522)) (node (lf 9076653869361651826838) (lf 918839882200645662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 891797948303196180) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248821441) (lf 1153055654958497812) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220745) (lf 864776900026302492) (lf 1220745) (lf 1220745)) (node (lf 8523341855) (lf 6715425586424339398702) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 140754334040102) (lf 15101321425) (lf 15101321425)) (node (lf 3506491) (lf 1153052357631524902) (lf 3506491) (lf 3506491))) (node (node (lf 319525) (lf 918844284810657864) (lf 319525) (lf 319525)) (node (lf 5436416071) (lf 7896071254737473241142) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 1071986464089030764) (lf 15503777959) (lf 15503777959)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 319497) (lf 1144024266179592264) (lf 319497) (lf 319497)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 1130538762238869612) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731907719) (lf 1008892084880957468) (lf 9731907719) (lf 9731907719)) (node (lf 167130062766124) (lf 8265006121918684200988) (lf 167130062766124) (lf 167130062766124)) (node (lf 100949364644900102929465358) (lf 1062934733338279944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564565) (lf 7305649320498383061004) (lf 7852564565) (lf 7852564565))) (node (node (lf 114908697059469) (lf 1008913530995081268) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 1144019866924613662) (lf 3825655861) (lf 3825655861)) (node (lf 5839167561) (lf 1062934734143586324) (lf 5839167561) (lf 5839167561)) (node (lf 3219847) (lf 7231952421693516349462) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 963856091828633628) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9371756733043346669614) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 936849887965347896) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 8707746009480191049784) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 94567664214060) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 774704900767727644) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 9371864829330008408128) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 6051171642093026263048) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 116553870237726) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 8265096193911231774748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 747682759690207244) (lf 15101206673) (lf 15101206673)) (node (lf 69826975162455) (lf 8707800028486463782924) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1220629) (lf 954868679756505152) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 1144030862041055262) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130534358420930582) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 7674674287159932289060) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777399830) (lf 810742500590780460) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 7527172397661583638574) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1044942876092203076) (lf 1892547) (lf 1892547)) (node (lf 3391821) (lf 1153049060304551992) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 13087408206) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1144024264971239496) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 9002758780282980319240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95117487743109) (lf 918841537910636588) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 810743593928343582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 9002839848374808018958) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147925125) (lf 954875284275494988) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1062939682415673380) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 1153035864822644772) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 954858788178526254) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 7084369478396991160372) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1130533262130511942) (lf 6778560549) (lf 6778560549)) (node (lf 3391835) (lf 8707908145663846449220) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617434119) (lf 810737553593761820) (lf 2617434119) (lf 2617434119)) (node (lf 7449468967) (lf 9371729701549977747484) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 698139315229851656) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753462165712) (lf 9002947931467330224136) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 25840603750411) (lf 918841538044854318) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669479) (lf 963869282075574302) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 1062934733740933134) (lf 7986667543) (lf 7986667543)) (node (lf 1720444884026638398) (lf 9002839851673342902292) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282159239) (lf 1008922875703066708) (lf 12282159239) (lf 12282159239)) (node (lf 864795044384964764) (lf 7822338316140471222316) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338079) (lf 1130517866820010022) (lf 6510338079) (lf 6510338079)) (node (lf 3244337) (lf 8560172046994641551398) (lf 3244337) (lf 3244337))) (node (node (lf 3691372583) (lf 954863186225037366) (lf 3691372583) (lf 3691372583)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 140751448268880) (lf 7986798663) (lf 7986798663)) (node (lf 3342701) (lf 9076843033735778336848) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 7046750217) (lf 1008918476381487180) (lf 7046750217) (lf 7046750217)) (node (lf 7047028805) (lf 8265105215404137693238) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 1108016360619688046) (lf 16040960235) (lf 16040960235))) (node (node (lf 110510650499205) (lf 107213926793246) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148170899) (lf 7822320292945868685340) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1098963530357309448) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615636) (lf 7674593209172499939340) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9731940489) (lf 1008906378532012067) (lf 9731940489) (lf 9731940489)) (node (lf 4362543157) (lf 963880277192015902) (lf 4362543157) (lf 4362543157)) (node (lf 712777) (lf 140754333892628) (lf 712777) (lf 712777)) (node (lf 3318163) (lf 8560172038198548529174) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 95667175669790) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 819750794927980590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 1062950677531951160) (lf 827427) (lf 827427)) (node (lf 3195205) (lf 1153029269094957112) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 98966986424372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 864776894657314844) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 1144019866924728384) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 6125057697579801018376) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 24740957888523) (lf 123158389325854) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517816152213) (lf 9371954881531346681884) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 882790748511567884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805995245751) (lf 9076861010750892507148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46731190509573) (lf 1008913531800387648) (lf 46731190509573) (lf 46731190509573)) (node (lf 2056381) (lf 7084333445201925619756) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 747687708499165220) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 9076626836764408348708) (lf 3244303) (lf 3244303))) (node (node (lf 1843357) (lf 918828891647868972) (lf 1843357) (lf 1843357)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1071964473856475204) (lf 1990851) (lf 1990851)) (node (lf 3178833) (lf 1153052358839484472) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 116561319952468) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 7895981168451274506268) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 8265105225299742343240) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936173) (lf 8560117987306438590472) (lf 17248936173) (lf 17248936173))) (node (node (lf 112711552868493) (lf 1008900885470511148) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 918829986595848222) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 747682759824424974) (lf 121510330671253) (lf 121510330671253)) (node (lf 958569) (lf 1153049057485979662) (lf 958569) (lf 958569))) (node (node (lf 117108525670533) (lf 1144026463994478659) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 7527136367765052981292) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1130537657895387172) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 9003074047650059616292) (lf 3408159) (lf 3408159))) (node (node (lf 3557138469) (lf 864790094165835828) (lf 3557138469) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 7379562419573154644020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445)) (node (lf 3375457) (lf 9076861041537218084932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 900827138327379996) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 810733700068573212) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 747682759421771784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986896979) (lf 8781695088973470040072) (lf 7986896979) (lf 7986896979))) (node (node (lf 43433863667727) (lf 954870335063883822) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642742935) (lf 900819985864507422) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1130538755930636302) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106334) (lf 8560181044298291658772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 963870385950048390) (lf 1144031964036055126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 954857684640317484) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1130533259983028262) (lf 6375989279) (lf 6375989279)) (node (lf 3309875) (lf 8781587019075087368230) (lf 3309875) (lf 3309875))) (node (node (lf 127005338427527) (lf 900825488254632000) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 8265096207105371308084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1071984265065775208) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 9076897090125446414440) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 98966985793588) (lf 1204357) (lf 1204357)) (node (lf 3825508361) (lf 123154966773838) (lf 3825508361) (lf 3825508361)) (node (lf 5436416009) (lf 7822320312737077985344) (lf 5436416009) (lf 5436416009)) (node (lf 9224444023324234301610) (lf 140754334679156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 100060054863902) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 7822338307344378200092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 140747891343368) (lf 123709085556937) (lf 123709085556937)) (node (lf 1103514964915290292) (lf 7231952416195958210572) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936828446616682632) (lf 918839882200645667) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115288719541) (lf 963882476215304222) (lf 106115288719541) (lf 106115288719541)) (node (lf 794697) (lf 828747553654112278) (lf 794697) (lf 794697)) (node (lf 3482023) (lf 9076861016248450646038) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606868) (lf 109960827043870) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559293) (lf 9371765740242601426990) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342661) (lf 1153030368606601272) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 105562780491840) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 954848888546902044) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 8265105220901695832128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291535) (lf 8707601867903835865096) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 878297596391964716) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 864785690750451742) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1130517865075179532) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 7674584203072756809742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981059645553156100) (lf 109964249645128) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 2056383) (lf 7895990184446622285868) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 3326229) (lf 7674737337554715590692) (lf 3326229) (lf 3326229))) (node (node (lf 1843393) (lf 1008900884195442732) (lf 1843393) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 954858784151945262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437)) (node (lf 3195219) (lf 8560181070686570725444) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221798021) (lf 123154966773795) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 6715398554930970476572) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 1144030862041055310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936145) (lf 7674728314962298044424) (lf 17248936145) (lf 17248936145))) (node (node (lf 112711552966797) (lf 810743593928343587) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 1008901980485435422) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 882790748645785614) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 7674584206371291693076) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 117658683621454) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 8265006130714777223212) (lf 499757) (lf 499757)) (node (lf 15101304989) (lf 140754334023716) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 7305739406784581795878) (lf 3522847) (lf 3522847))) (node (node (lf 125905692565637) (lf 954862086713409588) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 7896071253637961613364) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1130531063778312272) (lf 16443547845) (lf 16443547845)) (node (lf 3539297) (lf 9002947965552190685254) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 107212853329948) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 7084369465202851627036) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 882790748243132424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 9003074032256896827400) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387271) (lf 1144009973803499566) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925158) (lf 1008906378532012062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 828747553519894548) (lf 135804116066455) (lf 135804116066455)) (node (lf 9408965512754617893054) (lf 9076843000750429503508) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1237129) (lf 783712106733486108) (lf 1237129) (lf 1237129)) (node (lf 8523341879) (lf 9371900847131911159852) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 9003056034351061729318) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583015338118) (lf 963875883037933632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 7527136373262611120182) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 1108013062084804712) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 9076897092324469669996) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 107212853870620) (lf 1204359) (lf 1204359)) (node (lf 860217) (lf 1144030863249358932) (lf 860217) (lf 860217)) (node (lf 128106595147973) (lf 918839882334961728) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 7305541231908302716936) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5033287691) (lf 112163272884254) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 963856087936253980) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 698139315498287116) (lf 14027432081) (lf 14027432081)) (node (lf 7986896983) (lf 9002839847275296391180) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 105558351306816) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897460) (lf 123151745400862) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765570287955020955674) (lf 1044920335768289302) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 8707610890496253411364) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 117657408552990) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 7822284274044454305838) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 891820488761327684) (lf 1876163) (lf 1876163)) (node (lf 3260743) (lf 1153035866164822072) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 112159850332227) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 6420241642551826022428) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291179273090748661770) (lf 9371864833728054919240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 7231871349203642138632) (lf 16040943791) (lf 16040943791))) (node (node (lf 112709673787531) (lf 864785690750451747) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936804533563976614036) (lf 954857684640038942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433477) (lf 1130533258238197772) (lf 7852433477) (lf 7852433477)) (node (lf 1112522164304265398) (lf 8781397854696597929998) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283283) (lf 1008916280780783688) (lf 117110136283283) (lf 117110136283283)) (node (lf 1400987) (lf 7527082324569524437036) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 936838892849070116) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 8707800041680603316260) (lf 3293463) (lf 3293463))) (node (node (lf 319523) (lf 864786795630952494) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 8265096203806836424750) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1130517868967493702) (lf 7315693637) (lf 7315693637)) (node (lf 3211609) (lf 8560226106682844512324) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764803079) (lf 89620666892316) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 783712102304301084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 698134917183275016) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248886993) (lf 7674737322161552801800) (lf 17248886993) (lf 17248886993))) (node (node (lf 7527046286980976582794) (lf 900815587817930787) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93696104730989123407757334) (lf 900818886352863262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 936833944174329870) (lf 1761367) (lf 1761367)) (node (lf 208914457788476) (lf 7231952420594004721684) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10256777031044682629126) (lf 123158389325902) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 7822320301741961707564) (lf 12953559197) (lf 12953559197)) (node (lf 1008927826794610844) (lf 1130511269750145062) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162407) (lf 9002839861568947552294) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 864791193677463606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 900818886755680308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 1130534362313244752) (lf 7047274567) (lf 7047274567)) (node (lf 3178861) (lf 1153049061244076102) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13356032135) (lf 963859940924637212) (lf 13356032135) (lf 13356032135)) (node (lf 385069) (lf 7527136358968959959068) (lf 385069) (lf 385069)) (node (lf 61028331806735) (lf 936833943771676680) (lf 61028331806735) (lf 61028331806735)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565))) (node (node (lf 95667176464518) (lf 963869287243235380) (lf 95667176464518) (lf 95667176464518)) (node (lf 9076653868811560468630) (lf 105558351282206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 936833944576983060) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304291655872) (lf 7674584207470803320854) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1515669) (lf 900805697045331996) (lf 1515669) (lf 1515669)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 882806692436803640) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 1153055656166457382) (lf 3522875) (lf 3522875))) (node (node (lf 3825524773) (lf 109960827093064) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 8265006136212335362102) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130534364192292972) (lf 1908841) (lf 1908841)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 860199) (lf 112159850348620) (lf 860199) (lf 860199)) (node (lf 5436416069) (lf 8265060179407863906358) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 140754334613612) (lf 7449976939) (lf 7449976939))) (node (node (lf 110510650499207) (lf 1144003926019784732) (lf 110510650499207) (lf 110510650499207)) (node (lf 3691421747) (lf 9371810766343270563868) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130533257969762312) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 7674584201973245181964) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956873) (lf 1144013272338382900) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 918844280247222302) (lf 4362543159) (lf 4362543159)) (node (lf 712789) (lf 1130533258775068692) (lf 712789) (lf 712789)) (node (lf 3227907) (lf 8560117995003019984918) (lf 3227907) (lf 3227907))) (node (node (lf 237595) (lf 1008892088102420508) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 7084369475098456277038) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1130517868027969592) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 8781532985775163473976) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 107213927612460) (lf 1597579) (lf 1597579)) (node (lf 3154468875) (lf 783712100156686364) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035269) (lf 954868679756595264) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 6124958618387998687240) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 117653516083230) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 9371900838335818137628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229187940496) (lf 1130494775330652172) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975031351) (lf 9003056020057410568204) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004465171) (lf 963875884313002048) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548467) (lf 1008923970718318622) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1130537656955863062) (lf 1810587) (lf 1810587)) (node (lf 3293453) (lf 8560118002699601379364) (lf 3293453) (lf 3293453))) (node (node (lf 10551960982613777399822) (lf 819749699845537836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 900815588220796974) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130531062973005892) (lf 1892515) (lf 1892515)) (node (lf 3457357) (lf 9076861034940148318264) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 116557896908835) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 7527046286976412385308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 7896161336625625464904) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 1153012773199069192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112709673787525) (lf 94563234840611) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 819750793317302302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 140754333827084) (lf 134704470319301) (lf 134704470319301)) (node (lf 974953) (lf 1153022669206519822) (lf 974953) (lf 974953))) (node (node (lf 14295408773) (lf 963882483530252364) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 819749695416352812) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 1130533259848810532) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 8707908128071660404772) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 963865987433283630) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 7379517383576880857140) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733)) (node (lf 3490139) (lf 9003056050843736145988) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764917767) (lf 819744752848519196) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 7084360458003596869660) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 698140414741495816) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753327947984) (lf 9076734907762302648328) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 43432789794827) (lf 107214061289518) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802102669463) (lf 1008905279020367902) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 1071941932995690510) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093884494345342271550) (lf 9076626827968315326484) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14429642887) (lf 1008922877850550356) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1044926383417786406) (lf 8523604055) (lf 8523604055)) (node (lf 3326257) (lf 1153029267886997542) (lf 3326257) (lf 3326257))) (node (node (lf 88859811120685952352403462) (lf 963870385479794742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 9371864822732938641460) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 140754334384208) (lf 6912794663) (lf 6912794663)) (node (lf 3244399) (lf 9076861048134287851600) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 466981) (lf 1144026465202847820) (lf 466981) (lf 466981)) (node (lf 4899512329) (lf 9371954895824997842998) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 1130538762373087342) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 95668450738206) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 7896107269240841109532) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632502292552) (lf 1130537656016338952) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 134706416615604) (lf 8560036924712169029644) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 114908697043081) (lf 1008913531129298998) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543157) (lf 1008916274136809502) (lf 4362543157) (lf 4362543157)) (node (lf 6510256201) (lf 738675561106538518) (lf 6510256201) (lf 6510256201)) (node (lf 3326211) (lf 8560181045397803286550) (lf 3326211) (lf 3326211))) (node (node (lf 1269899) (lf 98965710602270) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 7822239238048180518958) (lf 12953575609) (lf 12953575609)) (node (lf 876647) (lf 1130533261190987832) (lf 876647) (lf 876647)) (node (lf 3227973) (lf 7674737348549831868472) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 98965710725172) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 900805692213149724) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 7896161332227578953792) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 6789140484234552836104) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932939) (lf 139648916504606) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573477) (lf 783720896249823262) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 1130511268005314572) (lf 14430150867) (lf 14430150867)) (node (lf 140204310323415) (lf 9076897039547911536652) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801187861) (lf 1144019869408149568) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 7379481350381815316524) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1130494776941264932) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 1153022670682914852) (lf 3195157) (lf 3195157))) (node (node (lf 15101075613) (lf 94567664304172) (lf 15101075613) (lf 15101075613)) (node (lf 46734412161093) (lf 918829986730311726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1130534361507938372) (lf 1990819) (lf 1990819)) (node (lf 3211601) (lf 9076897063737167347768) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 117657408552995) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 8264916049926136627228) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 9371954907919625748556) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960209) (lf 8707691939896383438856) (lf 16040960209) (lf 16040960209))) (node (node (lf 95118293049477) (lf 1008900880973979692) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 95662746484766) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 1130494775464869902) (lf 134704470204565) (lf 134704470204565)) (node (lf 958521) (lf 9076861011850404134926) (lf 958521) (lf 958521))) (node (node (lf 117110136348821) (lf 116553870327843) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 864785691690139692) (lf 4094074909) (lf 4094074909)) (node (lf 761885) (lf 1107975678689460260) (lf 761885) (lf 761885)) (node (lf 3440927) (lf 9076861023945032040484) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044026257412) (lf 900818891184865332) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 7527136372163099492404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 140750777180230) (lf 16443613413) (lf 16443613413)) (node (lf 3408225) (lf 1153055658179723332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 918823944650850332) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 7822230220953321111580) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 1130494775062216712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961448981879698046982) (lf 1008901984982138926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802505322663) (lf 100060793061406) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 140754333843470) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445881521099734106302) (lf 8560226080294565445652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1237141) (lf 1144037463741677664) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 963864884029276204) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1071947981182058534) (lf 8523603999) (lf 8523603999)) (node (lf 3391797) (lf 1153035864956862502) (lf 3391797) (lf 3391797))) (node (node (lf 127005875298439) (lf 918839886764146752) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1130534363923857512) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 1153055660595642472) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 116561319460899) (lf 1335429) (lf 1335429)) (node (lf 7046897701) (lf 139647641436238) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 7896107289032050409536) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 140754334695542) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 105564055535646) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 140754333794312) (lf 14027432137) (lf 14027432137)) (node (lf 134705476960436) (lf 7674674273965792755724) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1204243) (lf 918839888039215168) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1008918473160097822) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634376) (lf 1130504671606538262) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3514795) (lf 6789149506826970382372) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 112159850332190) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248559289) (lf 7379562416274619760686) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1130538758749208632) (lf 1892581) (lf 1892581)) (node (lf 3162439) (lf 8560226100085774745656) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 107215269789760) (lf 4630585349) (lf 4630585349)) (node (lf 3020251173) (lf 963856087935860764) (lf 3020251173) (lf 3020251173)) (node (lf 1044949476249747592) (lf 9371954901322555981888) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438094895) (lf 9002749773083725561864) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9887797121270128132100) (lf 810742501865848876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 900814488306286622) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1044920335097200652) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365782) (lf 8781388847497343172622) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10537312403) (lf 954873085252239432) (lf 10537312403) (lf 10537312403)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130511269615927332) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 8560181053094384680996) (lf 3162391) (lf 3162391))) (node (node (lf 123158188490896) (lf 1144008873016803372) (lf 123158188490896) (lf 123158188490896)) (node (lf 97926681115941660810297348) (lf 963865983540903982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 140750642962500) (lf 7852597349) (lf 7852597349)) (node (lf 3277139) (lf 8707755023276515573828) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 123154966773827) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 7084333436405832597532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 1008923970718318670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248919785) (lf 8560172030501967134728) (lf 17248919785) (lf 17248919785))) (node (node (lf 6346382602072256233604) (lf 819750800632234030) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93696104730989123407855654) (lf 1144009971319816222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 1130511268139532302) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 8560027921910960783380) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327059) (lf 117653516173379) (lf 30238650327059) (lf 30238650327059)) (node (lf 499741) (lf 9371810775139363586092) (lf 499741) (lf 499741)) (node (lf 14832804045) (lf 828753601303609382) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 7674674288259443916838) (lf 3178789) (lf 3178789))) (node (node (lf 125906229436549) (lf 963869285968166964) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 8265006135112823734324) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 1062963871671484496) (lf 16443547813) (lf 16443547813)) (node (lf 3162467) (lf 1153035867104346182) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 954852741669879836) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 819740899323330588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 1130511267736879112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 9076861008551869251592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783705509597364358) (lf 864790088797028387) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925142) (lf 1144014369366392862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1130504671472320532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249067233) (lf 1153049057888632852) (lf 17249067233) (lf 17249067233))) (node (node (lf 1515671) (lf 810733704497758236) (lf 1515671) (lf 1515671)) (node (lf 4228243487) (lf 8265105209906579554348) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1153049059096592422) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981061849222) (lf 1008911879311720512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 864791189248278582) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1130538761970434152) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 1153056760375722092) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 10939924510) (lf 1335431) (lf 1335431)) (node (lf 860169) (lf 1008923973939626070) (lf 860169) (lf 860169)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726093) (lf 8559919828922833928200) (lf 15906726093) (lf 15906726093))) (node (node (lf 9597722763) (lf 5235040286) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 1008892084881047580) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 1130484879725854732) (lf 15101206729) (lf 15101206729)) (node (lf 8523800663) (lf 1153022669072302092) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422740499) (lf 107215269249088) (lf 3422740499) (lf 3422740499)) (node (lf 516147) (lf 139646433083422) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130531059885998102) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 9002758795676143108132) (lf 3227913) (lf 3227913))) (node (node (lf 34636696838159) (lf 123154966773790) (lf 34636696838159) (lf 34636696838159)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 8707908139066776682552) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 112163273441356) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 6641602571436743295004) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 954873077803106376) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 7674593206973476683784) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049483) (lf 864785697394393132) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 963864884028997662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704818709) (lf 1071941932861472780) (lf 5704818709) (lf 5704818709)) (node (lf 1144050110474928310) (lf 1153012773601722382) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10537312389) (lf 112161125417036) (lf 10537312389) (lf 10537312389)) (node (lf 2056363) (lf 810742496161595436) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1130517866685792292) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 8781587017975575740452) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 900815592649981998) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 9371900848231422787630) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1044943975603830854) (lf 7315693605) (lf 7315693605)) (node (lf 3277145) (lf 8707800059272789360708) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1543626759) (lf 85766403506204) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753462198504) (lf 8560181037701221892104) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7527046286980775231620) (lf 900815593925050414) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957927) (lf 918833285130780702) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151127) (lf 1130517865209397262) (lf 5839151127) (lf 5839151127)) (node (lf 1711431637323710524) (lf 7674674278363839266836) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10256777044238822162438) (lf 139651063988302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 7896107278036934131756) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 891803996086911014) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 9076626837863919976486) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682161262724) (lf 900819990696493110) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 7822320306140008218676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 1098992668690514000) (lf 7986864231) (lf 7986864231)) (node (lf 3195245) (lf 9076861042636729712710) (lf 3195245) (lf 3195245)))) (node (node (node (lf 7305658333200028598407) (lf 963856087936163868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362461229) (lf 864776895597117468) (lf 4362461229) (lf 4362461229)) (node (lf 61028197556239) (lf 1130517864806744072) (lf 61028197556239) (lf 61028197556239)) (node (lf 958549) (lf 8559955859918876213260) (lf 958549) (lf 958549))) (node (node (lf 95667109314694) (lf 1008905279020367907) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 954868679756480542) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1130517865612050452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 8560027923010472411158) (lf 3162371) (lf 3162371))) (node (node (lf 12416360585) (lf 918820095554846748) (lf 12416360585) (lf 12416360585)) (node (lf 12953575599) (lf 7822230230848925761582) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1130511270958104632) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 2617548809) (lf 954873081829687368) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 9371810780636921724982) (lf 44535120453641) (lf 44535120453641)) (node (lf 860233) (lf 1099008061853302892) (lf 860233) (lf 860233)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p31814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a422f853a9a7b13ac29d47978332012c06c419b9e76066c88e85b3038a17bc0fb8605059234f47a1821b1e4a1ccc77e87971e7b3cc42de8f3c8f2f10743cb8f349a7b17bc69e4f3d9e8a3cf288dc05d221934fe17582ef0685066e0cd8f3a8f2f17943cb419b9e8a066a3ecc7f90fb2165235fc1c503ed066e88e911b0d7e3d0c3c68f310bda0e9c79e81c503ee07d410d82c907063c9439982df1dfa13940cd46bf8f1a3cc401b8d3f1e32016c1048f2522461afa743c71d010534fe2f68d3d838a44840fb478d8bda10741dac5cb0c09066e02c8d3f1a7a0e7401b80830e3a1c6c3fc87f70f1a1cdc85683b5076e057c7a08453097212fc08b8e871daa012c15b802d02a602840cd8342a2430b948905125a15a448e85c8082a243086c792511f8f3e18e43e587eaa2373cd410d8f25223644761028f188f2f01741cf84e30f2e0f8288dc05d073e07142f7873303ee3bf416482e51e860bec27487978f2e1e743fb87e90e361cec041800502bd44661328638a22f0b940fb4f458cae3d1235fc39d006e0edc85684bf0d7e3d0415b8ed4a22b05f476a51138e821d32888c231068542e685c878c8d7f00dc1db90ad09723d042e486bea21f17bc399510d873e179427083e0a217014c0c151098a5611b2883c5a90c9144162d4868ca15b0e742e084bd076d13fe1d3841f215913f627e852909fd418603e9060a20712bc27d51018cde17542d850ff82f63b5287ec4bf076d43ee87d815e8ebb0e943ae50fba1ea1e7217dc5e509d20f8217cc2f9065e0bea871c0430202438a87cc5c90c0943de02f8097001d1cb63f7872c87cf0e9c1f350f58fd21cea163c07707d50b0e1638327058543ce0c4856306f61b8c80381a4a08f01f482350f18286156426a50ef86960d5459c50ed8a4a147c1c286f08d2f070c02681d88d231a5c2cd86908ec7200c3f6876283c317640f044c9899214ea875c66f0d1d439e33785d50d1d3f8e1c182f29d9716bc0164ec39d963b0a762d0e71fc643aa74cd0e91d321b3474e4ec39d861b3476250eba1ce3e5a765c6d10d9e3b2a7f1c6cf1fc543a636886cf1d4d439e36886cd1f35439633790d8a1c7027c06d50e18daa1bf235fc66f0d251aee35d85a30d7d07e62fc81f8a1bf0dfc82c50dd874a15442a983d08efb204c19187890ef9436e40787758fea1dd286cc5f10dd21ae286bc25504ba08ac06c50d58d721adc17884f885cf0b9c27c50d3813e0362868c18f03160362867c4b10ced433604f80f8a197071c115802ca193007c2d850c78bce0f7e1cf83dea18b1b343688faea1870e7c03483e0a1830a2c1a150bf838a17d42d850bd84c6270a85dc6810cfe275285cc7f90e391d963f78764a16f429c3d650b58f2e1fdc38d5085803a4212859c22904e142c66ca829d1a1542be097867f1a1542b602483cea15716c436b86730a751d6e0dd875b039d1fce1a4838c8e271c4c3f950a9873a0ed21edc39f07b5429e3fb8796a14b149c29c846e81c30e742dc84090769037606e801301c1428e2ab83bb08dd428636a85750d661bc284fc18906ee03b40d3509d86aa186c36e509b8fa21f4c3c2509987021bca84bc1870982065284ac1c3008e175c15a81dea127014c1e54705801e1c1438150918c2611121f7c07b07dd423e2bc86e5211b20243e643ef874e13d42fb83eea1170e1c37a50898b960f22399c1c505c607da386c3850ddd132e3868732898f131c265853aa10f15dc0db40a5814a09ac07b5085804603e2841c293068542062ab8472a0ff0e9c21085ed07d941f614582f4a087062c82146f58daa1bd283dc3a5038601540165079895e14ea83bc41d0e6941d62e8846707a11cbe3fc872ea0e70d640db4ce799d2339c29d50718bb201541e647938f961e4a837c4210e6b17b483647118e221cd2054c18f01511efe3f487be814f029c07c50438a760cb40ce474ba0861d2a1f4c3a707d141b61d383eaa0c30e9c830506b865209da834c5650ada2dc282ed05d0e95419e3178276a0cb1c543a850638daa07e42fa85f90de941862fd83eaa0bf17e40fb505d90161f3282dc13b028e00b282cc22904ed415e2ab84d2a0ab0e9c1f75053874e17ec1f75051838a17ec0fc504f895e1362826c78f0e4b1fbc39247318fd21cc23f0c7ef0fc1412e337868ca0931fe43c650478bf607da3d5c7410f9d1c5638a87aaa08b1ff43e7504390161fea3adc7930f961d6a820c35b204540fe3c687f90f791d0e3b887f50e851bbe36a86eea07b063c07c503b86de0de45cb50398d020d4436d50378ee21fd44005035845209ca819c5970d7140c638b8804a05f02ac30b9022a05b17c435c502b90121fea814c7fd203b0d3c80e502785fa0cdc13d5025838e07241a1502384520962810c30f17c5407e220853aa03b153c34086daa0371f5c1c650198f061d063ff87408edf1ffc3b7501787520eac29d5015824a19e426a501385164046114835f0685403e0c3854f03291f5e3fe87828f0f153c36d475d8baa0f3a07ec7f70eb903ee07d801b01f91c6638c87868e031c043eb8594a01b12bc26a47fd8ffe1ff2805c7812013202c3a5500790221d4e3e987529013202c404500581560962801c35f04a91d1e404880b0f011c5e38b8746a003061c2a2834903293ffe0c4856506da06927fec43f08d93fee30a833d0a75) (ReplayFast.packedGroup 6 0x6043688fa688ef06047d3447188e2148c23b5163807e458a8b8c6290cc11fa613787e89e87019c7a1516f86fa0e628b6c03b089e1ffe24887af0f5a412485387fea26f018c3818267226d45ae14582bca2d317e40fa5167846216c2880d10101c141362de80970076090c05b904d2151459625c803f076d458e25f83b2a2c31ed439f515f8aa2134a8aec55308d9456e85b8490827b04f409140e1807603828acc5c1076d1c1e38380f0a2af01242e583cca2ab17ac30250ad807e42b28a9c79d21ea449a5c6cbb702b22e328a8c06f01251cde2f58736a29f07142fa86bf005a0a4409147ed8fda3c9c1038f16a29b161c85447078e5a1c1a8a5c557228b134c897c53108dd44063d8878ea1ab025c3825097899e1d72831c07107d1411e03887d0a04f17ac8974ffb888202a275bcd391a7614ea405c383204d1ffe854858707bd1fe62238490853317741ef423984720a643b540e1889e03823fbc5d107991fd61c182f48fdf11ec23c8eb68fdb08741018f1a8fd317d40fa47db8e62003a3e9c5fb07d91f462f683ec8f97151484b47c98bf243523e3c06b20d91f160e290628f871b647fd47b9874a45123dbc3a522010bee1cf82fa832b061c0ca41a78312069a0e7c1bb039d065e0c3819687630e741d843b3873a0eca1dcc39d077106960c481a4834706240d141e7837a079a1f0c39f07c10f761cf83dc8f13103482347558f121d523a4c7890e911ece3e987b28f531f4c3e8477f8fa61ea2387c77f0e1d1d9e3bf87668e431dfc390443d8f9610f2385c7cb0e151e7e3e5879e8e7b1f2c39e47278f961c9a3d3c7ed0f4d1dc63fa87708f471ffc3d1476b8ffe1daa3d2c7ff0f491ed640587b48edb1fa43b647b18fde1ec23bdc7f90ef51da63fc87688e471fe439147798fee1de2384c7f70e111bfe3fb86fe8b2b1f6c2ca451d8f9214723dac7c30a391ece3e3851c8f471f1428e44ad8f7212b23bdc7b509591de63d984ac8edb1edc256443d8f4610f2191c77b06451dae3bc832285131db414447698ed60a22384c7690511003e384800e8e0f1c1c00746ff8dfe003a385c70b001d1c3e387800ea293179c034847b07bd1c0e0318702a237100c88d42c7874e0b1a0f0c1c303c1433e36b90cea18f01a486350918752424284fc56d213d424e1d29092a1331b5484c5075874a41d2844c3a52111029603a80a48247063409146778dae19da376c6d50dd91bc636a86f08de71b5437941f5838a07d20f9c1c503e511161d48444833b062c0ce41df8386077a0edc1c303b507760e181dc83e307140f843cb874a0f2a1e8c3a507a1185636c861487db0e9c1f6429583920a520ecc1c303b11e1e1ab8786879b0e941e643c9874a0f22178c07905e13c662fb8f18a21f01e488750a1870a4282828c07d20a141c61d29070a28f018c0348eb2a28b118c1e65143866e0cc417a425d895e13da12bc257065209728a0c41f20d9447628e8323223a1f1a89dc5f720d944ce038906ca08f00fc82351318be641b27a2c5d11e89404e1c19012a23b1f4c3bd505f80de0faa79ec5211e793cfe220847285bf0b7c1a14f258be23cfa0aecf2503020572178c1c505e2417a88bc7050f3143f621c906ca11f071417285f903e50fae0e283eaa08f0e742dc90fc9e870e7c89944c9899a13221dbc39d076d3cfe37486b683f301e40e282f103f13cd62e7904a9c63071479a415d82ba087c7184f2582ba1b447924f3b838a0b948234f3585c6411a76ac0a30a750fae2fc911683ef01f4829415d9e7607dc2f683a702ba0fc476a83eb1c613b561028ed49a7b13c469e4efd874e3bf278cc3a700f613d41f64ed59e7607dc2f683a702ba0fc476a8f189e63155c26a400d801a03c21f5c07107d53bf61f883ea9dab01f41f547df8ac6423a3bbc37d05ed1d7e30386388e771fe43ef41f79e6a057479d877708060fd40fb8e311e623c6489781bd00d2179c2f485eb02f205fc79f8f431dfa3b54270811905aa057c39d87e90ebe09940f347298fee1ca23f3c7ef0fcd445612185bd08a644a23bbcf351e4a44ec0fbc15d1e76100c1fa8e3122623cc20cdc80b0eee0c8a0aec19b02ba01c4718807d223905760cd81f70302057287bc1191d6b12fc01f813282bb05740cd47a186be0b1239bc66f0d6d05760ae8f19040a38c20aec1f700ae01e403a8f351dfa38c475a84e3222a00cc08c815d010507de0fb806f1e32080c79247038bc212041ef415d8e361fdc39b87210efe1e8438e87f90e060e7c1f0815d07ba1644073800e83ef3c9410d8e308337066c7188f3b03ee3d061d385ed084a0faa26dc1c5208d135e26b852109b53cf628f84f683ef3cec0cd8e31030207da077c5e700d206f41cf809704c643dc387870b0e061dfc3e587f90f421d8439583e103ce056407743cf874a0f3a0fbc1f71e8210ac79e513f87be44de078872d0f353d067a08f2483ef07dc89b513d8a6214ac27b41f79e4a07dc89dc2031e3143fe19b827083ef3cd4033839f038a17bc89881f71e620b2487f51398b6208c431e8276a1ff138c89690fea26f05d477e4f418d963d0c36785eb21f23d0289ac32904e144ce27183e0a26317bc897c42b076944b601f84bf02320edc0af878b22571fdc39b4f45874a013c7a251298c0e1872893c11902bd44862d285a700593d1623583cc88d3)) (q (ReplayFast.packedGroup 6 0x48960b482f6a4470dec2b786e485530d340e683110551476e09291da856f0adc347477d8d420a1c3be86e2a0cf038c833522180f207c290fc5d303b5487640491b2a4370a1c18282a4a363158c8d852198c36152c36f509d8a96427290bc1e91fc548563858594a4271aac35892118c4e483e31085b0a3cf159c8f3520d86de1b8a905c8072371482634091f68d0f0d4434386daa35f15a41bd869f235e46e205dc0c50175481e114838704ed02ee05d802ca40b14ac23952038ba20f3a900c7b3100947fe34c815505f147f62b791b2a3f713543bfc53108e511563bf8454a3f310ec22a51f7850e40de1a890370db547d63ba874ea3e717541e651f18bea07ca8f7c643070e09cc8f6c07504ed47ae2598122a3d31ff436d51e78d3e1b8a8f2c25323c7174c0ef51e186ae153c8efc6170db947760a082c0a1b712bc27c42d78d420a1c0f286e321b60b5a8edc679058147660f282d6a3af01d401650658c52033412c4485a0ca12128eac37b0dc6474e80381a6a3a317dc1f351cf8156185c12c51cd8c6e1b9281bd037054d472e40691c98ffa40e28e3c33704a947161988254a3870eb483884570156095a8e0c6a10cfe15ac1ba86e320561e1a8dfc547237b19fc36d51bb8ad646ca8dcc67f0f0d46de81586daa36b0dfc13b46a78d4e1b8a8d9c37523631a8437151afa0561b8a8d6c5f722651dfe3bf8804a357175c0ed51a9888a14ea8d3c61b213a02d422cc8030f4e11628d2c4d509a2014c3fb51a382aa1a6417b51a18b9a076a16fc38305be09ea8cfc5cd233b011c0ee5047884a411a8cdc0772261456626291588fd301d43f45199809a077284bc5d9212d3f360288fcca32f176402a9182a32b07d480986be8e6701e439942bb80a2175c15d81dea123013c1e54ff78bb201541e84feb81464242077c0ef232a3fac3288ff6a12f01541e7507f820643327f9c5cb084e1ee27f3c053212d1ee602787b89fbf057c26e90549f9b17347bcc2b303bd3d3e03d87349df317b48cc4ead82920b0273bc43f0c29381614582f68e0717b420e90f881df3fcc0778e770e0646547f58f4f1df23ab40268e049e9f0fc40778e77040a08447bc8f4f1f4f17bc78ac5cd0c093be68ca8feb005e00440778e77040a086c1088f791f4e3d3c2f7910f00aa014435f8f151f9a3be416480590232020c38e871b209244ac0af84dd232e3f9c83f84e31fbd465e0778e772322465c7ef519988420b1a8cbd06f1fce113c8b1519581de087c73b51938bf607d28c8c5e100ba00c423c8ecfa16a0f7a381c0ef1cee1c0c702c2111e9d1c0e0778e771c0a3e9c38182051ef13816077821b1ced1c0e7f980ef1cee087c3818feb23223f9a381c0ef1cee3814701821f1fd617348c281df00ae01f403a82b31fbe3b3c77c83ff00661c0c85ad0b50105464632e8ff6a31f175c0ef447785160e0c17b40ef88ee0244077518b89a2452628f84fa88ef11dc038918b1e9e011c8a481df22eb165c836514988ee45248ba8feaa313165c0ee517d86be408a8bac21d040e3e9c7bc831709b545267a084769feb033423847f982c6048a23bc477021a03ba23bc7f923163d3c023847703be0d7c7fa447788ee462c7a785d722913fd63fc902304b211dc7f5918b1e9e011c7fa82071ef13fd6198833700de07c40fa831705ee16940b090ca88ef3fd47ef918b1e9e03bc23b83f507f63f347f3849d20e111de077917501de11dc8c58f4f0b9a3fd47ef80ef021a11ec7568097226e3fcc2f486048ff33fd47ef918b1e9e011c0778107022604347678fe71d5a018c1fd847b0ff23fac8b9c5cd03b91fe62ee83df22da1e6c7e687b10ff241c28a4d17d1fd53fd607784771fbe45cc077808723163d3c0238e051c06121c21791850b9a3de40ef8ff504063e9a7fad1731f9a03bc1f8918b1e9e42541598ff51df2170401f826b0f16429c8a49175820e3b3a8b9c42b231111de0898fe684d712fc1db40ef82ea03bc756804304d63f7c03891731fd61094049426b84d603bc756804307a613f48ba847722a23de223bc20308ed45d61f88f1509c63b3c02f918f1fd617741f08799209246447f384291f9a1e248ba51919e2a138c8c68ecea31f3c542718ecf085a3f9c8c6c47b142509ae0778ead00863c54035809307e209ac7bc8065231a3f7c27185e707c21e6482482031f4e05fc77c81fb22e63d3c7f5909508563fd48568fcca31b10941038fea84d701ac0778ead0086027c0e2826b1fbe0e9c2fd84db005a07d41c1829103020bda135c06b0fd23fcc0778ead0086024c1f8809f1e2a3814701806709c617841f08799209245cc7f5842b230a17bc7e68f4f03ea171402090a904d6111c06d90d306c609528c3c4e307f60f82077c0ef1d9e461c0358093008e3d3c8c5c20f08ed461e0778ecf00d6461c7ef842508463fac33082070fd23de28c3cf1507a6138c27e9187231345cc7f55187815610ac2168fcd1fce11c42278a0aa2fb1b347fa40efa2fa3c540bd8ef9023200e423b8089011e0fc47028e03041e3d3c3688feb084a46147ef80ef1ef146162f785cd23071afc0fa81df202607728c0c5d903bd45fe1988258a2fb06047d3820f1e9e011c049806f04063de28bdc5d903b93d060388f40a22f046404b8039073e445c7a15179808e07628bbc0710e6945d60bd8ef8a2e7) (ReplayFast.packedGroup 6 0x35ce10f8dd28fcb08443f24b67880610546dd48c18316291c293853524f51f963f286691182090c413832b067a096429c818d0a4e14d40c7907b00a2173423a821b16ce076c26c82051ab633cc6b98453098a2d925b3c2051aad1f9610d87e4918319446a947e58cd217a4121882706560cf412c81f5118218f43f24b3188a64132460c7e90102194c195833d04b214e42938473022a057422889ac8fcb1fa42f48019031a063c83d85cd217e1c0c6688d7d08a641343e1c3f10c091c0e19c853507d649da334c827002e0064195833d04b214e429783330a4e0ce429a87c3166209cc9328211043e086c3b386691a9237b43818d908ecf0ce429a8ca1196e32a4381c5cd0bde0fac93f46698a4e14e4413852f0a6a1f0c19e8333166209cc9328211043e086c381847504ee00bc00b801906560964121866911821d9c22992711df236723b3c52f0a6a1d9c6be8d9d1c620fac27d90528ecf090c55c818b148e06142de91150fc61d9c3f248c19b4a114c4d6810b0cc119a63348da50b7a445422983f90f271f8c3c990a88cd317841cf82430c0e17bc5b38d311afa17342de911508a616c43ee88c10cd21c025b3c5ef067214d488783eb16ce173493fc5b124ef076c33b4b678a5e0f4c29a85011a6a343c6a7845309d22d9a381c01700320ce429a80551942350469885ef0b960fac2d8867721f21c0c1f884271a7246440ae5265867a0ccc59882730a4e14bc29c85350f86209c00b80190656096419c926524ee3174121927f075a495c109820f190231c42f785cb221e0fac2d88c67192219dc87c8703084e31e427c8c7d09d211e45b7527fa4ee3174121832b067a09644138333166209dc932802f0a7206140c5852708ea31d42de911508a61f8c3f28a4715721d9e39387930ece0ee42a480e304be02dc1428b6301360db41a4856d034e1d343a087a30976065293bc33d06662cc413b8107031e0cf41998b3101f209da932cc8924ca083c0c08d90a4cb32240238d48a4af495c02a804918d1495e63a80471a692cc692b8b3124ca31a4934821f03ea17bc6a052659662495c9348211042607d42f78c809663495c5988ca1042607ec65b9275194949660c792589663149c29c8827009211d4195833d04b2495c93b9255009249fc69a8453166209949328d2ca4ff012410981fb24fa114c6d292751ab549f604589aca4ef352410981fb24ed49e607f8ce6a4af209c023925724f2322293dc12f09a62d9293cc205043e49de6b78ded24eb17bc0fa52578a4e14e40c7818d20f611d4413804706560cf412c925718ba081465281f50bde087c65b5257831e090c92b84531662499407f9272a4cb2cc4297833303ea17e437a8b6b0c6e2d8a92bcc75040a356c0fa85ef111b087c6d2482786560cf412c925d24ae0cac19e8259031a0ccc0c7926524aa230c446827704e6071401683a524ea49c40858826a4eb49541d28cbb1a8a36a422788271bae042445ac2111909223692a818d031e22d44468dfb04ca35ac0e2802d0b4a07d2446c8b5031e03fc0c6818f24e6071401683a51119495693a92551975499692b832b067a096429c818d0666149c0c78475074a00b40e2827324da49cc45a927524ca32ea93ac23f04863512939d27304ce098c6b752738a7214bc2938535199a0994673526d831e03fa932cca5193232841318241116949760c6818f24c9495e92e832b067a09640c6818f24ae09041218ca124cb07740e1859d0059495e195833d04b2495c92e92650a4e14e423a926d207a230c0859270918b0db41c648c3831a063c46188c5005949c69388451089a32b2938ccb308a63682937c107207949b619e818d0666063c13888b5111a00b4464888b24da230a446c8cb118a2234936c0ed19aa114c64c526586560cf412c9257031a063c83d926524d7499c2159269a4d207ec1088c6ca4d334b41028c68a4cf499c10982071a59499e6a081fb1acd4996195833d04b2063c0c683a5005a167c92b85390a4e0f342399265042607ec3298d66a4cb063c0c6907b1a5a49840c7818d074a00b483d8333248e332c13188b4a4c7042481e5261821640f292ec32b067a096492b818d031e35ac92e802d0386498292ec32b067a096492b8d6b24ba49860fd8d44a4bb16740ee5259821203da92bc539031a149c0c781c5005a0e942ce847524ae32ec92c81dd1a8949661d28da9047e23142278dd70426194c6f452578a4e14e41d2847524ae0904462925924ba497e1098cb6a4bb149c29c83a508ea09044629259195a11343298cb2a4b30e94229845124b2368292dc6531b4949661d286551b6d495e2ce83a524ae090c462845303ba34d292bc1dd194122d60c6818f116a22cc0165255848232820edc2b503b5494e05a8196a4a3187c31285b0a49f0eac1d384f8a49b150c925d01b0db9492636c86130a75491e0e381c504e10efe24b83bf087149162b181870a8a1e8a921c4af09a549061178276a47f0e941d4846ca47b10e421885ed20a946c61ba91b0a47718041f1842ea47303440ce452b8a6214ac27d52378ac6159458252198c1e111222cc54b08b2486213cce351e8e083478e427584f20cc413a52358dee48ce321922ea44b1acc9124bc7861e0c245e352318286134a917c3870de548b62fc81f2a457150c81c5229896e048a913c52109f5))) (q (q (ReplayFast.packedGroup 6 0x1fa46ad40b980ba063c0c6907b0062076c17d80b90986431c1ef914d1ab5130e23c847b0c9614e419e852f0666149c29a818f04e649e225dc52f0666195c32586f31c121cdc70640b980ba063c0c6907b006206142f781f50d7e443c12f82c90c960ecc8b684790172026469143b3a32236b217dc05d2245076e02e818f031a41ec0188d7d040a355c0ed8e86850b11e424841dba0921c8c85492650b0e33441ef87e908f2364202dc031193a072c15b809b015a171c11a823f00b61c7438d871f2092429c3d8821b02b6192c0c7818d20f649740288285092211e46c08d9d19f6076c8ac8dc8850b36b405c8d9122b2076c704415b8a7214bc29385351d6e34c402e9269221e0fac68782fb1a9d016e64e82b7013602b40ad805d00b601646af8d19221e064e10d8d8082b700c404140b99a9236447e68d08815b14e40c6818b0a4e063c65b8c811ba636fc01883ff073e017405c815b047e35040e1907b08de10cc6d28a89126224cc056802d00a2340474390490e0a04a41d9415b996e32046e98dbf017201741ff80310a7206340c58527031e08446a081c320f611bc2198da515122d64499802d00a207446808bdb025e020c85c83b2817306340c7844f0172369204dc2b70fa2320404d818f031a02e683d904c81370adc64e87d11ba632040c7818d074e1e540e2802d005e17ec6d2840b042235040288d010136347405c82c909b502e602c811901061c6c8958fde813738c492a409980b20464041871d0e361c7c824872322561d9485483b3016e02e40af815b050a162c2c684c3097604bc04d8099032615a41b6870922391f463ca8c9d0a5e14d483b8d991c620fac27d923d0fa136660e58ecb0cae086c6cc4ecb9762072a64ac16903052ec632b8c948f2b1e546368c9d18fa317476581cb0a720cf40c683330a4e14d40c7820324d231c483d8fcd08de31d463284d3089e12fc3258273191209945d847959d9632740c6818f040a086c9348ca51ac6355c83d80311f9a44e46ad8cf3089e458c3ca81770e42344402c8082a4af192c65f51399ac6102c6ad50539ac6356c696844f047e2d62765c2b720a6320264ececb056e44dc640852f0a6a081410d8c9d1ace36242fd8e31104d3b2e15b91371ae60cf41998dbf1d9644e292ac21b1b1144e615b9137190235cc6f68cb7031e100c63480ff19c144de32c81caa24300c401b8cac9d97498413b4d738c9e072a01ac0350062328264ec2050436359c1f58d88992316a43164c69812e120489b42b7831a063c15b821f18ea41ec460c21318d10ade0e583ad0da21b34363821f0a4e14d46388c8d1922173c79a866f056e134a45ac60d217d2236271893a904f13ec82a47c783a2094a3b3c18d031e16b4765472588c20f32381c18d031e44822dfc5ef0c09105e1d683f111821d6c85441cb904e0cac19e82590a72149c0e58cbb082e11d46d485bf190a011c92a8d450e061c9404687591bae10b41098de88eb3113c4d647259b861c9467292631bae113c1f98b588e4b370c39283f5022626aa392cdc31bae0fcc23d8b5a8e07072c195833d04b2209c20b8da90b7e321402392550a4e14e423a8cbb0e0644c40468423135a113c6eb47038396209c2df8c85008e351419e833303f6084c6b58de90bde07d421287c704ed16fe0e5832b067a09644138017003216fc334c21f1bd116fe1088d450b9a14e419e8333040a086c6b58d8d0bde07d438185b10c2a1fa489c441780aa012445a8d448397209c195833d04b214e42938669082e1d9c12181cb009211d42df808d0e4a495c3ac927113591d6621682131b491c961218453135916fe29a852700920114269853908ea011c3b382430b7e114c5b287251ae644c467d47258316291c1958339025e2cf40c082bc8b7f012412192570b7e49c493e45bf8426496a0e5c32b067a09644138669082e1d9c2df81cb08a6495c3298c9c8397105c334882706560cf412c87670b7e22348988c79048600bc6b9925718ea014c63281cb0eb21c94932926118c1499604b80b69ae714e429383ad07ea11d45ac488d904e19a420b832b067a09643b385bf0a72149c6b983ad08a611d44464d73a4ae31d42138c9d84263202446c3f1104e19a420b832b067a09643b385bf048649846308b31193a26b22dfc24306560cf412c85390a4e11cc63e8451135a04544468c9d075a16fc21c4c9d98ea0f0c5b281b30a222da2446cb5923360fec63c45bf8ca232520e5c5bf0396090c0e7926904260a8c2fa8c8121f232323b3c5390a4e31740248047008a11d492a8ca1042632dc3299271193a32b4293853509a612fc5b24417882e19a43f2821f196e17a465b8827002e0064195833d04b20ccc102821104363294650876703ea17342d491388fcb063c07f826f040a329220bc669104e0cac19e82590fca105c4468d73043e3384936826f20a708146b34d73843e35cc6d28055209b08446a04d7387f22cc2446c88d043e36fa446c5390a4e17cc83683f1083611d444692610486335422984a313592236598888c882f1f9482690530a72149c23987e504860204334882706560cf412c89ad022a35cc1218081082e2d649328438882f0fc420b919b1b7d499602a818f01fe09bc93350538a72149c23987e504860204195833d04b20f4c8268d7307fe10dc5ac504d88a2) (ReplayFast.packedGroup 6 0x11c04d821d0426060469840b9813600d40c6818f005a08741d3852f0a4e14d40bd81750302134c67a84f91a2a35f46c084bf09c6258a04dc0350172163404d40b9811a02b60e181c524cd026e04d8d7300b5026e046805b006a072c04d9263011a37b419e833304ee3384133808d1bda32dc02d8035067a0cac92c919303ea33846df87030902011c1298d41047e2cca04dcded1b4a0cf40c683330a4e14d40c78d6704e6099493382030ba6011c0ef8d89005a42541598df109b2340426288ec811b44dc02dc05b015a026c0e5405b806a016c0e2858d011a0adc05c81db87fa10246ce40b9856e023402d80ad0bea07d412f80b90c5e00d40e2858d03c60a146ce81db0bba018c04b847b227d0a160c7818d00b60714142802d017214e429380350b1a11bc227883f012224ca142c2b7011a072c02d8035038a1634056864b0fd202e40238285089e03843c787b10922084c665847b1a710ade02d8035038a02b42fa818d031e0e9c016808f20d90a160238284811b072c02d85390a4e00d40e2858d08de02b432587e901720cf40c6832b031e3694227803b011a0e9c0168047008a094c6a08d01047e171420b840716b10236670858d1b4a06340c78dbf07e611ec4a08c39140e023401640b9815a072c05c864b196d02e602d80ad0fd2326401a81c50b1a32b40c6818f081202e4023802d074e32c423d893502b7024442240b984263282056c58b006a016c0e2818d031e02b46e980b9074e00b4023821302b902e62c580ad1ba6376c01a805b038a16346d08cb3031e36ec1fb8c6905f63372056c03500b60cf4199818f015a011c38183b2815b00d402d858b015a14e429381c50b1a11bc0e5833d0656094c0ad80b90bf61c241428759011a41b205cc5390a4e11bc05c8b63050a113c38442859b4a084c69a40b981720a142278759011a2d641f984091b7d0a166ce84791b59056e0c6818f005a16742d5862c815b08d40ad80ad056d056e023925c815b07142c6815b015a102465b823f1a8102b60e2852f0a6a0a1405685fb0e1208fc6a0821d1a6238c41f58826850b16340ad82850e13497c6504285847e113c6a08d4922020a122c5c03500b60cf4199818f0bde0ece0fa827705f7041c07c42b7996608fc0ae415b85f632b2003c44f000d016e02d903d00b6041c01a40ad8a7214bc2938535196208fc75b405b815a072c1d9815b06660cf4138805b065602b4129803503160adc2d388b310c608fc05a8d3911c6450485242b780b602b401a858d0b160fc493385390a5e149c29a8735056d16360c6818f074a0124016458b82b60cf402d832b015a094c01a85390a5e149c29a846f24ce162c21282b7856e357a2c5d2670a7214bc29385350e6a414c15bc1fb1d6d056e056815a80b702b402d815b994a07ec650405b86660cf40ad82710a720adc19580ad04a6016c01a81cb0a4e0fec2c6846f0b16113c384871b047e2d6404687588e3734b48a38ccb0bce11ec04b8263227d1c260c6818f005a230c384893e8b1b0ccc19e827107f606340c78049005a0ecc2c64709847e11ec665458da4d6237a2c5cd3519aa356c11f847b04c62cca261c3f31b490ade0ad82b685f708fc69a42b7867a02b40e585390a4e0e94237805b066609c415b82fb076749cc3259266815b016c01a81cb0a720cf40c683330a4e063c0e1907b008e11bc01680ad02b609c415b82fb24e6192c1d98d67199a356c1fe847b00c645b21d9c263040e338217dc8e511ce113c23d8cd4856f329464c818588f6098c473415ba4de00d2056c3a7006a32c46ce844f107e041c1d38d5f067a0ccc1388cd904c6239204cc1c3008e00b202dcd63006a06342938535031e016c04c820703f6080c6e9815d1b0a070c83d80471f9a42540168da119fa377c26c84c511da098c0838cdc813719346f24099867a0ccc083827080b740f46b18cb3006a0cf40c6832b0666063c1388cdd04c620ac414802d008e094c0ae823f134500d664e82b7013602b401a81cb0cae379201ac185006a016c15b8c9d013602b40e582fb02b60ecc2278cb1013202e21d9cd9d08f2192c6d6415b830a00d417d8c9d056e026c05681cb0a72063429785270a6a063c83d864b02b611e41088d48817302e46584035831a063c01a907b22410bee0c2809b05f632c41ff8c9d03960adc05683b30bc2495a1d9c05d1d9d0bee15b8c9d013602b402d844f05f606146ce83ff0396192c1d942fb830a327415b809b015a072c19e818d0656063c83d8253031e063483d85390a5e149c29a865709863adc11f8b6705f5130e32b818f031a41ec1ff82fb047e354a17dc18f031a0e94297852711922d6c01683c30b0a2db42888b70800f0fcc01d849122da1ebc0038723016d016e02d818581360adc64e8ecb0159016e04d8539031a14bc2938535031e016c1ff840b1b3a41ec0adc2111d6d016e64e81cb056e026c056818d031e016c658805d0422328483d9121195a192c3ff80b988f232fa04cc47b0fca326202dc2110062327415b809b015a14e429785270a6a016c75b805d043642d40ad405b80b6327415b809b015a02e40c7818d20f636740188185040a086c6af8d810bde07d435f910f1f9a097c1648d19013233ea05cc03100ba42d405c41db9b5a076c66a40b9993a016c15b809b015a072c10d80b883b7)) (q (ReplayFast.packedGroup 6 0xad46c686cb2096380a210c0871bae02644158de9085a32142108dc300ba19a46d4803707e244946ff482b9056087c64290950e1119a60438dd7013210a464284270cd120ae3668dfe8e131b446c640998e1202644158d2100da01ec446482b810e375c4158c850226026403888df1b8605546b5852f06660ce429a818109f2363417984e3059a279a46fc709013201f4037888d9b86100c64247098e1236a404c8057010e375c4158c8500d601bc038806d022633946b58dc31a4222340bd81bd0bce32ec88b8d049057087c6f487091b52026400880871bae3fcc19e832b04b208448b98d448e13026402b80110e1220ac0378c85043e084410d8de91a8a36342e688e303bd20ae6b588df1ad61c2404c833d0a5e0ccc29a806b00e201b467282711b86348427c826309c62eaa384c709081e3212384c09900e20fd46e140998396021c6eb81110e1237a404c8043009a321410c8d4481331c246f480991b860e9c0c6818f105600b46b581c304023512446c04f08c6434204cc7091bd2021c6eb88e508c636a41fb83d30e1237a419e832b031614bc29a818f043e321402180d702ea095469084f9111a0262472c33d0656062c0c780d901ba013412a47098396021c6eb870920de370c088903d19ca12043298dfa91930fe41ef4709810e375c3848c8520de370c01a8ff31b520fe408889fc8e13072c0c2c10f0086024a043c48711921c2465d8087067a0cac12a810d030923266428087118708446a2482b831a063c0e2807d0059061629c818b0a4e063c06e80d7009e11b2043c7091976121c29c818d0a4e063c02688c31ad6021c83d846d21a2061408088de830b1c2465d818f009a063404381c3005a0e9c6e188c31ad60cf41998ce504e20612043c08711da3482043c8e51b8623244618d6b067a0ccc0aa882b19ca11ec1388087217920ae035882a91db230c6b5806d11bd021e19e833301c611ec131807f04e2021c5d348e580e220ae64288c310552326464841519092326464807107f6370a464c709197601340e1818d031e41ec472802c918706340c788c311923214037809920f623961d38da907e6370a464c8c3031a063c1ff840b1b8636a403e907a91871c2465d804d118601d4037807d00f233946428dc308f623242e681df11ca086c6c648e59a42370c29785270a6a3f3415a8d051bfe135427c84e309823142471c0371f9a0ad46828dff22464562464c6691909230e3848cbb009a070c0c6818f005a0e9c6e188c319ca11ec49a818f031a070c3848cbb009a00b429c83a7090e370c672847b0a4e41ec23690d1021a321410d8d8d07d603bc464910f086523261d38dc30a5e14d42808d2109d22562461c7091976063c02684870a4e14e40c6907b08da040c868470981561c2467288c91186237e1028c84919335ac03a803491871c2467280ab00d6072a04cc18d031e0262384c0ab0e123214461847b1b8601c40e548c3918635ac07184870a72149c0558473067a0cac0c5833304b209c41318a5d175e02d459948c38e123214055806f03951c2607184870a72149c0558473067a0cac0c58081105600d412c811500fa1c246e1482b840a35aa3f2c2b309a91f6e1f880828e1311ec38447958ade069a142c285006a01d4035879500b51f462a783570db91e561d987658cae1d661028d788e4b427c20bd00b07190a16142803500220cf420b833304ee19640c585270a6a1d640db849f093606043924759850a00d4008833d082e0ccc13b86590a4e14d4089849d09461c9602d817d0fee134c10f8ce11bda36946808267097e103c5d4471d80fa464a38dc54f0db91c264c089af016a281a142c4170a5e185c17f833d03160ccc01a8277050a01bc84781150dea1c2438d89bd12ea2634141834906da268c31489c10a9a492a38dc5390a5e149c29a8281132627e4076863719cd1c264e18703850227c2142c33d082e0ccc13b818100b60454142458b831606da142c20524e633346b782851ac5105e20b864d0c9e062c29785270b0a06dc01a80850229105e01a864b00d601d402d83b3840a087c6b342fb86360e6215bc21b1aad016e01a8011067a0cac02d8c6100ea0adc17d8bb1056f00d402d8c6100ea0ecc636405b806a016c63c807d18da0adc1d9c20719010ade01a805b18f201f403d833301c60cf41388c6d04c6162c0de8c6718ba025c02b801106560ecc2e382b704a6105c0ef458b98da080c6384417852e149c29a8fcd056a319426a8c8d0982046401c88eb08131f6c09943b3806a016c63c807d067a004419582fb84b20ade8b99268850b11f44e140b988c20962046c47b1385016e1e980e3006a14bc29a805b18da01e463384f909c6023463e81152319023601a805b18da01e463384e30a5e14d41e984f918ba0cf4195808d04ce32243278259190a090c55f80ed16dd023601a805b18da01e4633852f0a6a0f4c27c80e3067a0ccc04682770172138c62e833d0656096464282431366194c2518c8108022d7a05cc33d01c60ccc3278276811b00d403c8c6709c614bc29a83d309f202346448481176d023601a807918ce138c297853507a613e44e38653190210042518baa80b70f4c071803503c601fc101817718e100d60e5803500b6026c04640ad8b3a167c016409b8ba201242148724811b023405680350172) (ReplayFast.packedGroup 6 0x32926c8c06b0125343e06a8d0e9b1b12bc8784d89815642026c2c377034d36060c6828d202135f62a783571afa06520a5c14b247135f681887869af3125c8b84d738cf21b6a6b7c8c90e9935ae03c81f49acf1a341604d638aae33326afc3bb08e1356e1618b3309ad355e80581a69aa70dac1b68ad49a9f0d7c19b82ad04a53526055872a9a8b0c2457a4d41866e0ca419e8d009a730cdc19482be9a6b04e40164d31851e234615f82c100a20772466c8cd11a216c2691c56d12b934862a5854f152d3476146802c9a330d7c8089025051e16c268ac557077631a42684d11a012069a687c55b033932b63588cac9a1309cc67382769a0b013c21c4d01a04a459c1a14cfd86da0da457a4cfb80ee10d2679c07507d5339e03a86be99cb0a3c1a14ce18b36165c35e4c6598ca0b1266ec343204a08b42d84cbb86be32ea66cc1d304ad335602783d08ce719cc2d84cd1887210bc0389054999b0eec2364ccb83a2095a65fc3bb09ad32ee12a82ab85560d0a659c14f0339096e155825a995b1aac2d84ca986d2406a652c719071932863c381250cf2135a64ec569034d32661b681a6991b0d8c06a82588c8b191473b4c89845a1852642c15918f315a40d24c6d8776319a634c53108d9319e0a484d698cb0cdc12d4c618c7a19042d84c5d87e645b20edc34b2499072e0ed81ca976f0e149124bb5895e48c25d8c56f23a92ebe1b091dc971b0ffc8c84b6f80ce461a135c03f04d51de61d187788edb0e8c3b6477b87461dea256c3a309590a260e082888ed307043b4443d874210f24acc35312b1237e2b788de8d4f0dd4353472b86ae1caa38fc0710e3d1a1e2a3868696cf17340ef475f89021784133875e96bf1b1c8624b3380aa45ea4b1c42b22ad1f4e03e87d283c301540f0496186f64024404856f11be069434c815509f525662a69252927f15341c6901924a524c68388f4504a505360a6819c91db15bc3fd90091012069c471c2672445237e1bd86e291930d5c2a787410ffa06548ed87868d4f159c35348c38ae60e1437848c18aa6126c2c2488d8ade402440481a505a21b8a415c6f92131102604b803908111f0e84686e28ecb09cc13b809f23ad1d661af91c7057d1cb61a591be8e57153c0cb47238c520962233c3870c861bba16ec45d08ce14ea16dc2dd063e0b6a38fc423030916462e9824f03b9138e03785f9232d12ee71381fb1c4902660c6818f01311196008906c883701cc07f43b3876636ec2038d9c87670fd41fd8da0856f05d427d41db83b636ec1fb8da0832718a406c409b8042432204cc1c3009a00b2043c41b01071184838405b810e00c60c9805b0766020c0d0803500fa064c02d8083034200d40f983b300ea01e419e852f066614d410f8dbf1a3a338404d803108ca09dc6f685011bea099c04c409b9b7e120423d8ded0c9e374a041c21f2099016e0c9809b00b632040d088c0806318340c983390a6a0ecc2fa81f30e66087c1088dbf19c234746a0839f00ba174c0d08035196e00840088031012e42fc0ef81dd05660ad411a8d010cee0464847825f01e21cac39687230e0a1e6c38f92650b22232404184471b4a0fc483841f3843e49520c9c64b0976068404d805b09c6064c10d8d908327026c25d81a100b6138c01a82b700fa064c0f987c300ea1d9424087588f8717ac2e387c28ecb086c66847598bc2026c25d81a100b6138c3ac8031006a015c7674759843632a2271c1f309c6171c25d81a1006a00440ef852f066614d432591550cae0a1437983150d761c261f284f883e707cc271c09b0976068402d803500f205dc15b41f38cae12ec04d81a100b607cc2f78758856f081415b41f38976068401a801122e6171c0ef80210136016c199833909c60bdc3b2833d066601d40f9864b04ed138e0e185c7067214d415a8677241d068602681a08977026c5d882110cae354a232c33d0666423c8f683ea801b00340af41cb8396374a0d0c5d304a2077204dc17502f611943848181013612ec215842509c601bc46f806f0316063c01a81a121a1138e297853509f2223410185350a4e134c0c6818f19e6357c4158d5a89770604384809b0a5e0ccc19c85351186454404982f300d601c427c888d0406357c2718ccd0b8e0cf41958333067209c41078d2d03be0b0433c89e7138e0b4413384ba911b080c688409b911a026c8a8806f11bf043401a409b9aae026c461c10d010a00d2446ccf51a2a063429785270a6a063c215842509a635f427c8d81105712fc271896312c20224016409b9a2a01940de8cf50a5e14d4049806b00e2334427c8d8109c6179c415809b1e8a361465483fb222d20ae67a85270a6a134c6be84bf07ea311a232c4650e13004402180348b1b017c89344658b1a06046c484650406359a2c6c18108ca08741038d5688cb06340c781c500de16340168035074e04342328669885e024a232c46521a1130e1348481171a2b3a210c4c51769072e2618dbe815b06340c780ac834318a406b409989d22eda043c099010e375c0d08c850846370c2168de90bba0fc40e5878b214e3d0c69086d102f236320e5c099010e375c0d08c85085a37a43348da9039635142e2804107e209ac682817f0e1106860e588c2833f067c0d0911c83971084008804d0395108621082bb105637a421086690a6a149c26985cd03be)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6419b817d05894c1e2858511185d4c16146813902454c0e0398075227d4c064e0827f13594bfe64289dca5c714544df52dfa5c64b7a97ed071056a135a68ed0251a3a0d0a97dc7a90af14be6288851513fd4b7e96f89bca5ef168c2cb868ca24b070c0e49124a5eb01cc0358182a5e726341408992a24b16bc2cf9124a5e31cb41a5901aa5df262c13f898ca5db15941b6905d8af241740d352eb882e069a974c30915654b9e28a8511182947661b891d8a5cb0a041418aae8cdf0b043378d67a3ba359a971c2810506268a970c61b03b5116630d835508b14b7e13e89a89bbf202480482290706377a96ed287222632120a9c01d0022054a96dc36f06da2ca290fc07909f11a5e599921f0d2e11c295ec4a90a011d0e8d58fb08e370d5c3a087fd0e561c6c05592bc8d071a0c3a152d9a19a067296bc5d70d1d4b2634092c8976b15645da40a5814a34fa96ac013002203e2969c1df003a166c14a52d18aea1bca339d0170ce614ea967c31907314b3633a829485b30dcc16c52cb830e062451c4d0f86c6343a0a6c55906c6033c0a64df1870637c2964c67f17d94b1e1a586dca58b12d429d50ab8bee42aa961c37306f6303a646c62919194a262d19106a43b009400f921ca01f4a2480746938baa1a4a3a1c34f0e854b062ea868c8e871d0c94352bfa1ce135295ec61704ad19c6338868ea57718ac12b52b98d66440a95bd02f0f054a561bf835b25294ad614982f4a49b0dbc92652b3a01220246ef52b1868a4a92957c6170cf21b7a956d28720621a1a955c357101a204c8fa8ca48e8704bc3a152a980860362953c29105ed0a6e3fd873f069e403c14d8786a54b0dbc951c30f07194a863c0880923cd4a7e33786b89c4f0e14713529d8bda16c28fac35723e91c3e093812b0e1d4a6e0f48270a53301345b35297a44a408a6f8d009101237c419b8ddea52b08a4817880d0e9a377a949d01d2056479a948c5cd04ad357e24b8d5ea51f494c29890a2a51b1d24403901ca51740a43a65205a40a4072673c5ef19cd4a261518786a50f0d3c2a4812f03294a161b4838ca05f0d5c2a787410ffa40ba6efc37b1bbd32161b98c84a507165c34752818ff640e2817c72b205e1b7293fc54f24fb472c8fe518180aa46028fac7410ffa403c150878685b305642b482d923ea069293dc5c90d1d2f2e93d8bcb061a2ff293dc303060e2f5a93cc37f07311d0e3a182a6a273153c1ab91390e5549de12c825524e701348c7526f8fda49bc938c21304223932937c20f0fd949b6026804b057931c69358c71181d49ae35086a318b549a68eb8780a4cf0b0402882bea33306648cc40db8036004406d52658ade0dec0d2488d86f62232931c17b24bd1e561bd8794a4c30f1c0a89056a4bf1d8c02382bca4bb0f8c21b525b8b9a1724161525986de15ac1c687472365495e31780e304e9495625792538776415a0ebc1d7058549366fd86e4a3d347a43a6524b838e07141395247845e03e291cc3611966053c8cc51d3a4460dec2b791d2a44b09dc13980752199487607c92468ec70af48ee81dc848f1d8c12351118db24442907c4af0aae0eec26851639012458c1b98189201220243ca82d301c6066c1118276a41747ec03c827085a70dd42b788df05a60692902c7fb0ad64872672c6d719c947ee13b82710bea1afa83cc55720f147b633d87008297156c1b0814aa3bf19bc819868c929712dc29d49499292252c0165199a3ba466415e4df18ade0dec80488091be1477615e85d7058108f611e876aa3b70afc2e988d0a3af202446f51d58fae1e1a8e7c55708d947362fb86b8a38b17e435c51a38e2e2042833c38120cd44e63a491389c1b18ec70651978a3e134a8c9c5330a4a134a8c8d0190719463626086d2a30f01ac037827082cb059490b517b866e0abc12a516da38a0e62864c35f03a243228b3c21b043e08147ac4e3d840638f28b1c62f244545661ab900e9b5b0d7c6d651579ce6084c71c4c718d3e30320f9c1f319020874638514d8a6a14bc27c505386f6414a8a3ce47040e39ca89fc28b05e543c605590f09b930d5c2a78dc8a273201c36f41938326094a89bcc73043a320a892c68d057d3d163508bb09d9b3d147234e2b9c563b341108ec6a24317ac35c4df586ae403c3a4920a81ef01ac049801301ed1a9e2b4837b0d4e05646fa511d86f2479a88bc2ad068544060928182a1e31c5c3954dbb86ae36ea864c04304a5414e1148271206a038c31790530f2943161bf9066a17b342485cc5ef04e542d60e98758a14b47c491686eea13301bc8b4508d84ee09c42fa907780de1afa833c6f90731414e8039222a09b130436d4cb38ab232ca805c54b08a21b727efd22d20a207c403c84fc9e8b38e41008e729d9f155c8fd4ecb8aae4032743c54b1cef0d2c36d4e278d661bd2712c69911bd383630f8e768c8f191c8454e098c52095a701c56b239937fe02784d29bf73294409413589b613f2098c16707ca13f2002c135000a04c26fad007034937c646f91a3034937b6290853108e937a60e48d1c9bcb08a41c3864308ce34242fc90349b3b0dbc6ce4ddfa446419c3ca4ddb8ffa477a6ebc4531f01372636e90310e55370e28f92049b7f0cbc15e4dbb8ffa1d041af854f11921cac36e8337239d36b60a08d0e9b531b6411683429b3b1fec4038d99911a) (ReplayFast.packedGroup 6 0xb544dd47e5a0c6021c0378d6104161f925c8c40117211f9604383f10a4a14cc9cd939f212e42543f24b91a0c60cd4035852d00da01bc043833f0a6609c49ed93dd0bd617a4261c50103020cd419d82fd0986344c1018d168987130c667820319a5130e2618d591aee35c427482d104ce2e42261c4c30406364a9eec1811ad2080c6c553dba0c6008436c86d70386365c2d885cd07ea369a831c04707e2024c08983f1008e024c043833f065a4f7408bc117080e0fd46de41179b3e0fec6d1408787e24f6c043804700e24c441d3833f0a6e070c08b871f021202a4016939d0ff2418a9cec33f065a07640ef85d304b1045e1f8811727b6021c9ef939d07e24f6c0439311067e0cb49ee53dfa6224f3419f832d1b4e4f76599906520e14f6e08b93cd0832369c9ecd3cd038617649ad93d7840a35a29eac6c90d8235fc9d88db2a7a7383c3608e0a810f045c63b83f1279a320c2098c7f1666176419f832d010e4f463dc8258a79f081c6374117881a045a69ac3a7067e14dc19681c30e3e02a412c802d0ff2076208bd3cd07e2103c641807122ea4f342078c8307e201c40239311074e070c9ad81df1ad201842038dd480c306f414b839d067e14dc084810f19c632e40548061005a34d408b8d03097e10229e6c1c30b9a4a729e5c6551ba14f2636886cd1b294f1e85f8660a1fb121c2fd807d21f94d6e36c86d7074e4d6a9e2c655192d4f0e2fa86d90daa11ec324826f18c54f062fc86cb1bed4efe36b86d50bf21ada9dec3a70db214dc1a0852d0a4a070c3638d772156175c9ddc6cd1ae9473636b86d523994ee63668c8ea76f1b346e553b58d82378a9d9cdcb0d8237329d8c6d7056a4b5a9d7c4031b812f1e5e38bf3060a2f329d6c40b1b7a4eae32e8dd0a753197464b529d8db21b5c1d3929c972b114c85442cf867e0cd413986d51ac2371c167826517221a7c5ca53a79ba24e966dc83f9192d4e8e9d18c770806367a9d1c3f5081e31ea890c6d70daa44829d0c4f90d754e7e2008d82a73b10342098da2a73710042068d9e9b2f1b6436b81c3074a17642d843b18b7612f422683b08b731b443638d968b6f16e42db8db2a733425c24a8ff6a72b126c25286550ca603747559395094a126c06e93990caa388a9ccd3990caa129424d80dd040e3a4a9ccc49f094a126c06e8655261e084c745530f80de4c3a9cbc5d520194e5624d84a50caa194c06e821f1d5500061f9844d0b7a0f7c00090a8a25f155c89784d8a72712743148662a7231d043fe87cb0f0d4e2e18492848b8700dc2de83b6877317141dc41cf807a170c0e75273856a49ca9c4d389271639829c7c33906660bca9c3d3871fae101c7dd538d853a0a7c77d538b881e3eea9c4c3f50806396a9c3c3d307f64e1a05bc243016d430e2f390c28f27114c01d879322294e1e7e183f51fad37ee6fd920ca70b154426853838a62148c26853818ae2436a7adc5290b093c7678e8e351c9e07f47214f1d9eb608541048f1c9eb73ca40ff8f5a8f87158c3e1475b8aae13421dcc75b077145b61ad916ca01b1544806425b86be0cdc12d537fa2b2444c0d246c59cee1b141c6537d86f6479a9bdc34525454de60768484a6ef0d3c0ca52318ab248c2322c2310c8934862a18d209c070de4701524b867a016c30b832b04b1067e0c4819e8ecb492c3b2477d86ea1df216bc30305ad1ffe1f987fea25b0e748965191869246427b4c21303f63da285ac5c9216923b61b588eca6eb0afc7f382bca6e70d5436d537186a6065a9b7c32505ed4db600d801101bd28d62888a34a32346440cb47f982721fe2724c67f10f538f671e8f53040a392271ec21b1c794dae2ea83d0a6d3158c2b289a0a6cf40c484e53658e821cac055835f04b24d8e19b88c8a00b2324395833720091fce1b687f2a6c342744d45321a64226329afc25703a618129aec01b0022035a9adc5fb0b61335626a84d30d16013c1e6446b88d633529acc2f109ed08ce119861487db165c1f653578a62148c26a47c38f8615e29aac56324194d4e14189b6a6a30cbc19282bea68b070c9a2534f904609f4414534d86de1f7a9a5c33705163422659c3611965471e06c81d1238e49b209ec4b302794d26259816ca19f0a3c867493f86a624fa632c0d318ca11c289bd1370436087c6c553478692065a9a2c1c704a94d0e2e9862ca683425c238533f82aa13f23fcc4b70ff12a2628a8a88a67b145452c533b8a8214fc504533982d244fa752c241047e3a9299bd0710792424c2ea82c2a66b4c5c33051058b9e441431653338b92173415f5301a60227ba998c5cb079d4cbe4db89cb04fe27e2632c05518c945ee28585111641459e1af917a9c9b459c7268207043a38ea726d1671c82080c7264c918b363242996c34b11894cae414827f10454ca628a8c16a64f2bec55a89591459031e063802ca64b0a2c1c282f2827b0a3409e53238ba646723fcc28d0ff14c864dd8c85138d4bf615992fca63f262c1418992a19f1a24867531d93da4c6e14089be99bb0d7c66e5319896a1aa427d4dd79bae3e6298bc5d1079133562e88cd4a62b0cbc19282c49a6b011469a531391ca00d2988c071261f011c0494d5786da355a986c997016a25c2158c0471b210aae15882aa98cb0d7c027805318c94c2e9778992a6130cdc19482c48eb30d7c0e985c904aa)) (q (ReplayFast.packedGroup 6 0x325c10181811b3501763288e068007015c001844d089e01746f581a11971017600380570006113c02e81a10c9a331a02ec057000611342e0821d040e363c6b6905f212a03bc3608e008007001c1598723010e017400181a11972038407e8c9a80070174003805705660f4c04383db1bd632e40008ce30fd235a41028c83020210bc15840018b7a018c23d84910ffe1ebc3d680030e7641248538729000203c42c7827d0c390f6e003805d010e03f41ed847b22b6327a1edc2bb043e08746318cd320be425467686c119d503f615983d30fd203f40268207043e31bc03581010cd103f61038ca681c30f4c1ee405d80ba015c1ed80ab000e0acc39180870cce03f410f80e1043a081c3c787b10922124c2bb90e107be1fa42fa93c319a641dc023831527390f7e1cb8d5881fb02ac19f832d04b21b5c36a8deb19c616f401d82430fd21e2c5b58d69214e430c26e869f1e4a37da02ec0070c9a0acc39185d3000e01746bd82051af6081c6418087040e080c6c590950fca37cc2e18d0301fa37da1edc06308f6317215dcce3040e333a02ec6d70fd222d44a0847b19dd001e02b82b30e461b640e182bb00ba37f40d085d30c5a330411a844f000e11ec67483db19160f7c6f7821d040e364c6b8909520be4f4a1efc6571c210f6e1e986d70a5a14cc10f821b040a37bc6c98d71221e17bc67985011a4a484470784e9128d017615d8057010e16f422683db1916017401b912321510f6e02b844d0c2e0aec159872307b619821eec47b07bd0f6e04386d9067e1b5c19681c30b9a467c3af847b19d20964167c06b0202433215dc2b30e46015c1e982bb08f2021c36c86d70a4a14cc0e183db0342174c316823507ba16249088935128210cc227821d19561f9484a84d9059e330c26289528b13015c23c81a105661c8c36c85d30c5a08d41ee8589089e087410f82071956317c65390950bf2330c3608cc48b1311e4159872307a6021c1efc42f18710f760038cb887b70acc39180570cc20aee23c85e1010e1b6436b86d5038617341ee85b10136257c4a0844d089e16dc1ef81f504be0aec1ed84dd0d3e4efc07742bb889a00640ef80870dae1e643cd90490fce18e42c4879f1c020aec3469165059d1e7e04390ad0cfe0b3c0a4895287bf0cfc19a8d6d04e6099447343dd88f217bc2e680870db20cfc36b8335038618043af844d089e16dc6b6827304ca2e9a02bcc871b4e015c6d586571b71015e1598da319ae36bc23c8cd71b5e178415983dd190e369c2e68da30e46021c36c86d703861d7c5ca84510fd632bc3cf809f07be015c02e8c77020203e266bc3dd0fd2357410282031a0d2e566438da70b9a0acc39180870db21b5c0e1875f172a176c2f485ef1b5e35743039118972b1b6436b809b0c3236e43288daf0bc218e412f826524ea35723afcc3912822e521eecc871b4e0acc6d1808719ae11ec1ee875f0f350f7603186d70daa0f7c1ee85db0bca137435b8db48ebf1f9c3af8daf0ca236e2643c21d043e081c6bf8c771aba01bc1f58c869a0f35fc0c08c76993f018c23d8298990f4f546da47378daa37ac39b80ee972b18042d8403b80762e525c8c6571bcd16de0d08657198d0b3e226844f1a0e068464f42b3859e2e446d383d30b6e10d404385250a6618cc2688df30d021b3c25e86c317be362c6fb82b301fa340a5c8c5b707a61b5c29686d50a661b343638633191e384c10687c91ae9170610f8c868b6f18cc16785b71b4e37cc2e086cf1b1517062e0808702fe340c13587910e6205e468f868121ed16de04385dd0b6e1b346d98b911e86349c0bc93c89723021c3cc904904d6342c0bf821d1b2918ce2eb8b9081fb369c2e090631ad201a42f381bd073e1b54856878b01fa429c70a90c3218e17c426e8def0d760b240f3863323d9418e36b86d51ef317e417286b89c2b1b5c36a86b70d72137417290c31ad11f960288f788b8737e43608e14859f1f9425190630d860b3c83186990b9a2e44365911b0f3241240438db31b2a170c7e69193897e342a2e1c5c30cb2346a831c2cf20c60f4c36b852d0daa14cc6da87c9040a3572831c5330a4a17345c884d1059e0f4c36c86d70a5a1b540e190630bd61f242d89193040a35d28c9c4bd1099418e32e8e169e2b47b43c54d1b9c021b0c0774b918dae0aec8c9868c8fcb0b3c32e8f150bde130e1028d7a859f19649d485cd07a61b6419f86d70a5a0cd42998047085a467c329810f0562024c036930f04f6026c2f584c2821f0cfc196810e810f0fc43f28b91059e41c40438d170cba4e9268bcd1707fe0fe46d14d1798fe0fcc63b40878fca0fc41679071010e2e4463d93ad1b3d0b3e5c887e5010e0fc416790971a2e1c8e29b852508de068423642cf859e2e44028814916cd0b3e5c885250a661c8c94c8d1b1fe613545c883f10b9a18142f485eb0bde1f94043852d066a0cec29982b505ea13dc8318dcd059e360a831c40307f631fa68dcb910e4606843f280870a6e14942368d178cba4e9a391c5370a4a1c8c599846f0cb211d2391c33f065a1c8a5c8cb910fca021c9d78c8297231f940438419080231ea3f2c087008e1f945b3918117224e6c6e0410f821e09623f2c33520c601ac036806f0042021c36c833f0dae0cec0e180851722336c6b08d1b0fca37042e685b104e217ac13182fd1b9a) (ReplayFast.packedGroup 6 0x3fdc23180b8807700048c0832d06763ab2001c0030002365c02b85f90bee017401d4057800616e402b403786ae406c3e84003806e00ec00085d90a4a14cc84a8002806f00042ec8ff700ae00dc59986d70d1a0182031c207043a3562030c6cd0c52380202bc03b006e00042ec8b330a4a14cc02b842b1bd6018484a87e509aa18a47fb40618076000402b842b00c6365a02bc03b00ae00dc0008d9723022ccc838909700c20524196852d067614cc16080630bd613dc31487370d96363a031cd8b04064f046b440618002425c838803b0bb214cc84a87e51e61015e00083ad083e4f7a01dc0010076015c03093d90002365c6e085ef0101018610f80578002460402b82b5007631ec64793cd0d9a320a02bc03b000217640e1805718f64f349ad93cf1905015e01d800100c24f6410d8d8280770f4c24380011b2e17641d286d90dae00ec2f790bf086e0004599848722e241c201dc0870002365c01d805700c617a49eb4063806e08146b68d7103422e346534057867e0cd46378c830bd209cc645847904ca18045d3403b843e4f3a01bc0010c2e0e942ec803700c600ec64184870db21b5c10393c718dd00ee03180011666185c19f832d04b2365c036803b0bea023402b8dc0811b00ec0008b330c2e0cfc1968259059e365c2fa8063011a11ec15d408d8002365c01d85f10bea2ccc30b833f065a096403682cf021a05d419a833f04e214b419d85330a020bf44f180e1011a098c4cc8a1302b2344a070cccf19920b54676403b8c2e018c01d406d80022ccc20f9311019a41c2031c0011666185c19f832d04b200dc6cb85db00aa021c29683350daa0cec9e685e90bd617bc070842b12c6425c0668093056201b488182fd01e2018c23d847919d103c66208c4518021a9c58440e198f6322c637860708f2099488f90c680bb14b419a86d5067614cc0ba82f3274100de30b84870002365c01b93cd0be6198201bc00116660cfc19682591b2e021c01b85e90bde180483880cd13fa017423c8081840a358202ec2051ae100de0008b33067e0cb412c8081090e365c04384370cc241c42f880cd043e14b429984f70102121c21b8dc11bee13845004007867e0cb412c40038fca1352000c001006e4f34001808121fa001a01bc00300024f349eb820d27790006000805d000600046cf8037000e021c0708dc50b7a1134854878f0fc203c411a91290202371a078c0011b3e001c0708dc5089a000c01b80870b7a42a43c585cd073a1b6436b81c3234245cc00c85b10bde03f46b08dcb04120ad46c14003800e121c3918001010e1b6419f86d7065a070c00185cd279a367c63d919f01c2371412c844d0202371c3af82cf01e104063288dd081c300049e686571ba1000e00180e081e311f466d40e1800201766e0805d043a360a02ec00127624eda02bc2071ac1000e02b805d074e001c24387230dae070c31986cd0d8e380470980030bee484202ec057074e001c2438723010e1b6419f86d7066a070c6f58da7190606842e98cb926b616c42278d690be637bc1398265174a02444e04057874e001c04386d90dae070c02b805d01c2369c6f785f30b62175c6f983b10f221cc40ba817b0302347c6818d8b054243da070c0e103021b446bf40e1838603849ad85d7000e11342438723010e149429984d10d9a382c3f48ceb1662330c086817b23262822070c0070c2e0e9c24386d90dae070c33085f30b62175c10393ba80bb015c1d386d90dae070c6418c8b0be616c42eb93b880af185c31780070077121c33040078002001c02b861700ba03840788dc10076320a078d3cd18f610b48cf8653021e018e0318dc681c30174003800101c203c46e040fd8bb617a42f585ef1b8e37346b086070cd606f438040f180024eaa077cd830bde08246b040e180ba4f340409137040a03846b4405d80ba001c10f800101de00ec9e28c8a81df4f2c6e34063808e18bc043833f066a4c3c6c88d6119b609ec13489be80bb001c02b861700ba018c023807108464c44084810f1a6a0fb40ee406380c6087c63b40e18a5a14cc2fd84db00fa38c4172882680c7001c02e80570b6a021c3c98061043e317c9398c8f0d82324c1038f3b18dd01862fe913680bb000410e8207043e360c6b08c7b20be42549d940578002015c6e2865b1ba1015e0e183a7279a015c6d38deb0ba64d6c6b482051906011c0388423262201840ef40578386015c9ad85d320c2108c2e04057840e087c637803b8846044c9884007800236f49e68dd5007600046de93cd1baa0e9c36c8537068214b429281c30bae42ac9d88de30d92361a001c6d92685000600082b300063754003803b9bc2087c10e820718fe361c6b2905f2769001e10f821d18fe42546c34003856600045c885cd0002015c15980870db20cfc36b83350a4a14cc0e18dd9000637742f08607000e16c42f585ef1bc6359401d8cb504e60994102820318fe361c16790951f9a337c6f08cff09b21204210403b837a16f41cf803b0f16429c380869d2185001e00c917300020acc6ec80031bba181c2f080570b7a0e7c043833f065a14942998259000e361c7e6927319fe13646f084c5215a205c78a400780420cfc19a821b040631fc6b282cf04ee49d2001c001056619446f3400180ae021c00380030c96194402e844d000233bc3f484c31af6))) (q (q (ReplayFast.packedGroup 6 0x45ba1eec1dd05850f6e1a292a125490b6614383050d460b621dccf1f040a38da1d9d01903290e9e1be82f28577055434c84fc834306ac40e405d836606b402e81b5106d01760d083a7074a127c21882bb0dee15cc2c2855102f6008402e83b885770aec1d943b98b5a167434683a51c9221ec7e784bf1df50aee1b7801910ea0c4c2b582bb10261c641a5838c85770dbc1d383ab241a479c34c82bb11010ece00c888887530c4c1c6439f873e120423c8eba873f3db423d8ebc834300840d042bb8ae213da159c01910d90826815872c804f15c427c4021804e1454010850d12d5008626e802102ea05ec104426986fe42ca104c5150a260e9c1d2896700ae25aa040c5710b0900861d283a70102056c010865d2711056e2018419081e3ed2040c02102b61974040415b874a0e9c9c44081874e0e9404080e187ea100472b4087821609d2041c35920cd010602083b88103394c036c40d1cbd00660408019004f009c1d383a5010601b41d9858307ea373a041c027074e0e9408b858307ea3742036c3a707520e941d5839f270e15fc2bd853a804f0e9c1d483a50756020c24393870b0215f408b83b30a75008601083a7074a01b200cc019074e02041f885a50b3a009c203840d07ea18147e84027874e0e941f885a50b3a009c7d984010c0a3ef2013c3f10b4a16741d383a507f6104c013406d8056394c1fd8e548057101c1fa8e5c804f18147da4021881e01b200cc08106ae0e9404380e112ce056c10488590222042c00c81b1115a24b415d87830436231200cc0190056009c0108949074a09a44ae82b30cba196472d84531cf10ace1d385ff1ce6397c7148655090239b2134c3a7074a38747118e1b07ee197470f420981c2127442c41cf84d245620adc0e102262162087d36712b103f618b933881c3145404040878102143c04392ad090e0d5c2d585a50b3a00ac01080190b5a009c42c8905022212744a4895d0876038430b861b119a45f447980fd0ff646fa07ed009213e22b2070c54f08aa1f42040c08101c201741ed40f189460aca02ec08100ba0e9c1d284a101f9017602e80f110990176043805c81e303c407081cf12de056c01580210032009c08785250a4e155c4a4805d04122034070854f0b5616942ce85ad2366243c1f688f307ba1fec4028717115a25646ef88cc87db380c4ae43dd8b5616942ce85ad213a40e446690131209073e0ad80e1074e0e941d582bb0e9a043c28f81cf12d613dc92786b302aa243c45683730349043e1d283ab021d073e26e80e110b20e9404080210946024491e415b81c203c469188ac81c303842a78427039e056c04083a50f9e1d043fe872b0fa202ac30b839b892e11c20e7c05d039e1f3c104c7410ffa1cac22987d0839f03842a7842682b703842a783ed00ba0e943e78209039d0176070808306ae153c1d483a507ba108402e872b0e8a1d043a487a70f9e201c2bc87d10a36158430b845707da473c8df895280bb02ac21080e1010216741d485ad074a01741cd894121461a340ad89528737038404183dd084202ac02e83a506ae153c2b085790f9e1ff43e891bf0c2e11c40e7c2bb12890176070808307ba153c21380af016a02cc05583570a9e1f343e787fd0f0e1f448df90390cf6112c30c87fd0fa2185c3c385bb0e82456407083a508423f0c04183dd0a9e061c230805d11964d948be839711ce0a0448f405d874e0e947d98da11b4616ac2d2859d073616b42b087b5023a073c0ae805d1ec606f403485e72429073e08e81bb039e1d5c37f83d90ef111862ce801903be1c6c45c44218102128c21044278af215942b088a08843038404183dd06ae153c1d288450ac215e43e787410ffa45643c391bf024a19e426b884c87db15e42b2889c87bf1444426408387be160c2bf808287bf0e947e18da31b420e7a1eec08107b70e9c1d28859094603f20adc67f1f8103860408487074e0e94218815b012203821e9c36f07190ec6189919081c316b42ce80f10d1a121c07083a5109a20fc33f82b11f9e36cc6d8839e82b7121c1d283a702b610c4048885881c3154c070439f8afa160480b415b82b6121c1d383a50862142c048885282b7121c1d283a70862056c070851f02ea493a167c3570e821ff4805872a82b7121c1d383a50862056c2448091107d0aee3a087fd19424562159c3a5074e03f604884308103068449e854f010203f42bc8565113503f61ab83a50f9e1d043fe91590f0e049433c84d701f902060d0893d090e24d424489330102144449b410f821e1342158c44f089a3722134d0310fa108263a087fd22b213143c341a1836620e2078c3a507561544078810f89a6040633c81251af903f68df893681e30e941d5938481c30ea41d2923f08de02e630b808d81563722043c4bd097e35f2041c3a51b6e36e42bd901681030ea41d283ab0aae13448e7846f0cf2185c055913880db0e9c1d2841508063eca030c0431a0901760e285b1013600648c14057895e465c86d403b89a647cc26a4007841e3e5a001c5f70f6d000600180070002365c8c080571b0e0ad46f086cd0d8600ea02bc6cb0da200ee6f185eb1ba9001e00085d916660cfc196803b0002109c2149181000e0ad489b403b81064f42003c001166600ec2ec87e50a4a14cc26a8ff708c61184003403b80022ccc19f832d0076) (ReplayFast.packedGroup 6 0x13a408b80ee82f300040bc8c73041e31aa0bcc0010422086c69940ef82f209ac36b829f24f603bc2e585c70ca21974151906109c10a8e000833f065a095436b852d0daa14cc9d184e10f92000468d82a31a66086c63542a384822cec340820f1b2903be00c86d90dae03ba14fc0190db21b5c196833b266603be14f929d0b6217bc2f5847901de31ea14fc5a70c09045e274826b00021b5c1968335067605d40bd82bd022e010c086915105e64484151927b053d0a8e299852d09f6000419d832d057a0a8c00085df1a650a8e19a833b05e60a8c3658d288547000415185df1aa10a8e16884e51791045e000833b04d60cb415e8179067e14dc292853304a6195c28085e50c0e258c26981170b920a7c59d8b41075e36cc2608cf8853f000414f41178a661494269800106760cb415e86d70d2a197408b829f853e34cc6a682a119e1045e59d88b7253a045a14fd0b1053e0a8c67b46078a4a14cc296853720860cfc196800104a60cec13582bd02f214042f28963167a291c26992ad16c9179632e84728bbf083c0fd8d5889d309ac0008d43041e362a26cc54f232112f610984d884d7060413584bd000213a46a145018002177c2808d468bbf090411f8cbc89d3084464144d983f635a225ec21f0002084c635439d8002081c1098d2e84d700640bc80010db20cfc29b86d7065a149413581c50bde418c2d8865721f2172c328865d04aa11b425e839d09b2346c00084e91a9a1b0c6a844e984822d64108844d08a631fc8718cb489b336d43618db2873b149429b846d073a368c6d584e921c613642288cae89d3345c8308d9e873b0064292853708da1b5c36c81c50b6216cc83184071bb237846f1866b1bba00040ae81bb073a181c2ef87010fba445465a821121c631fa26cc001065a1494299817f21c613640ce84e9048214061218ca289d3000419d832d058a291c5b290af167912f600c826b0bde05e419f8651066a09dc93a806f0cba418436b86d9038a16c42e590f920c612f41088c8f0d86324a25ec1170a66149426880010a6e14b475b815d097a1fbc61f426b82f209ac328865d0bda43e43c6917709c30cfc19a827309c213a4280840f080e31fa280c46f0a66149426880011a5e12f41328ba889d3000439b8d4a89c335741028c7688df07ec1088c6e84d705e4135846f08f314cc29684f700020cfc19683350ca2195c32e827304aa13a46b28d771ae20fec23c84e1188113a6274800103f609f40ae8d5109c20fec5d544e9800207ec6a58d5109c2099459a446f800234ec0fd8d6084d714b429987ae82f300046aa87911ba21e4c6fc846f1a1a05e46dc85c507ea09ac3c590a709d235ec03490c3221a13743cf8e1689d31e3c3c88dd10f2637e42378d0d000235540bc8db90b8a0fd4135878b214e179464b84bf0a661494269910f0a02417c69584e9188d17960008d5503fe446c6bd90631c2d05e600c87911ba21e4c6fc878f0b96455470b85e508de34340008d550db21b5c296853309ee13843a2879b12721e742d890f50bde35ec0ff8069192e05e469582d5224d1d163c88dd1000235543a281fb1af51ebe89082e70f3f1b5c36a85eb0d6d140629685330a011e6e86183e11af6019c8878d2a8a03443c83185008f271e4c3c780011aaa080410c8d7b20be325a3c9c6c71c2d1e463c88e170a5a0cd419d85330f2636e43cd8d2b09f613943e98d7b05fa0b54601840d081e37e48238c968f371e4470b86c71e9e37e23c9c7910f2617b43cd8e168f271e4470b87930f371b1c6fc47938db21b5c2e5809b20d91e463c786d70daa17dc78c8d2b0f2237e483191210d6e35ec26e80650f261e34164878f000235546dc85c5225a05f468647938f2237e42fb913b0db21b5c038809b192e172c2078db88f2317dc3c89133192d1e4600082191aa91e3e6cd8001041e35523a2c019038a1b6436b840107ea37e46dc85ef0b9616c2237c0011aaa11bc1078d9a88df00046aa821102fe325a1d2c4af09a10ace00c838304520a2c8098d81031e492c936802d26064a6a078c33706520af2063c019017a031a02ec019013200d2010cc4d0a0e312200cc05d08de00640108511126e03c400c83a5176a008415943df9c06401c84f43ab862e11da078c0f100ba1d12078c05d08de006428a893a8033017400c83a5075603c40db923100ba0f7c2374779890e4bea3afc34927151d5e08592068e8b142c23742bba01220247ff82bb241913a62748e168e770d241e947378422322a398c3850de51b261be86c88e470dfc81a40198362006237fc0c904a51b2618a8e048d83150c9b9469d9d9a07fc10c8f768cd31fb4319c20f042607ec7ac44bd800234dc25e8d4c8b3b0cfc2ce45dba05642722e1c21103f6084c72045c19e2e081471743ed86b20fb22ddc2411d1516de7a582071e4116b672d85ad1cc116d607191d28b5b0fdc73945ab81c6169605581148b3b000412a458f86a6090c0cb458980020cfc19682548afb0a2c3b1457b8452109e1c384268a370c4c462450f891215e2262c3590636419a003c213000d06867a881fb1ef9006600c81a089870c5404144a19b7e0e62249c001230511be42c802101e224f2230c30f0d020d2c81c8457a06e201c18f8ca48197032c65944558286343a213c64304ed10863eb88c487b70dbc1ed43ed862a)) (q (ReplayFast.packedGroup 6 0x1a34881828305021ae443088630dee37920bfc1c50392070c3f288770cfe0a0c1dc886102fe1e8243dc66b10ce0d2c432903910eb201c436c719271521662a38877103305f4806466b90ba19ac43e816910b221944268819110521660e281c903860c5c89f8853864a0c0a426c54308430d2c1878421207119ae42e866b062e2194340850b11060bfc1a583db118a221c3c185730ffa1b6c2a5886f108b1bdc460466b8ad213741a5866b02aa0db41898416903306cc40c483f8cfe3eba41bc5431ced20c68ea838c905b0d243fa48278f2a495c911481d8a2223ea3fac5650a8a0e348c887810f0a02ac80487a9034e15e4071848702291fbe3fe922a8efb0db41b488928b77190c13944bd824a40321ced2f110ed0e3e00b8832846f05647854017802e0dfc1c0838f046e0c6c00b85af07020df42d386b9073a07140e186a106163d7c0fd8f2c873b005c1be88bb06fa0dfc13e88d6846f005c11b837f111e09f44454237802e0dfc1c08237071f234c13e88f4846f005c0d8856f03120df41c085a70b5e070c35c838f105a20c411b8822872b099c1328ebe846f1a841a683050efa08dc79643938d0222421aec4971999005e00b835d072606c42cf85af0d1e070c3f7882d039a35321c9c1c306ba167c2d780170d1e181c6a681c503f635d21aec017065a07240e1831b06070af40a49124806b07140e1839d097a350a00bc0350fea071c00f81c90726005a0d0c1c50386068201ac7f5006a0c0c1ac859f0b5e1a3c3038359116e0d7443081c3072a35f47d88f51024a4e32181c7f5060600d60e3801f0392005e1a1818b002e00d2181c39506ba1fd418180170386090c2dd40258486207200bc017004a043406b481d84823a223fac3030fea0d641c9882706ba005c012881c904f167c2d7868f038a070c30383b8903b090c40e81b101ad20760e281c3048217041018e828feb071c0e4834303621fd23d8c6810cfe23ea181c05b060640921dcc7b107710e9e0e281c3074d1ffe0e281c30b6d0e9e7a482071e3d0c0e1ac8393072a1ffc40e81b10386208c0ba81cd074e20c41818f2e903b0e4c0e181c50cd2071c78e864b04e606c49a747ff836220b23fac017003e00940c580d7006900c60e381c906b64d1401883428fdf1a0441647b1842207ec722419386b6005c0e381c3004a064c9a24791838a07243fa43a7838a07241d3478ba4a641b2391c36d06de22ba386c4950b0919ae2d381c50b5e072417982f9070a1ada303c681116d149e2b2856f0ada316219cc32505e50abe39b870c855b1abc3d841f38c861bd204cca230d4227a2025c2ad24961fbc1bf8d8104520d6419c926d0cd60e6402582bd0ca202648c381f2855b1fbc1bf8d8104520d648128ce5055e0ab480181d3009a177c33542ad86fe0d641cc804b055e0944161822919ca173c293864d055a41fa293c2770c0e09c2157c7ef20260dfc114835919ca40948be82530ba6149c3c882af03a2174c1bf91850e4618342f4878a8f230b2c26d8722855f0dfc1ac822904a607443f790110a4e1e4480991fb01e61ffc0da81750126409407182af22fa174c672839920ce177c6bc865b0bca1c8c2fc84fd1d8a20744138837107326642448996906f3d142858a20904f278c24489e0903b267c51189e924d62ec23ffc7ef06fe0d64114825303a2404c29391fb20221e4407982af22fa174c02583990ffe136c32d84370df618a41e6802b09ae4be450147ff86fe0d648be83990c9a1c8a293c35906fe45f41cc864d055b437c03a8722809708a43f7835906fe012c6a7924b0685012e3f7837f1b0208a41ac8399009619ac328837f04521ffc80183590fde0ab41a18099103a012c6c0866b07321954293481d80ee01f4138452784521ffc801835906fe1fbc15683430132149c40e853908da461c0e9804b086e05241e7481d86fe08a43ff900306b21fbc1568343031e06640d891c68057056c015881781c2394a10ec817103a087410d8e32903b205c793821f1c5d205e10792708fff0dfc3f7822906b2012c6c0866b0c9a0e623f7c3590676000415e82bf0dae05ec0a4868d266644da2cec001067e1674129864d0cd51fb600d801101b1105e20b81a48fcf0a2c90b47e5829240323f0c28b062e0b02247c48f0e7d1f762e4904a8fa71abc35484e88f93479c3a3873a87670d241d9873a8f6315d437647af8e821ff48ac90150db5123e804909e849f4de484f424b8496093c1a143fd811e0224016429987fa123c85b82988f3f2ccc99184708ed301dc1f442cb8c1a17cc274411f823e0b2c3b4873902bd078623881e102b91e6e3fd880520121c5c0d38409a2b21024395469586760cb400082bd0d291e4e2b8825c8033006466e4791803237a23c7c0191a391e2e00c8d188ecb006468047458032350239bc01919591c0600c92128cd700643b2409980320262303c0191169179600c92108bbf006463045b98032416a2d8c01924a102ee00c80ba8a6f00648a7452d8032432a280c019217d13a600c85b0805b006401644a186b21282270d06d0b42111223cc07122810b4602381de84d701241e541f1a2d20bdc0f840ef9012380a031c06301de09ac16886d70a5a1b5429987c90b710b46830806381de09ac03142a386024a1214fc52d0daa14cc8e693a0822f1a4487384d281df) (q (ReplayFast.packedGroup 6 0x16ee17f85a70b3e00143be828304fa17f4302892f11b60d5444b85bb11be203440787fd0e2646fc84e86d31246245c33c8c6d0d0223e2424c717032d211600b8841846a001213cc27910823dc40ff8e6a908308641008e428a5f0ccc29786f28d3b1a747668f21041a3d2a41fc551093e1612411c809201215bc41181a4906346dc9be482983ca3afa411d1ff11bd207e599805109ad207626d93588c1b47c491686ec89271994306866685db01bc02385d709250ba617682e906851c1e02f80970e0d20661489228902b152c21d851c8fff062c2ba84af08d22ed215ac2b5231d1f260c680bb24951ec612b879ba30211c2003c00702b914061c186d720b21b6411482710a02189c2c447918aea1e421aec55706b91a5636b86948497000412540e1880603823c8c1692571138e00084e281031544040475986b649e20f9c38703e50e962a883a48e8b172487542a786620a9a168c5cd05a11c8e0008d2e8e37000463546ff869e403a1b8c36123310b5e1b882d68c670cbc9a543a78b8e1d62186c5c721690aae00082aa854f0cfc3a242638aea1f4c37841b9852619da0d0c2291919064e14881611fc503260668e08800b1e6c0c9800481730e5476882631ef500163cd81c7038602e49a2825720060d8c05581b90f2206e40558723000902e605c879b0192185c0e381c303421bfc00282a7050223bc6e480ab04a60d7c0dc884d111d0686140882881931e6c0d080ab0c2e372443480c9106506863cd81c70386094c3cd835f11f2167c0e285af03861a3c34081a10772195c0c08633074d02e63cd830d0e3620cc44b81c5038e070c05c87b104a502e60e181c70dfe21a405c8897038a4d143d8c32520a60e74497479190d21c8e2a7872b0e92201c81c471b8f36064e0d881ab03250c36186879a8b6b0e1c1a143938206094a186c30d073a216c1a585b5103d0c360e381c30dfe0c341a48004861b070c0e386ff061a21741ce82a70e4622bc38d88a9101a1e0c2b1920d07260e3434c889305fe1e42186c1c3038e1bfc1ce85b503860c3444388c50e361e0a37fc3630dfd0c360e281c3060e080c107830d122234bc6969013120d16d60e281c30b6a05fc19282ff0406083c9a286690cae3c823cdc1c5002e22fc140882311660e7444588d30f3616d40bf8383060e22ea0bfc17f11891e6e0d4879a8b6b07140e3827304e218bc2da47a191c61e523cdc347069221823c5c54d23211df60e287ff0edf07ec1098f768dd707140e186bd8b8207ec1088e3a806300c400b439d838a071c1ce46b782fa134a335c549025e0c3c1d945bb838a072434c86a10d3e2424493816907060bf228cc64f04e912f61a4854d032906e60dc88f8873b0e1c2dd439386ae0c1c1c641b9800a0e7425c82a7120206e436782a7120200141ce84b903720e4c1b68518837320540dc8d7d106e1fec804889106da15940d38fff00be04643cd439d854e0e7440e8900873b0a9c002839d0a222134451439da55a2592181c67909790bd69138584854f0bd4002830305fe0e7418b877d054e1f9433c8607869220c2153c2f5060600141ce83170efa0bfc1a4838d0f061ff40d982a6873b0bfc2cf85af0d1e20643d88349073a20c41b688a2873b0d2441892ad06da2242181c303000a0e7418985198a9e0d240e1838d106200dc8c8878304861c6c303439d86da0dbc28c8237115d0c0e181832507390bd617a80050cd608dc0e181b30d6e2104414909f103d1ade38d874c8cd70bd411b866b036620a2335c27f0366208a28cc36d06d6223a1cec35f0366487499542f5800a0e74335836f0b5e169c35b81c50392146417f830f05f20bd40aa83250606224447e91e7200e4992181c1c903860c0a28cc66b06de0d240e1854f0d7a20c41d986790d02049428c88fc8d7b0dbc3e4466b8b5e169c35b866b038a07240e182ff061e0bd442989068cd70d243358783118a22ba335c54f03861d043fe91590f0e40e40928679120e146618b82c2873b00141ce896d12221d7c3c09009190a22ba1cec36f06261cec3c0880923ce242c8dd8954854f46e442442658ae6211211bc573246905fe3c090091012209a014c301003f0d2c65486da800b19ac4338369061200a400286a1110e007c1ce402982fe19ac43383090b4e167c0e281c70b5e1ae400f88770d1a19fc7ae8fb10dd643647d5827304ca218a00fc0290cd6219c184834b0b3e16bc42e801f0d1e21943408287109a220c8068125054e1dbc0edc7832715007e42e802902fe19ac43381c302920b0c33c87a1110612bc2ba830906d20d2c2d3801f10b214642a5841710de05543c54005805205fc335886706120da40e481c31e5a21d414b82370972052415e8ee706be0014430872f0f7a1af412081da8d7b12e426e85a7003e220c28b8efd0f2508de2cf85af10ee1a3441f402982fe19ac43383090b4e007c01485af10fa1af4351816d046e217243ac59f0b5e1a3c43286811f5d05fe3358867069605fc43e938b0f024024642885c82ff05dc0bf485986120da41a5938b073a1e0c80687fd1ae505fe335817f1106150c43d88670392070c3d086790cfe21dc0a482c506be0a0c43047a1869621d441b417f8b4e167c00f85af0ae205fc2a3854b10b221dc437868f029212bc3c5c78b21b505fe2b8866b0b4e167c2d7887b02fe) (ReplayFast.packedGroup 6 0xe0c4f3482f8746208614189f48f670d242b7837b06be40bc406874d0f061b8c932838d0d32055417f830708ee279a1d1c98506fe213c1ab929513660e8c4eb86c92012458c095d26502561e52364c54f0e7e1fec2c787d087471b2418d8359252a26cc0878a0b06fe0e8c3e687cf26c64aca375c54306fe15bc11481a12566282c3e6850f14251b260da8a1e80970c6c02545938ada284a0d7c1af143d04ae005868100be40746be8805023204ac38b815f0e56435439c451d8e9a203446f92650d32055436443a38a9e158c288857914321454243808d14010e862ab80c7078e4512150c73f0f9a1fec395900b0af1002e37582a10b261bac3d98899108622c4150800b0742208444343a18dd6002c1508545030e0e8c1d08719113e158428e48218ebe1e4444a47b390421bae42b82a10aca002c2a2818707460e8441783570a3a1ecc37587550e9220143e781970f0e1b742bc80ab20161f2c30b8833090e250c4928dc30df22544919909f11d520be1508565001615140c383a307421ecc402882f107a19e43c3482f85421594092882e907b002c1ab800b030e0e841d182a10a8a15943d9880523c2002c15085450aca0e841d181870a3a1d240cb80ab26ae1bac3e78579090e1ecc40290810fa2002c15085450aca0e841d181870a3a1d240cb86eb0f9e15e42288833123206c441e483380160a842a285651065215e15085651086002c2a2818707460e841ab882f0a3a1ecc37581250e9220143e781970f0e1b742bc80ab201619e43e58617090e2534767896890a315d4192832b0de64924131484b8baa0f22421c3a307420a840059245101a21443a692230ac615143e785790f2a11f442581b110852146425882183622082425c84b0542158c005854507460e8492287cf0af21d34406889924461e5423e891c90970a8400583a3074249143c1880d06920dbc9aa86cb071920be005818707460e8442d46c5869205642b484168d070a1c182868285431b14455895b0d8a20bc495800b06ae153c0c383a3074215b43da87a30e7e1e043fd874d268e456484f80ab11e239dc46286dd0542185c2c7890322fa233a41ac6c30db520be3628856904b028c016400b8d8a002c42c8884903712649474457845a08ac8d4400b8a86002c439800b08ae121c244848b103621c443580910a1621fc2888879095e0eec9298431028e04ec1f2802d018e110485144578ac215e43e6800b07460e843da818910bd034606080d10059067e1a5854308ae20da005c87d035206ac00588350aca150c419400b801606ac2a188b11132067c2c9c50b114d067e6c687910cf2225408fc309003d002e0d4800b110e150c1d183a1031215943da87cd107a143c421400b835606a444388510aca150c0c486eb0e9a0e841d187b50ff61e042c9800b09ba20d4425834b06da3ffc99692c70d0e069c417811f033e36b411d88248ce7125c339487d8a1622042b1854307460e84453818906f61ed43d187cd101a1d342bc86e510fa1e52428c8510a06212a440c1a90356220444148878a222292441c511109522062b1854307460e846c68679104220d40c492011ced21f623e895690af06c442b487b8d6607ca42cc1a910ad0b6e0f282da8d8b21643624877a44611f43ca4863887e00d242dd1590a9e4582181c7fd0e824564181878690b3218c0d9884310b615b442c48758ae2440a437c1c7005a0f1c2694869809e1d721f4c3e707d2165c00883cc90cf0f341d248658b321112431c1b31041177e1458317176d02361dd85df0cf234549c18617011a428a430c30925e1217633c86dd0c2e345242dc1ad0366206a42cc54f10651c362a9870c90831b0c46f4833869606241d183a10f6a1e043fd87d3918a1b3c73b47c98d6613f23dbc09103051e8622081c68d8b06d40d9883488f30d2c1b686c4855717dc23c424984920aaa39bc6890069053e659814f06c248e412482bc882308a4193829104aa408c026802c880b10147e583f91fb9101620884051f751c0680488090f411bae1d083a30f4519ce1dd8557028648c44299145096612c40e280c1073a179630084388bbf155c6be8787024a201487891448b774d4489f45b98a86472c8d845b186de0d2c2a1838d0d961b3c8db93548b5f15e42b185650a222c922d3c6292081167e0288b6689d30e1c81a43fd8b9e183c01a4005800a1f22131c00504c50abe00282ae873b00141fe42cb800a0b2a1c8c0050fa50ace00282b2818f00140634003800a000a1c7c0050ce50ad6002873684fb0014380424b800a17920e4c0050bbd071e00285b8838b00142d840bb800a02ea0e1c0050f6d00d600284e8805b001401640318496077200bc0550569001600280350362005c1c788f8802f00c40e180170b3e16bc0e482bd057e05243464031864a0cb401881c50386005c33485bb038e1944139827c871f00d40e281c3002e19a42d3859f0c0a024418886ea806b21041c74017806a005c0028832806b06cc00b85bb04fa0e7437e40178b76005c1ad8391268a195c01a43918b760e44018485386ba14c492948458422391a407c2051c7112ee25d820504223aca2ddc845038a070c2dd880f0406083c790480f838a070c79781fb1ec11df6101820f1c5909f613e80058506001213ec8db04fa00122ddc5bb000a0a0c13e839d11b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x425c12b48cb8a8a150454448bf8a2a27b245dc04d21a522764e689f3255a25ea42ec74d20121e0442e47978f2e28723d8c0d30f61215e1e18434817f15dc05f81b68f2f262495689da8c5725f44ff92ad139d1156192917e849306344a5414d8f2e060a0a1c971131e4ab44cd40cf913a030c01640bf86c6033c2ba8857095e15640a68455176a050c3c88249033a02fc442910309f20aac1f281830c560c7242bc0cf06c6215c28889f30502271245cc5650ac2266245bc9bd213e27c245ad22d00fd16d636a82290b6922ce72582051ead22c632e8e4c915f159482e48ad8a222e72455c6810cfe2f4a452c63b0c29204e2888a1107be2712177c51113c903561b787cd1b321f52067c0d5019e0bbc409424984922ed2409d2f9019f033c1b188130ab205345da81431b1a17540ce80bf110a22948738671026248a443e48a5829a0d8c2ac8143033a02fc4428d8d0ff218ac344839d07ca04c403f8f790305224e3408028902704fc44088130a2227cc42689d49103144450e4813827e204c1f2862b0a42147c4b087811101204e409869902623cf43154813827e237c4098719110314442d889f28c570d8c0a087f9112511e62909148833327e43968a1c819f0d8c0678077033215640a192d883334be407180d50a86220409f81990c561e543a690090ffa1e04288847913e5220606783e300ee038c06a854306c605043fc887d033a03ec290851f027e18ac5d8879512c21a643a987fb09f620440bb92230c5e220433c8837026d220631982c090e7185401a462b93f2283c50b848925d9033e06a80cf25f20bbe5da814d049347cc6c640cf81c60d8c0678249176a15640a1814d1b1a067487380bf110a13f2124c13f03321a6427e8169110106665d889f9109a276a09fc5111335033e07185770dfa03541b1813f017e033c0cc87f9110a0e7401684fd030601d418b8249176a363400b929f0bd61a72124d3690d32033c1b1818b2676477c17786b90b360a3c1e882c50862092424383670af222943e642ef8b2e17ac1e88434827f32cc0a0819d0a42147c27c84f702d205d40bb91df0cde0b0c1478ff710e504de28889f281ab22ac68780d508aa04fc09b889d05de0f9497c46238c56188c01a42ef88aa4be46d68d0f02de13f4455817b01aa04fc09b889d00fe17e445686ad05dd227644e802c85df03541b1818b00fe0bac17788a91b524aec01a48ad9b5a1154440c511110122ae0d080fa81371ad4356809a91532d9c453d181086922968048809034e1b8c4d048a380ee13f2450c001222d16b68c0918f09a1101620285ac913f0f143ad489d8a5a3fea44dd061233640d233bc4b50ced22668d88bf6912f05a41d542a3868a0a8a44ac7d50e324dea442c1671109224e0ce887d817e21f2448c4450b52168435c488f8452094a445c51115fd222618591d8910f01c427e4857845215d41c3864303e61aa43578856910b058c016487390e61ae2441c5b91375220650e89d50b722792422c8451e4121fe1be92ce90a707240f582748f4307a4405435d9abe0d74429935d0f4121f6067802c90f3145458648738bd610d2438c15f10d743d4007485fa4d21d7a42ec34b23ea2312253c4a70cc1216e1a7819690b31fb4866485784964a5a419c6f924651c2e2b288328b2b1c2c2ca484f8a8615e4822909c90871d04802483da03a1d2c84f48338ac22c6a24ac4951a2920be36b90828e0f2aac7018a9c8017002c383440980161022387c00b0e1d003e005800e8b2b002c2ca47d980161f62385c00b0e151c160058704905310bc2fb8cd0904318a46af431590ba1b6a180c3150601207e2b68c568d8340ac360459390123892208c24b082114762b18489090b10ec84f80ed0c6e1212052c0a51339119e08082be8747150c28e41af891218dc9a640a58b26029450f81af046e271c0da828113e902961d18467138e08a405281af0df227d4213836d0696038c68886ea88cf207c05286f9035d02961d181af0daa02940c583631042271c1c38229068608a41c3864308ce40d491286750bf2092c8114821814a06ac40fc9f514260d2c1bb87b3a13e1de680486ea814b1de44e381af074615dc0db86430a5e0e1c81a920708ce1b541ad80a51bc91de62bb83a3035e06dc12f835b07020e6450980fb063203b44f390a510511bae3c087fb071a1b3c41b43a393660e8c410451da13a411428743a3835626cc41089b30b2606bc50986f90746275c4c2810f1416153c1a986c92012427c4e382370c86119c50f851d06e6279c35886ab038a40743318779100914765099009213e271c0c481a701c6109c11183290336419c143831913cd0e8e26281af944206bc4e383df14250b4e1bd818920122024169819a86030d6414588c90a3906be51081af060226ca0ecc1d92356207a180c3a3035620820d7ca210f66275c1a883a306c608a42b781a11416152c0d789f50dd6279c6ce83010d0e1b749268a190c2e18bc0a6825516ce06b437e865e8dd708a41bd838325661e0495141af8dd606ba3d9c3a306c6062c2b7804b13ea1d1c39d89e68e8f0d2c8d9874727151cee11483832026414c672858903d6092a1d1c985074627d41a4856f06f620bc4d982290f66275c95586e50c5e20cc81791f5064a1cec959878090670dec3a687830f2a0e34071830104ee) (ReplayFast.packedGroup 6 0x15c18c80cf04d243348c38e4c819f08a40b940578b4e08a41bf92250caa034c061888506b618a412a85890096015c84281df2302166c4a5895480af194432a86410b4e034c061888506b608a431482550b120684025837f04d241dc0ef918100ae136c2cd894b068610cc86c9103039618aa023c0bf008a012c37c837f04520d6c02380cf063205a40d5882f11ca092c820858911760954055834304d24b5c1759181028612bc8c541438f2e050c959873f0e561c9a067c0bf008a011c025837f04520d6c067908525aa16741a182950b36168c11489411a11033e05f8045008e012c1bf822906b6437c3268709208209540268056811312244bf4057a5a647ea023c05b0822492a022c0bf06b6011c0d580fb1172022418d814920ce011443f839909420cbc48f8fdf12ce05d402b88fd019e20e416b88c9101a488c46f839512c5033e2a18579124a1f3c421897480af0b44988907100ad011605f804706b6022418d9067029222e40d580cf008a23f40ea883911e6229c16b8843101a1d3491188df034e1a8423e89e285af25d41ef898083ab02fc02380890292033c0228fdf06b60c6c83388b90a8612bc2bc88b30f9a40240ea88a70f861a640ba847909fa107c26940cf86360df40b480fd0516204c0c14045817e0d6c044831b20ce23ec02288e311ae0f7c9714045817e02247ef854306b60c6c83388fb114e22cc3e1804502ea024c34c8886811302fc1ad808910fe03ec02381ab0a860bdc31b896b12d2121c16b8629241e0eec3d8894b019e463c8b64637817e0d6c43f80fb008e12bc2ba83811056419c38f87c5129205f40bb807f0c4e180c1e0891909ae49cc34e42f7811202fc02381ab0a8612bc1ad86370aea20ac833863f129205dc31390db20da0bdc243866712a217242e5875b0fd90bde45c85430af21f343e790090ffa256c4ae909f11ad022605f88b9008e06ac2a1835b0df218dc4b5888306fa0c640b489010af2121c044862924aa483c1dd817b24ee48ec21c860305ed022605f88b90356150c37c896b120215e44418169063218dc1ad883912da208c38e84fd0d5a1ad48b4824b0022022445490d690470dec411928092031f343e790090ffa24044ad901d12d9220e05f804703561be44b585430c6e25a424382d70c52483c1dd8d630f62252c91d8441110a4a7c88142d7917220e44b6888307be0b5c4f1496d93720f7c4e9496b93b60754945898892d322e42bc87cd0f9e40243fe81d512b6257445387c307be1a844f1463791f6235c971863707be0de447187df134222bc4e589a101da285a4b1c6a11375210e3fe884292bb48ac4dc495ba456263a459c8b11165247e4c48d6f03a9229e1ba895a902701bc0f841d592ba272a023c1d510250116023804501e243220eac0bf0df20d6c8338963070203ec0bb817d063606ac38f85751056252437886d50c4e02fc1ad857725f2180c03f86670d3a229c24b81d509d6247c48c4967923a3d841028e50923b086c48e49658ff20e724b1c57521421832171c71d211e0b8c27e495f9ed20572453c8a70d39257650b909f1341210e8f0884292b70de44dd4931a0e224c412a4957843e08147bb4759843e08447a547338e6601dc96a907f12591cce3ac817706b621fc025837f045213f414f908512ad188e3ac837f04520d6c86f82690bea1ccc311804b10fe47ec26d84fd003a255e966914d0685216696a8859009624b24a4c63b04c5118e31d803485a31c7c314835b10fe0b440ba86670cc645dc231471f86b6060483345f18aae0f1426944638be213f2168c6290e3e0d6c43f818102ea05ec1cc906722da13f419783310be2096432f846305a2015c337493d927a13f2020c4530081246648c825703aa2522131c38104c517c681685f1220d255611490d9052a13ec29a834282e707a40b9805d068525060ef864d04a923960f58940917708a41ad88ba8e130dfc114835b068619342c444118c2e23920b9c29303d61042067c4af24aa051c09d81730e12033a3e4c1690f91254e1b988ae92a3171c948494d87c617ac27e494b8a3e44224a4c337024614b24a3c5751c4d251625a82dc9287166c819471f8e3e4c4412b49418d6a0be249ec4b50d710bde19b822d05ee24ee3568034837312d40dc41f983f213e203fc3e500fd24e63ee84fc926f41848d682f89033148428f8479235a13e20b5c16b103106e635681b8926b045c26a491f8aba03648688ed48f8b15d43e29051243d22ee82088bb04a922ce459821b123d188e36b86230b1124ce024936a925f3d3c27b492d84520d6c8f2904092574e443a6492586f22492493c66509261922492c3950fbd248e70f82071c31247e1018e3e923b080c723491984b2174c12949179ede081473449118832103472a490786ae241a487c0ed115d242e32d923b049524262888c32920f4e4440649058aea48ca481c52118d124064c08975213e25c247ec14924a923ee28a8a04902704fc409888091f3271484f8a1091eb08b470648f3941e122450b48f18bee17ac21b489f8d16227a477c4af09ee01ec88148eb86de0da457b48e78a222a6a3f1c5150a222a32393c5111305187639387e30c390406907810124a9238e4ca848b1331236e28a899491af14544fe48d38a2a25f243dc57510f5233e28a8b088a7f151429f8a80919b)) (q (ReplayFast.packedGroup 6 0x47e08f81b113ca047c4d18a0b05c6043c2858515014a270447e89be85c706ac4ba4017895e1fe40a4835f093a419406486290aae415c798822b03a2258c00b888508cd047e45485650a8622b41b685b106961bac28890091ffe069c0aa80e30a16145448088e90292421c52a811f05c61edc048807f05fe1fd453042e38a2a0d2c2a1933d11ba2e24412813da0324e2a03fc13d02921edc04884a305c601fa52ac149062e1edc5d585df1759047e2a185b10aca0d2c288836d0dd640247ff81a711d2047c52a810f165e2cac04883090fe9295652a8a3d06124b82474c34b14be2efc4748bbb104a177c3a081db171d240628581a906fa4b7a456c8a90aca142c28a88ad17222e5c0a487f911fa2e645cf8a57021e0a84596900906fa128c0488901062e05a43db4901970e3f7c1b981a5034e0554071807f80fe2402454c543159216c41a58ad711522e2c513850b0a2a2b4c56585df02022b1c566938b0f0a1ea42508ace9717150c2d88ad702821564659850b15a62386257841101b63352454c51115a1209602f88a90329047e412811f14c2287c5d5482580be0d2c52d8b8b11c24e2c0ab87830e82102208fc4af029223f47988b890cf2047a06dc5750daa12bc47e87f9031606a42ac8cb32462011406d853b07862092005c565201220244468fff034e488c8c883b302ae11f40054ba78e7e1b2c8eb4b9f835226f25cac05700692e462858b9e971b0c5c0b486b505f217ec27e400b8072002a5b5c3bb1abe4abc8974b658b464a0a5abc511150105460a8916a968f142c9944b3594fe122c53d4b1b862a2a02119c23317e929de8d98a76954702346204a9b892e0232546c0cd0c524d040644a8b84fe292252ec50b0a222a8a510c667045a17a43244a1f8932023250cc48d1515285e1158ffa94270d7c1c585770c521274832822d142619242f486fd0ccd284e37e9392941714444e24a0184fe2cfa4fac5150a22312a4f3c50b01492796285837c92471ff418a479b893a0334314879b0191086635886ab038a0862437c55710dd087e4918205043e3a3a123c61b016a091c84e4697893a1a5a488c161254d088630b8d88843311c484083c510c507fe0ff8e371e92083478f4015802a00440b641ff83fe080410c8e4483ff3dd40ff8e6e842b08844888215042e39aa488ce4f04323e7a110cf291e8e088471a48e393ca244447149e5880e104c20a8e5693af398c2008e5c93a7014c1e649c78a96108245cc013117126ce0be92bf0d6d26769648fb0930b031466542f383e20bca4b5c96b186d25be9b6896e8be717cc836496f81be071c6ff496d81e6490219cc32706712226148813b23d51dce3b58773111112162b7848492c7031c4b1496b87be30aa4b4c499077648f24b1c47108e60f1c220802c903f15a440f45938506293a09ac59302691bd6042802c8b4f0e1483e8e050b4e1bd209cc139028a00b24aec1552201256e18792ea88cf02140c141d383a6119c8ee495596aa02d454244e589ca1b4a4a5c1bf0382066a387c68106a220c22edc5db23cd08261b7820923cd12b638784ac8fff15bc0c487ff12c125262a884d492834adc996473b86be1cea3d7c3570f5d2466380873e9187447448c4769856a230a1f3c76907cd24b698b90890ccd249618992f0891f123c4ac491f856a1bd248cd2650f2a237c08c80e90d4221c2487c5831f2d217e350885e920302ec08a48eba2ce49da471cfbd081e398a3b4c7690be5205e0ad88168be717cc45dd06104e922e600880fe91673e3474f844f1f3922a608c8408914f0bfc99645b58d020c3c303459583160d8c2da43d982aa21d21ebc3d707b21652450ca5b04fe291a443c22f00590a5614a8a7e9107158484d839690b3147c0f9478f8daa0e1c6c0822906be109c8f780f3000a02ec3e3878e839712240e54839845e1ec241ac33706520b02419c9a912b225ea415c48914b91c1e88e870684771b241a58d9d05a608ec3e845b186960dbc2d886eb0f0620243fe883526a9208e1b7836d163104ae80e87fb201204aa3f7c7ef0f9d204e524875f168d1ffe25487b48f8b1f3c250413590124024932882702aa04d23d8c3832181034e06989808edb03cc07a802c819f000406747339466043c55d426984d22a1a150c3570a820a8238fc57510651c46959928088b31a0422c470991e24a7a362c3df140d193637c90a08c6f15843d583968c5715842b18b1e8c47418499f45f58c4e33622d3c5f51ad5075e345815103ad07e60fc84f68b3b2a8484f8a3a801f1db40074589930225644d7450f931202d44db44a18ac20e5a0d7c541035d105e1b986c488231b543ff40318ba600c21cbc5410a1d08761cb821c85c70b8c7ef43998df2252215cc2b91141053e19b814e872b0db4475437d808a0292039c07320fd0d0e1b684168577158c15d42f78b1232ea159c35f05650bae1b5836f06da2b5a168c2d1183a122c60842d1891a1224609429592b22d3a134c95916ad08ce84e8b4483ab15842b28afc83970ddc48741738f0e02cc08e81330cf6050e38884ac81a7043c4d740bf93de12244f84057888608ca025c35121dd011e1ab8196808b02fc1ad8045008e012c0d5887f00ae1ccc311405786fe08a442c91fb00221fb44964047817e01141bf822906b6011c2d386290186162412a92250ca2) (ReplayFast.packedGroup 6 0x15dc0db81410306052c03c8cb32472053c039832f241501e60a585090aee1bf40db8141030601e40b3885912ce24ac197815b92561afc19b864107b901e62bb81b70282060c0a58859002b00543b1832f051a01e20a5c14b0aee216493c8199029205bc0b683ab06820cfc0ad87dd226d0666145816507061f848b5818323ba1d8c599805d02d24b5488881990d12214c0eb4199814a4bdc82a8199086a140a0ccc65d086218120a5c28b070615dc42c85090b1606dc0a08baf06e248e48ee87630d2a1a340ce866f02961ec495a8c9104da14f42bb86fd0cc6121c2d787cd0f9e04fc3fe8df1033105b61458165107204e203cc01502da1d8c97a807921fd14262bb8859218a15dc0db81410a1124ae3b1892b0581253e2b2862a927b4ccc3024839831e20e2495d2f700221afa1eecd0904ee165c97b92d507b921661b0907284670dcc11945098c860e1c1b0850912560dc48ee9239033a412c42c492b866e18cc9128cb325ed142632183870fc20b0c41a84271a124b548c444a78c5a129a281c5090a0627fa480c51f09a923ee0688283026d23a6047818284d309a461248dd85060342419c83313dd205e2888b508e170d5c350916321e62ec439f88248c8b190c2ab857521161aa435781c50c8a0e4434583c5209d157e2b0855f10f62bba0f6c1c903d902f611780f3088202f4054455f8abe1c2a3b7c4db20ee1ba62fc84fc8b6f0e1c37486a911b90afe3b785b683db46d413a81ed054d056e14587b100020afa070c5570eb64e0c23684b1038901b640b815b01c201b23bfc5210efd23761538d088eb31d648ab48d792ae451a468c3370652231e99988d0910f221c8fd48a986b219448da8275066e08c42f7933300691cde1a985450329075e93381d70e6d208649e84f882af150c0ab8a828f8f08a41af87c68f6f12bc93046c5a3462092069c0cd1041005e022801703620292022c0170d8a06c408f87b7035601142a081cb01a51ede0d88045035625c4087898a8d8b005c0d8811f0f6e005c26288a90d8a283a454c8a911fa23ec1ef88d69153144444083df1421227e2888a94908714545ae47cb904a06923dbc7b7002d1bd604586f48f6f06c44cb85150a22266c1bec8fd1329005e08f828100fe047c00b8b010a82072c614401780fe005c08f8281184107e61a4817381220c4c3fa40cb8a222db203fc0cb00fd04c682881f881970a0408f407f802e04c42a180cb023e05cc1be811f0f6e072c2ad83770aca29fc15085152012304c0d381a501c6055403f47b783961c023d9c51514f51c0653f810f169d156e022897b021e26a21bec7f914fa27bc28a8c110122128c60e83df213e30943a690090aea1d043fe872b0fa21b240558617169a0d7c4218259022a26140bb852d045b01dc86d4173829212bc0d4855902e632cc66a80db13de4d844fc87010ff504c600b811f019604c42b2822d0a222a041509009213e309a116c511183d05ce0d4837c826306a409b40cb823e0a04065410184fe2ae2065c01715f6264c44584b9035228b41ab81870a822bf40ea843b09420a843da87cf0e821ff40cb8173032903061ab892a802f030400b811f01960294098810082af16c45554131835212741bb834b0ef2427c54e8515154504061bb834b0f66055a065c0c1002e047c052849d01962a0c2a283570a2230bc614909f0e9a248c5a340cb814a032c98340e984fe26ba072c3df182503063db8017023e15dc06086fd020204c42ad82c902d20c5c07284af029223f444f8183171a06dc0898605124d03961a583770aca150c46e822d11ce22a40d38fff123203940748195032e09fc08c91270072231c4354131835204c447e8d8d0cf2150c3e588d68263237445485430b6104061af837d093a18a48328a212725030608f80170f6e15d43fc85df0182156c1af837d0c52419406688f5130a17d4296849d0722059c09891030201156e2a1855b095e155c0a488fd09aa19e43e5881384fe14545ad47cba13e1d343fe8e768ab7150c1a583770aca08b40d3909f1ffe239c40987830a221d044a78824845b0d2c1bb877881a314444d840c18bbe1fe41b0855b02961f2c0d4814101f6067406080d1110a4be43fc822c902709fc40948dd87be09fc46ac51116e922a62888c548f6f005c08f87b711aa12bc2ab88fd117e032c2a188a891ab144461383df18651ede00b811f0f6e1f2c2a18557095e23f4454c8a9116b145460948a986ee03b484f88af0e9a1ebc59a47cb882232ca3dbc7b706be0df43149065019a23d44c2849d0bea04041c887f9026214b23dbc467213e1d3480487410ffa04dc0d48b5706ae1e1c3e586c916a1119e2888c26845b0e741f288b50261005e00b811e82032a341be4017802e0a045804017845a040447e8467002e0df2233c27f0a2a2ada116c7f90202119c24e87b706be18a483280c9019a17d45468ff5045608b483d81310722284a324c511157917a632485e90ccd04064548a2d11160404456c51515f122a60d489928f6f144413f8abc88cf0114977440994fe0f7c54342e38ff620148048717034a25748ac41578a22314208fc2e30362047c562856516fa0db42a1834b0dd616c42889009170a3ffc0d381570a162e020abc05f16fe0d2c46a879116f64e2c18481570f06007c3a086790812363452942e39372))) (q (q (ReplayFast.packedGroup 6 0x1166288828315790f7604885a526e10f4e2888ae2825f256439b8c1f025e2f3a1d5d1b114e90dfe2d2934686fb0a5460e43719bda415a177c5570a7611044374239869a0dbc11c83d2846710ec22c41c19056296a083d19d05850346153861481531f3c3a0827f264d005614b80150a16005a044c0ed13c5005606880890292041c00a81a9015228942a185b1147628cc2b083a3146219142858a36815302a4141810682db05b42858af282db0d242a283690ebe0c2449f878323221ff4055850b162a12745b588788153041c044801501a2052455d801f015204fa00fc561069215149748ab3027e4a1400f84af0f0a19e479887a9072e2ae209fc50b157d041e0688089002a06c40d48ab5145a043c57d81070292495445641078a162c02068c13f0506041c09f836d002a02240d4856502920d2c2a186eb0b62402452881a7070e190c071827504ee0cdc194823101a2290418b81eb03ae1d8a068c089002a06a4083813f0a8616c45288a49069615941b686eb20123ffc0a4938b02b21e1452687a90c8a0342083c297011204fc1a4854506da12e40b68fff020e0aea0b6c3490ef104fe0448015035206c409f80a9021a022400a81b1027e150c05485650466043c0e0816c8467022409f8015036202a406a413f802a02240d481b10aca052409f8a43021a08cc3d9925514fe0e5c53e42338f9a1f3c09a87fd150e42743228a7c827f00540d885650112151409f80d5021e05b406a81c186a615140e0413f8a8a005414b81b10aca02240a484b9095e0d5c1b8810f05de08cc2bc848705721b6c36e86790c2e1354798851f122a0b443618199184a07cc357813e85731fec40290090e2e0ae2119c357097208cc3e6437186ae12bc2a2856509722d141b98515169649545a68b4f05420e5c119c7cf04660c6e3a0828c82db15e4243816d168d0bbe1bd837317fe19145fa42d3a0121b22119c7cd0f9e40243fe87af034a155c11942bb86da159414686ea82db02342858c20821b142c541410782921d043a48783100e4cb441b82ff02d902a63fc814905160c5c1c1816502d2225c4728d5b03061ab4345810d0116041c1538035005a09dc30980a885730694146d0090312069c4a58824811302240d48014837f283c479884e8297226461640d58a162d4a065c36d12b22e9c49f400b8aca151406a857906da002c0df82d28113052c324814b0a860224065897314a206c42d88a4281a30e5c52340cb8112052c2a180d1019616c45ba40cb8a86052c04480d106da159448380c103da069c3e7857911aa488c23e80ca81a303440d888168113052c2a1808901a204dc40b836d06ae159414680910fea0bfc171821d8d9e1b6a0f6c3570e821ff4826819483831f3c3a087fd0b1e1b720a5c14b146a052c2a1810f0a22266c58981b115fe07040eec5b11649070624e917b0a2a2c2c04881c0829707740a585430e4e06c45ab85110b622a9a0eec14b0aca1f8c393809111ce29741d1889f094607062ef857503e61aa447881c5027f15d40f989050c8604fa0cdd061057506668798bb10d8a237a0a7c8df24ca209c34c86228297053c1a98543021e14440cc90870296066c2d889f483370db40b9414b852e242460f92e7260e02443fc846702961d343a987fd102221043c3414ba5ce126449092650f2a2094071873f022a202406391bb104e07a40a54199836200520a7c5430a22043c14b83530aca06240a7836d0d9240240d281a701c6109c111819b038220943a087490f06201c1c686cf0f0d053e09b8643183e27cc9739307093a177c2ba890503e61aa435781c5027f198430185b6826f0d6418d90c481b7209493240898a22292a00ac015029e02240a081dd026e06ac45f81810a16356c052867901b6087209bc089029e06ac09b4089802a04fc0a4814f0a1602941b8831b1ab61a24345867903320ae417785650a864dcc3fd880510121ea42bc8515029207b44be898124aa02220f6c487021e0df404687b7012636440f6437d93c246c438f88f286e322fc2ad925513dd0bbe4b8810f0a2a0df44cb42b9827e05242a1814f135225cc1ab831b0a1614546ad80a5135619e447e86db135a26bc40287a9094104fe2a1814f052e04fc09b81990e4e279c177837f0a22211c38f870b11010a36288884283330c6c1ac8199002909b62b2899283bb05041b0828b062e497a0ccc28b24c5053e00a819911ba32cc0c08371029e0a2c197908d230e41fa0ccc38b210d05b633c8d5a82b714445784015802a0c6c2bb81b702ee0c5c0b686fd02b632cc28580a5176a363459981990a2a077210ec9dd13f226a436091b083bb1d647f9878d09fa1c244f64199862e066428580a5072a4d4c09a819d86961baa0ccc31b263d05b600a831b0aee06dc0be89e702b632cc2ac88e082b7005418d88fa829714445fc40f982b20d0a039c4db0d7e17bc21b401580e60dfc0a5857710b2142493c8015029205bc4f381991c9a22c4328816d04ea477c451837f027240f411782b9043a194485e401590b249e41bf8183002a059c3fc815b1ab61a2c34481c901f2482c4438275115208c43db84db10ae129a07cc37f25aa03e43b181dd045e18cc85c821c82b7056c726865107ba491c13a419989b613f48ef91c50b3634c20b6c273066e23448ed866080f3136c37486be80e7) (ReplayFast.packedGroup 6 0x2f40059237001a12e400a826906f602c400788bd169a2ce4250848908760d3c28587cd0f9e22bc3e187b520121d0407580e70d3649940ca8121095902c6070800b017a09a40868545246e003460e82950e7e1d0428588090f9e30a4911814b0af212bc4b0862f0706121c16892410122045428f896e801f0d4c1bd854503120f742bc88af0f861f7c3e687cf01d6039c23f900912961d04922926526e219b427381210162003a204c70118390f762a2848708ce0b4439f83dc84d309a461286371859043607080bd001648dc0068a7d150e29fc1bd8541031212e4250848908761f3445787c30f6a402440480eb0cda499427381210ef61ce48d8815e81c302f40058a2d01ab2ad457d89590e821f3c2508afc817b002c00680bd01aa038424e808d0a8a043428a80e581ca2e5a1bfcb2d07be2d3a086cba31836163c61640e1801a002c05e80d50812295a06ac557145a2c1456485450a162c042578afd1c061ebc40640bd8016003405e80e1021a0dfc06a85b70a2a2d2a1bfc49d246e00541bf817f011a0704281891b0a16157e2dc812a8a07119c3fd922a88cf4024404887686ff02f42858bd50b6e0aee28a8bcc8383306c2458c2c82ff151400a85790f9e1d049b880ab047e162a086c00d017a002c3d985b702190386006849d001628b404688ac8017038400582bb03820dfc426817e86ff1b142a2846716c6163c84f8b590e9a0244251837e88cf09fc36241c18576002c07088a10a8215940e081cb151507060e0884f14790aee00580e10576119c00a848d06d609fc5588abb112a1282246caaf0c822b3a233c0e10016040215dca251462289c054846682ff151400a811f03962802080c1011599048e5d28c3d07be30e206fc11f07be29b2065c5410395002e070800d002a002c025864304ea0e1c92080cb0122128c08a936d01be013c91e879100e5032e25c854302fe032c15d836d0aca190c1c392410a0615e424381230e821e0c9bd42bb8aca005429f82bb0af212842468bdc85771f343e790090e820aec7ff453f8a2a2f6a065c543002a032c29f8733094247243e7453f8a2a2c1a0bfc01502e61594426855e801705fc2518091022a02ac1f880e1002a012c284800b06da18cc2a185030a7e12842d88aa08a7f150c2d88a988933289451883a31465032e24c8a2880170054284856504be14fc2a293470e7e1d043e785790016128459f80cb17d5002e5f3850b001514fe00a8283147d142629f819f268e1d043c187cf094e142425092b1163d1426411937a894f2b7c2508ae0833f28a45188a3b094e28ca0bfc0e1033e14242d7817f0a2a2d645b08b5b094f220c958417f86920db428a84a7187a142c18792b102fe30ea2d7c0150b5e145459d45af8a2a2f8c0658bda8a130384284819e8abf005451f8a6b074629b2284c8cb0a12159454485030af2128450c4509802a16ba0cfc53f033e192224ccab1021e2b7a0cfc62b002a067c2bc88cf0912122c583419f8f9e1f543a0871902ae067c11cd2b11585067e3a093472002061c4ac82391631055e558895915bd03860068015093a055c24c8091077610e42f280e10c0619e434784b124a6049450f8509061e067a284c0150a1228fa24cd2e50932213400a811f0a2a09fc31144998a2a1b020abc015001a12740ab804b017a190c13a855f03ee1a542a281230e821d243c188070fa507de04883bb093207dc2184695802a21342d7c51514d1157e24e80bd0a8605cc09187410e921e0c3e788070abe15e450f88cf091640e456e455f8ac2157c1518ae082e7150c51486810a1600a42d7415782ae1a5435f82eb03f205ca374c313105905ce0b986e907be204a374c5150dd105ce2a28565088e047c375850b0a2a05cc95846eb8a2a2eb2374c27f16c11afe34a81570d7e1b16426811e8d7f1afc528827f14c91b06522827f14b11afe1ef8a8a8d2b055c972432f802a1424558419b84fe289a0abc00d065e055c50f85450aca127405e81230e821f3c2bc83490f06231439f825f088e00542858515001640820abc00d017a066c2db850b02ad066e0068015065e142c28a8a45152629a4547834725620c3c0bfc781033605fa197c0bd093a0054315812f0a8a0d2409187410e921e0c3e788070af20c54467848b16224ac456e41238a8a40049a3812501560454042808b02ea00b444484b302460cbc19b91fa825f28ec00a8a29017a19242db812e8c93145451746458a2a2e5a320c63712b112660488499077610c436a84af0aea49542db83e502760bbe0c782ee8c670c3c3fa4623943e2cea309c515152516de04883bb0932495421883e5038d16be51b879114550dfe3a0837e8b1705748bc81148a7f15142a08a30825f0f6c51b400d802a003429f851115022d442c58c1f025e1d043e784a1184d162e00a858a8b1f0ddc076848b115d162e24e8bd30b16305404881150156216c3a488072455162e1f892e68ab7427c2508b9888b32f3c2508bd0801b003422c453d90ba427a248c51116810036426800c82e71e043c2800b25f5003624880150a220d241b6851502e62f7a005c34906da159480488090016069c372847d0019142613f811e89232134248400d86da15947ff800d034d140e1b68894892300542888a6e801b017c24887ad0e5244ac00644a7861e24fa233c4a11465)) (q (ReplayFast.packedGroup 6 0x4c61dd937710b6049405581c1197e173c1b840c18a2a007c07080c100ea2a6c4d5412ba4fe04aa070c075001606ac0d8897280eb002c0608075027e007c0e580e1002a142c05284af037e0e0437c871f0c9a15d496881310732180c0ec82be837f15940df810f13a220ec2af41cb827e030454d80e0838332fc92984b10d1d04fe03a800b003e04fc0d5856512fe0e8c4c0413f803e0304070800b03560d74312861f03821be409f41c18182038424b83550a860c5440287a90ff6007c00581ab06ba189403a8565002a15e428580a5241e19c440485651312119c46f8a7702d21a6418c8776827f098c4f340e180ea03040058015003e038428a85450aca273c087901d0d02142c4fd87fb100a35f405287a9024a12bc2bc8f310be227f434784670b52281437c826281c3007c00581ab11a50356752815c80eb007c03a81cd001603040d5801f01aa038400a81d912e21be454d80dd261a3a2a070c01f01aa01d41a680c10a86038434090390ff62004404877113420c440e682a9054a0494190831f048e479c4cb92550149038600f800b035625c206ac01f11b5030600581ab002a002c00f8511133627542a190390a161fec052900901821e5c38f88f8818315943fd8805201220243d48795244615e423e8a1080eb00544c74047839a0c44797401f8362002a007c07500e5002e00f800b001e26a2005c00b003e003c023800b003e003c4f740bf8b9e1a3a023c0bf04da213a005c01f001e011c00540b18c1618e421e87ea808f14444f98673117d007e141800f002a262c42689a4801f06a4005c047003e0754058800b01c6005406a800f081209743a687cf0ab602f63a687cf034e12841b98bf50a1621ec610400f803e02c402380d50016038c00a82690f2a1d3480487410f9a0df4250800f1699011e2bb81b7027e007c058849d0182038402380150016007c06080f301ea071c05e8b470aea12bc0f9804b8be243ac7984047802a002c00f80b103aa04fc060804b0a8a038c0e08101034e1d343a08047032a02ac09285151036304c072810d17c5070600a800b003e02c40ea813f0182012c2ab849d0a8a038c07980f5038e07043ca874d0e82011c055914b078e00b425987ae8383155c2a2808d0382072c2bc81610f9e376c4b141cb8382254c5ff40c1827e007c0ea80b1030e002c07180150096072c06092ad16a2309c5ce8377213e0894804875305360c8a0e5c015003e02c400580e30096072c0cd85451156078495686db0ff6142c8048c2f034e21ec1b98bf883c3007c00a816c839715140c3801506f61e543a690090e821ff402381cb250e2d4414d823d0db9072e0f68bd2833730cc9568bd882db14445e9413f803e07540588545002a2b6c55a899315fa222c1a7849d011a2be424585790f9e1d043fe93710dba1bfc055861703c103062b28bd3023e03046c2412f95b64ab457f410186f60ddc5d140b1a10e007c5168565148602c453e83a3081102c600f80150a8628b42b28a670162007c53f80150016290c2a1849d14ce0d34516812f14ae427c3a687fd020104be07980f516ae071c05ed255017904063438b1a803f15dc0db812f0016007c080856501c60db40d390090f021514976801505064dec59e8489167d04062b280e306da069c3a68741200204942a290090f024d1c05592ed05064dec00a8b3f09162cec40d8490803f04bc00f813f065e0404557815786d616d2080c12f003e04fc080827f091904fe0ab828315722aec25087d50e320a8c0e58ab310f604fa0abc01502ae1eac253401fa5ca04bc2a2800b002a03cc07a81f702da2ac455d851108c2142c55e8125157e21ec00f416d893a151411c816d23921e0a0b6c49d04720a8c14a81c7033605b428a925515d90a56151917b10f64ab45784239802a1444571808d0a2a2b720fbc545002a18ac1418ab11576072c3c187850e821ea48009347250e15e409280ab157a122c40d8ab68397005411c8ab0833705841d0802c82c30584444412f825e002c0cd856501c60db40d390090f9a1e0400a81cb09424dec53641cb802a4dec535419b825e28cc2b08498825f421c005812f0aca038c1b681a720121e0400a828326f628fa097c12f002a05ce0b98a34825f28940cd812f146902f60488968801715dc00581b6815302d44d3400d979e072c08f400b801a02f405485650016005402581f70f9e09763fe800f24562ce20fbc54508b215e424382d1012248ac08a880501562122007c7410ffa25649158bce801b02f4054800b001a127400780e181c2023445a40e1811a0384086c10d172e427c3a5922a821b15142c78644801f0034007849d0c8609d40fb9061017a002c00a810d0a2a05fe2ab850b0d02305c6be84af0aea049412e81171e610436005849d001a003c321827503ee038600a82ba817b02a42b2800f0016003400a8a67148629fc1a680bd074629f205eca7f0aca12742a180bd14ae163c84f8a7b12461d3205ec49d0a86190c13a81f701632cd43f785788153002c5168ab5001e00340ea8afd017a02a424e808d016102f657e81d5156a190c13a810f15f612740fb80b182fe122c57c400f801602f4007826901520dfc05880e11736307448c829481c30f7c3208b988163295c53e851d14fd02a655a8ac915f62bf405484a0801f04342a280e10312) (q (ReplayFast.packedGroup 6 0x285207ac00b18e103ce00589f681cb002c62c40df8e760d040f640d38316050418b916b00021ec2067c229070620bc81a81eb019e092c12a40cba5fe264a062c36310fa408a05dc229070e190c912400d81c615ea005c00d13ca002a03fc35b10fd0116193936e801f36ec3a6400d8362003c065804500160034069807f094621ec05d9306801f01fc048800b001a011432184a3001e13a2022c0df008a0314005800d0452032c072835f20ca03bc0a580f302023092079c50b236215945fa8bfb026a0a82072c0df019601fc25180c5008a02442a280e511ee2f145ec86a10a220662072c5650a8a03941bd810c81cb2ffc80e837301c9032e02280c500fe024406540df808a0314005800d045201fc048838301a6032c06f84a30175037e0cd816d0a8a1c4205dc383045202440b080170175032e1b686e8818b06c4005800d018a032c56d878f0016003406580c515b60d7c03f8091008a2c1406f8aeb236203be817880c81bf0c5c0bc82b281970314005800d008a032c1e9835f01a6056c95b875e81a70d7c1148317056600041c9850081970314005800d00fe011406980cb0f1e2b6450f875f2136129a065c0d300161e44065850b15c9034e022800b0a8a03bc1af80cb256e1d7c2d88af6819703040b083170eda140415940c5808a0a5c062812f018a2bf4022901d100a1ea403f8a1f09422bea062c00d001603142888297045201fc04886430946109c27480cb001f08a400784268197128c43d80170a162c82062c0450a220a5c2a281dd018a02f205dc11504e207a405d40c5808a002c006807f01220644251879b0a12005c2d240bd872a16d200bc0f501e602440e381610eda0f0c91e84d7087205a4921874508f100360d88045017a032c005807f0a8a142c00b80c517a20034069816c818b01fc065811f017a0ddc0fc8044817b06c406580bd00fe031406580df0a16005c1e940df808a0d2400580d30a16005c57284a70f221f544368ad8819701fc06f80450aca02442a281b10946032c1bb810da03a03963fd880520121c5c0d385ab10b5032e02280910016043428880e501a62e6c0658b98821b0db408640e5909a2e7206fc1b10a16002c062807f008a151428880df01ca048c0698aff11262bc2091c15715fa032c57d40e5808a002c56880d301c9037e09181270f22037c57f412781be2c02091cad30f222b42072cacf159a032e09184a0818b06c4072807f0196031402285450016049c2b28045012215141a481731059032e07280c5008a01fc0058091052e04343cd850b02fe2e8c61280cb185905fe0bf83df123604aa0bfc8d90255049e28580170f36049a086c30f105903960d880450a8a039405e81f301df16c457440e580160a5c3cd8045129e03945828ac915f62bf407782a081cb0bac2da40bd83e62b6a03fc515001601fc0728387045201142a281b10f1e109c071889b021a159405e8bcd06920db497581738a220ae410e40bd8aca0d3c28881731826305480e817f0ffa02f20b9c56506da256a086caf915ba05cc2858369161a21ec576407f81ca06c40cf8565008a14542a281af021a047c1bb81e109ba01fc5e38bcd06ae1fcc1a192f1033a07de18d8782821b011428a819f036221340868c12835f06bc0f085df0f2214445ef41e18a16005c5f041af8a22213460a850b0f22305a0cfc1b10a2a067c0f98adc833f145457c80df1595049e0068bd0824740a43e740e583620392080d02f0f89039628a800b01ca01142a2810118362c441a4836d0aca21342888be305720d7c73b86cf1281040609380450a8a0404091819f10be46c43508913120e06661ab8198833f16c45f94123808a15140918100824f01142a2800b0202158c03183831bbe414c07087cd03d607a40918579000a465429f848917b903960d8851501ca306c588884d03e62f8a091c50b0246244c09541238a8a16c2080c5b115f103962bb86fd0a2a011400580e50c52033424e8101033e10fc84040e5a07606bc07281230a16005c093811f0a3a2f72093c85f0a8a142c1a48563030e0c3c958919107660d0c9758781015e02cc093805f224e252c43541af95f22c2456581af160d067e24e86290bd24e4a022c1a90089037e1b58172808b002c0d8804501be28b453f819f0f9a1f3c80487fd213e295c3c7922b14cd05ce9bd87d72455037e022800b01be08a43c7842701c605cc1b68565034e40240ce40df81be002c36281f30f36213453580cb14d9037e1408a26808b06c4005804514fe2a1c51683df14ae037c3e6819f8a2212845408a7d01a61eca06fc8091bbe0eaa022c543033e002c1128045045216c45508a7306be419454c831309421f5438c932c808b0db40cf81f703c2011406f42258b6228ea0cfc297044a002c426819f01a628d2112c5430b62184a0fbc36d0f024dec0f980de83c3402440481e10e0e16720f9c50b002d07b618b82b283c329948f38a6081c318a406480e1019a45f206fca2901be29ca0ecc2ef10dd07562a781ec8397155c4b141c186aa091a0dfc33711d504fe2b6824e8203127454640e18f361a5a062c36d0201030606287c6808b137402240758aca207a00fc11f1705005e14b8016802b030c50b400b802a01d400581ab003e03044c5856501c2269480e88050e2e1ea41cb8588818301d400f80c11359) (ReplayFast.packedGroup 6 0x275c20c84031fa108061c2891e83a33d74100820882f33fdc16285d102f105461af81d102a115ee7c28f99089e3a6a2bbc53f04da0ddc1e14457862e325219ec33d08ad0ba6174922089970c4c22444a98d3e11261b78dfa884f13bc448853a86834c5c466433b868206cc4b942bd8676000415e428989960a22062c0c5036d0ac618980f283cb0e8c1a6810f065d073e2e585d10ccd036e406881117621d043fe87532372036a0d0c25d06f60eac0d0812a82f3014c1e841478616129a063c26d03ca129a05dc54f0e1d02c62bb80b1017606a406391590e82062a09dc08503e9031e6908315018e0a0414d40c786960db40638313118a4bc43c1813b05d61ff418b8149213a33d467b9013068104ee25987830ffa42741a0878f0a4e040e3a38322818f108417740bb835206c41d18d21017612340d881a91bea0cba05dc1b103520cbc6be81b103520cbc1d681cf0562112422981b103520cbc8ac8749100e42741a681cf0c2e19e439f9009031215e415482290ada205405d8681018e0e4c088917c818f3bc473e86fd020615ea05dc4a9101240240d88147027613443b6851f084e097446f92650ffe139c22c40b1875a15dc0d481b1093a02c41978d7d039e19e430b89031bea1d6c24640b1875a10ac05d81a9016102ee215849d22b235f40e787490cf2185c4038903050602ec3ad817881770db4141842b093a073c30b847102064564834937f02aa240c3a087830fe602ec98280c681770bfc14083070a1202ec1b8457984da427c154457783520f748ac8749100e153c0d883c306920eb436d86790d0219fc1e98c67092d10ae0668629093a11c2122c42b00920f3a020c245008115962068789207e13a2005c00b1aa5158e0058d448ac3002c4aa429980160a6204cc00b0131008600580208abf002c964455b80164b6a2a2c00b2595150e00592c28a83002c5e5453f801633f228ec00b1819145e005890c8a2b002c42a4511801627a2285c00b139114260058b368a07002c56a450180162832274c00b0a2d13660058b928967002c53c44b18016301a256c00b1809129e0058bfc8943002c60744998016286a24bc00b164512460058c0a891b002c618448b80162ef2244c00b16ed11f60058c5688c3002c5934459801630d221ec00b18b510260058b0e87bb002c51c43db80162c5a1ecc00b15e90f4e0058ae68787002c58143bb8016267a1d5c00b12510e8e0058c228743002c60c439980162f921cbc00b17d90e4e0058bd686ff002c5f8437d801626d21b8c00b16910d8e0058ac086bb002c5b8435380162da21a6c00b16a90d160058b728683002c527432f80162a12191c00b15590c6e0058a90862b002c54b42ef801629c2175c00b15490b460058986857f002c54f42bb8016314a159c00b18110aa60058c2a8547002c50a42a180162eca14dc00b14c50a560058bc08523002c5dc426d80162e82134c00b1639098e0058be884bb002c61b425580162ca2127c00b189d091e0058a22847b002c5e1423980162de2112c00b188508761bd856f060620343a688df034a1a641ec4213842e082c78f42099eea3d240fe8fa080d701ac67d41f98d2219da0fbc36f09b106163f6818483e71bdc85041e189f244ec27d41dd8d5e191a0e6c6d70db200d20d7c00b002e2a140058ba11606002c615883d17ad06860059293186d02c60058592813b159c0c3854f0d92043c804880924ca1e5446f92230d4a139c3da809d08fe02c20cfc47f0f69005e14180168333002c67e85b482ff002c6a985b4802f066400b800b061e06cc554901d100e1c643f98b26802f06640bf819f0366002c187901d100e1c643f988010a0e1c4c3b88ac116462ca40d085b51aa608a4213810b002e143458741a180161a04187834515ea1a8c90d82130da5067e00581b3149e002c51c84210f3634820ced2f103350666005819903662fba0ccc00b033206cc573800b06da067496480f90c0d06761a4854f06da15a425c82b90f0e1b3c0cdc36d0a9e0d243f9834303ee1e020ccc00b036629c20bfc1b302fe002c1b783db0b6a2aa20bfc00b06de2fbc47f8a710d3e159c8f38209101a20443a0875315ce0d5c2a7836f02fd062e18987830fe505fe3e58bb082f3002c5a1868716e505b62938c9882b7056c0b64173835a03120b6cb5f1f421b2c7f6415b8cf21b0c5af86cf1f45055e830869c8297002c50140c5819e03cc00580c48283002c348899c825f2074937412380162d540e68bd6823f072496f4101858e22ea07cc00b06260c445eb40cf835606b400580cf13b227dc4cf81a1138e2832069c00b174225ac58140cf801627dc4ec830f068a267c4e4800b06d60402014c1ab001600a40d680cf13ee267c07c836d05160c5c91c89251435033e01481ad06c2047c11480d301f102ee1c181e921fe0592014c1ad001627640d580290016048c339812e805303cc05d800b141a27a4340854b005102ee05d80cf01e504be2868a02819f002c08f81a1018902ee00580f306a22834340854b0176031614189b48177002c05d899f1062288a05dc11f0c86062c1b182290b2a033c05d829123de031400991e3111d049e0058bfd05b22c0a08fc1ad0016047c4e441238016141c50d411f83560a0407940f981e6002c1a5899f13d215a418480f8821b002c4ec41018e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2721f9c3fb01390fb61fc809c87ab0fdc04e43bb87ea02721d7c3f301390e8620c809c871f104c04e43418bfe027219fc30924b10cf619f833c864f42441a042fda45e0bf200bc38b002d06fe19381be848b172c12241dd8aea07720b9c1a902e504c614b81308573153c15c438186ae20921bec54f0f5d00660e6801886b707341c743598b96274a1a7c5510ae221d4257900d0bee134c836801100b90c6e203809c85d7151c2a782ea862315e41e1401f81b6007a182c1d509190bee88184af125d076625788ef2206058c0ec42f58a72322216dc3c30e56444c2bc42d985360a0419742d1a43214ea158c1a9054706b4023428d808e276c10e8976817b264c4b880bd131d0a1e3bf8dc308e613ec21f893a84e313b427982dc81ff34f40ad402b895e44f429d40238bf617bc015401d8046007407f426f91c610e404e424788a2375a121c33b06c60db42a7842106264bc4834819a848306a4023423f87aa0272112c6571181088e31281c5039a4b12110c2211d0a09047514221847e090c79c41e9928a07120c9c09d080a41c43ac409b886e026c04e40f3839e0f3a078c57b1d2a113474b402b886600ac04e406d80da027203fc3af0139011e0c980f1008e177c12385af00fe03cc1dd82b106964cb422487810d32402444b82a3213e142a0c9c07f01e614441b4834b0562012c07881e909320e343c187fd1966064c0238d8d082219e4743850083d301fc079851106d20ac4978419380fe091c2d785110e8e03ca023c047029700a4052413f84961152078c1730095033e2ab854f06ae1d043fe87af032e1f442988220813b033c04e81e90741033e0da81b102950276137931b013a088c06781b31409033e11b8222813b09bc06789ab06de02744fe856b0dc620243648286813b1a64067826f06de088c4d589fd132a15ac13f8189137e09c409f854f0d92027411d900910120294078879524ca1b942b880e308fe0554317880b0f6a418495e40cf83260a5c137836f019e08920c9c26f132a0a340c980f0851b09bc4e7838b132a037c98e4287827e09c60d682228327088c42f819284df06cc111c223029508962da813e844710241b6831325e206a4112813f0ada088a11ac2351fde1b1c7fc42358d9a1b0c7f842338ade0dec804880924ca1b8c9be81550d3221d405242238b6a066a0f5c34b06de0e343c0856f06861e0c3a092f10a9e16d414641e9836a06cc4f641d78a423d6a0e1c57105e906ae68492de832706b409fc31b036625f209bd09726e9042621d813e81e312b40d989de810f0f349cb83ca80bb1d742ea81c3098e10fc1e64021836212742438087026e0e0c0c9865512da021c02e81e903d604e4145831702161954084865d09460f9c24e8277065208c4078876303ae41c403680208327021c02e81e9070606ac4b6819302720a2c18b822302130424835925e844706ac0c981a9062e0e0c4b6805d03d204e404381eb09460f9c085828b0706128c24e8277065208c48ee862d0c0a088a0d5c1b109460f9c02e808704de06ac0d483170ca6193c08982238362128c24e811103ca1d647159071062610147c68fa916623a7a0d5c49d090e04da0c9c487093a06c409b8087894606c4031849d035207b400b83c308b20e4c690870f04ba190c3ab405d87060174114903504e219540c9405d810e0e0c02e827104e6064e084817f8ca6235a02ec1b1093a121c02e8317026f06a400b82a907460d341c98561046501761178337036205940c991430dea00b40d4805d01f2005c72681232342170202ec33702ca08c41178329070604e493391dd00ba19bc34481c9026d021e32a8086826f17e42f590350c5a197a086d0e11b35036e28580db04da05fc0d4829a81b706c42854099836201fe0d5804b8a2a0b441dd807f0a22012c14b854f06ae0434123809901b504360db8381036e012c1ac823505f5012e1688235036e011c03f83bb0a2204340258287069e0dcc0c3927f048e0e042ba86f10d321abc354928d0e5602ac1ad871f0496142c12c82230ee5012e1be8511021a1a0c24c84af077649fc12383810aea1bc408686810a9e1a0c24c830523ee043c092804b0a0104ae2f890ea80ff011c26e823507760b4428a90a1048e01fc095810c808f06dc11a83bb05a202940238247026e02ec0864137848e0fb43538510808f02940db83bb008e043403f8511190a1a8c0ac874f0eea0c2c09b407f836e08d41f64047814a06dc11a83bb052e0b642888681063201fc023837c826f0b6c09b850a846b06dc16882350776043428a86f9048e0c0605d812a846b08d428883bb05a21be41808246846b0eec16882c90a2a1be42a78357048e026493e80db81b647f2023c235021a0c443a180468ac315841d141f982d21ab4149910303f10d561a58355069905ce0d581728a3308a408581110a32115413845af8ad60a8a2d5c507014907c60f893248b531c8c102871a8b4b235c8d081fb908a07ec40742bd96ca43e202ec28b07060af48b582c123ba19bc02e86890ec9165684493348b27219c1bcc3a500a640321b5c36b04da0de412e436b86de0dac11e4565897e15922c7c393065e129c341848c82831bf40a0414da55205322c5c0492215162684983cb0092060a17ec7310c19026e2c4841508260fec72f407b80f60bf404d91d08b13) (ReplayFast.packedGroup 6 0x12642838460848f04a40a3824685370a6c04c804b03520a943c78577020604a412382ff0569091e1ab8243048e066215ac0991b761d343c18311028e4cb2152c0170b1d0a6e04c8260852b194c089806c84fb011c130c1a90009091e392817283334bc42454173a5e20aea025c047009606a4081404b84c2091c0c8800502e6012c094c3c30332158c29f860680971fe40c8804b0a9e0d5c094867f23d20aa42b68191000a129c1b98579034e1e3c321838712da038c37a91b903ca201424e87171a9213ca094c191000a137429f867f0e5a21846be87fb0a2e0acc094812d201215b40d381a500be039c438426182e6091c0c8804b000a0a5c24b848d09220c240cd856d0575091e2628172833319fc24c4173813206640b98004833305cc08182470332163a123c54107260e5c29f92f084871234283845883a3074479542418aa63cfa113c48906360fcc7db41a38ace068c1fb8fb683df07bc7e042198ac23f0a100c51307f202747dd40a7a19a029c23a41f183e239541fc8fb283e302741dd8e5c83df027473241d3806e114c3c541cb93a613242cb8161003641b20e0c1c1075e0fd472d41c19cc2100c7dd41b78ae2136c40e80268347159c7e240f18af6091c07841618b320f14222415186920d1c19d4131826215442ac81b68263422408dc11b1f86100472d411b8636027473440cd8a4205a428f84f920c203342a881690afe154c18b8589023609bc5c6828b01fa0c9449e411b819a05a420640cd808e177c0b483170362033414586fd0262418449b80fd064a046c0c18125029202c42ae8e5b093a10047e1413182d2147c29084f88043147c290802082374dd409b855720e103362aa8240816f0fb4728402185ce13da005c005020609a40f580e4800b0084066800b016e0b240818023000a10dc08d810f0a11046e13f835d0b6a427c3a6811b059e09840844005808e0084066800b0206001400b80f90f22048e2af8606800b0e1414583170262001483e86b10245001618b838502a21ac40f78911000905461c28d6b02463812098c35f03a5048e13e86ab05160e1415a80190c760bd2002c35f062e0a2c36a81f103ea001417485a3045614b409c81511acd0336023887b019a008205bc047004202dc43d80cd802e1e3c064c283048502de01080b7019a127447a8629085603246e185d904020ad431f8035024607e400b4123862e169a05bc0210016111c0818349059210dc091835d0a12153c2da909f0e9a1d043fe811b22b21cac3c386dd044e182401c80b70cfa1872091c02100160e14081827f003e153c36483170bbe402414a849d193a31e407181551c0a4c94358813b09e602ac1d840e1821e0d12011c2a104fe0d4a010c047001f003c1c983c3020640743fd90090af20e4c80e88050e2e200438987710ff64024340854f06ae0f0c0c3887b08b203e42b48507091a00841a68123054a0c8418f81c1074604c40d2834109c900862b486432012038490382a90746038c21d87b509be068a007c00f0f1e0d3418b828b02ca177c22c8103070a0084321896d0512201438b81e50e5602ac283848d02c2086401686f5039641f486783c700460712144c7d12372427430b848d074605840e5400f8206003c154411b86ae061c3a087fd0ed645643958787237200e408d81330cf60a22007c3c304da0ddc2ef845901da003c1a6826d07860ddc1698c9c801f0c5c0078c9c847f08fc241410d9aae1fca081c29b009616a419d81030f1e026416c41038536040c04c832f07ba0afc2d4833b064616ac18b81ed0626043214dc2ef01320cbc18782ef01320cbc2d7829b07ba0db415f834b0e4916be1ee8099065e012c2d4833b01c2348421044b386da0c24392410381320cbc25982bf07ba15b40818099065e012c2d4833b05b208a41c386430f1e34240ee80168b570f7c14d45a981320a0c1974567880e0eec7ec45478a9a469a285c09b0b06142c1fc85468ac339a41f68fd688df11bc2d445479cc20e847ee44a3864a44d21a9c3530745127e251849f008d14e626392c085e30bc403c451586920cfa289ce5b07763982288ce73080e396a286c88f064a4162285ce7307ee3982282d00d26922522280c7690c761cc2093c127072513ce08a804689d315c483c439983ae009a1a9c4e904820c541a985b507310d4e1a984f305020a82279c241062a011c3c7824f07b607ae18981ea89d30db41ed4353935a06cc1a944ad8dfa02e2060c74d201236ec3c088a680630a2c1af924b045203048be83830062094a254c1b5008d12664cd84978366125a244cfd307763efa21cc30706e110de1b1827f0a0510ce1a6837109120d8c20b833a83e30e1414581f0883308e4087824e828f0c4c0a34029883227cc0238571014a15cc4fc80291325106602385710b55105622a905880534df481580470ae20294294802912f61e1c80e8679139a05244a44413831e06341ce44118092021a207d1af13e510362908479235a009a110c22107e60eec7e042219f720c6c7ea403b8aa200ea06ac0d507e608821a7c571069e436a205c9bb1396270c8e089c48813159c25443f187e213a21dbc3f1076d0f861f883e0813b103c04e4407881a0272202c5130139100e205809c8803105404e43ff8a1a02721fdc50501390fe6201809c87ef100404e43f587fe)) (q (ReplayFast.packedGroup 6 0x428415e8b65003e19940f989270926026c898859b05260e0c830807a808b031c0d180470d220a2c97b8169003e08ac44b82f9008a04ec830813703820862115d04b0fba173c33340c7834608ac830804702d2436c28f84fd0d6a1ab425781b1018e0524345845709a600d4813801f0925031e873927b01f2031a115c1a302d20ce417c86ad0d6a4284023801f03e60a2c7f1893d124d07ce93d80bf0ccd068e0b48571034607cc2a880812206436c35686b520c241b400d81fb030605243478599271e018c69e849b088907ee257857102d2440c2a88317136507ce0f983170d2107ce0d1857102d2060c0d68fe703b601b413790610afe0be435a906d0036054c89f8333066a34f48258599118211120edc93920c21f7417c41a382d215c40c0893709f214d4299853109fa1ab49c081b3081a16140bd904b0fba14e434885cf0516359c0d1849b06be06be089861b026903f618b81b302f61f841618325261e03f20cdc3170516065c0b4845722d606cc987866f05f1065e2b8831702d2052486d893708ad044e08984a913dd044e1898197054625fc4cb811313a2217c4f0856f06920db441d804708921024462810d0d3202943c09009101208cc5048549076646440968097112e230c4e04197854625fc1c5811313a2265c0238a0f046e2704503909f01824c02089c047022606b44bf4113932e12a408989ee831727e49c589ea82a3268402381ad1312062c09fc9eb02a204fa0c5c36d0696011c9c588610f060c0c50e4151808e06b44c4854f0842276c1af8317051623240c5413f850604d2001c4730efe11c4295843f0006009a09ac047026a029425489a9035a0cec0a8813f1362065c4db91bf255a201c4d287190bbe1d7c4d341979316217c33589a7134a065c4d188ed237d065e4c5856f112e1a64265413f826a029425489a9008e06b419d8151027e26dc10e898a827f011c3c889a70606076a09ec36910c104d609a84a9135104d60238135131615a40d6833b0a0e0c4c0cd4135808e06b419d898b02270db42da411182a20cfa084c59d14c903a64f180ed137502a60548978816f007c05b8237008d02de05b81ad01c3042c00f80b70ae6126c37b849f090e038431786f30dda1cc408480e9022204d445b89f112f61d343a8854d06ae1d0438a8197022602ac05282ad0d5204fa09ac2810221044e2b480ed087608fa088c0b70ae61bdc070862f0e621bcc00f849b02160d9c084852f093e25d44de89bb0692044c25e81250222270c2b689bb0daa06949908155069e21844e24113827a26ea074c10b016e126c00f8487026a03a40898974826b22dc889883281d30544074827f067503a600f80e9091e12cc4d3410993de0a044e040e1803e02dc07081f3014a127c1ff40e1890e007c05b849b01c2042c08441139386268c21d85468213007c05b849b0226153408489bd138626ec1b6842110c20c240cc4109816e121c00f849b022604243814113940e27bc4e089e1213e0d24088d0090f024e2a085c1b5016d03864bf89750212260205bc01f008d012e1d183db049e012c2584083826a1e02025c23b03520c5200fc4a5093a007c0d881a90192079200fc49f093a0444025825720e2044c00f906100da127c7d3404b8226042c041849f003e4184252849d0c9e196c313862101c2012c90382af05fa4294294851f064a0cc449886b7016d031e7d28f8d07aa3e5200fc1130a32129404c80c704da0a440d4810301c2012c00284b909b20c1c00f82970a0606662b6819a818f06a425280990502127c063810587fe1162063c4a501320384002804b0a320a040cc814706be031c15483c301da127424f8575035e4bf425d8105003a094a0d7c10b1d71066600280c705520f0c0768541063a393435e8eb911722d9a00ec01d117208ac296841b0459064e0c9906111ad05fe2a1855b078503862528099093a121c088810b022605fc0d7824301c2091c37e809906d6127c25681fb12ce247497e8198848f02642fa849f20c21bf42df8192848704440bf81130216127424f851920c2090a05bc147016d06be0bf84a5021602640d78519095a007a121c49f082a143432c907100d906be24f906102fe06a4089810b0222129404c80f90dfa090c0bb831d05ca0b8427e9059035d090e24e849f094a3eb405b8ec71f2a41c413384810a1a0a420bfc111093a127c327825720e205fc830829482ff044c32a817e828303e40a0412989b20acc1ef84a0816f3e5405b8f8c81c309b412e82a9074612141e14083894a026203fc2a100fe122a03ac38b035204a4081404b808e008e169804b0576127c24e82b501064cdc13081a905b2008c03683e7048d008e15a82bb009606a4081808304c20a9403a849d04860db416c82e305d60a6c1aa8653057e0e1c01191bd01c10b6608982ba857f127c32e86ef19c2455215dc2b505760afc173832506520d8416c864304e609dc673866085cf06a415d82d90c8619841c3810300960ad41698083057e0a9412182e711920cdc85e42e781061e0c0a387f285b3012c15a82d301060afc123c577048e040a169c1b103520bfc15f829b009610cc1418242857f0afc15a42bb856a0aec15fc4c304c10aee0d881470096185c0d48103048614fc01b42b5835206c4081804b000a005c25383c3091a116496e8392854b) (ReplayFast.packedGroup 6 0x180c20e81a902060e2c370801902d201d4257807f09a6135c22b90eb08f101fe1c5854f024a052407c83b280eb0e2c370854f003205a437e804700ea060c09280b10766086c72d407587161b8400c836f05fe0c5c0914031803200c412a8103008e01d403f802080eb00c412a80190206011c00b807500ff024408a80ab062607da03ac0630502140c0f680e48063040c2a7801900160d2c2ad80470a4e033c39581950156049408a81810116024404281750042005c14b828b00620bcc19283310afa0b0412c90650cf2185c36f87fb10060ae480487a70972427c03f823d0542119c8fc40318032011c0108017052e0d2c081854f032a049439580ab0a8a0e0c23b80310d3215f419482770c5e039c3c0807481cf149c2a7834b0ab64024404894b02da0694373838107f610f2067c7410f0601d62ad834b0751006615881030032033c073816d00ea03bc80480ea81cf00640bf8075019e03bc15881030a4e03ac07380f5111a0aca075c73f0ff61b2439587d10156185c2a0917d0871039e07380eb0562040c2a7818906964024404894b034a03d444688df244618d4318847f0f6a139c336812102be1ce4382877b0fb204b43428d7c81eb0c2425040ef819e149c0c48019069605fc07780f50566128428e82b106860e34224924d0206139c3c0854f033e043207ac34b0a4e0d0c0ac843d01ea1122077c019019e05fc1a5838d0f0240240b680e30f061d0440485270686055403a8047003e0ac4081872b015604540488085029e01e42518941050608e2072c28306c5033e067801880eb006403a80cf84d209541ec834b067d01d600c8075008e039411e827f047206a4081853d213e03041bf40758a4e00643a38128809746042cf826e80330ac408182a904ba129c90283930562040c0a380750096043c0858047003e05fc37e835f0032129c154825d01a603bc8dd401986be153c1ab838d232200dc0e987830156114422586171f861e948178dbb0bea492c8e186670cc6115412d92890c020062025c04700960d4a03ac1470562040c1ab8047003e05fc14b8131071a1e0c06781d500ea06640b94131894e09741e191fd101a033c182410b88320d8c1b8885f03c903f68f18b670ccd03ee158810281e712dc01340258ae200840b48603129a195c328802509fa14ac17c84fb0e3a12d41538872804b194432b802102d2253430181ad0d5a1f7401a8057004a009c29884b70c2a32241ce833706620ca41188183118e054c17940258cae194402b849f036606b41f2841d1e82060c2c081391ffa167c0a68257026a42ec0128f4d042239d203dc6030cae194402b835a80a30144474405d9f123e842b28ee4808b07441098208804701ec0f740218042011402e80230f22042c37e40238216008a02ec0450b060082022c021003e01740238021008a05a443a9381074a1ad483081fb20da4e3c00d80cd08b6018c27440cd874a40341bc857100c604da02ec04502d2011c2b8805d030203f40bd89371182104485d8fe107763f3a02ec05d004201140b480cd0a1641b435a8234819b41bc27e82010b96455202ec021056201140b4801100ba04940be81530fce033403b850b273241842dd40cd81f64284998820120c2194c05c89cb138a26346fa82d680bb0044158802108ae01740668b67093619643f68257040241842d240cd8022017403bc511074202747e5405da7324cc40ab850a804305a402e8197004215c40d6808103860e642c286b5235a06cc2a980cd20da04c40088153010e09ba010c19700ba4284022802100ee06040bd814103021f84161835f233e4c8c333407780420174022816900ee046c2c580f280ef0c5c2af8fe9080239ea010c05d008a12bc03b818102fa046c26a8f3100421e340c94077895e01140b48077126e05ec48090da80ef01740318045037205a408d8183099a162c0e783cd00ee41849c782f91a7a1ad4431407789fa026c35a86048047011c01186fc80bb05a402e84fd0d6a01dc04d8161076a07c20cbc1b5013105860b4805d09fa01dc04d91550b9610041f9831b1ca504ee3678fda818b3e441228f7e80ef01dc04c807700ba1f2437e4077830205a402e8045270206cc07e807700de024c2c580c480ef01dc062d0bb044101de12291810cd101760b4805d030224da02ed06102d2017417c8319056201dc00286fc80ef05a4830805d05f20c5c03b826f008a06cc43a918120c242ec0ff4077856205a4830805d05f20c6429584790ca21cd42f686050f1a195c4a380770f4211b437e81b30fda254496f405da0c201740624137a1260f340b084c8818b09bc72683172302257c2e18401071e38ca02ec4eb0d6a0b1c27886b320c2017404c86fc80bb16043288063008a195c13a805d0c0a06d40d985cd25be0e9c85d83b880f7100418d8e5880bb05a426a83a502fa0d642e5938f08d20a1a022c169008a018c03d85710b06031443a819721b61ab435a91ad20da004493d826f00ba031e0638dd3074231f2063c401071e3202062c04500f6160c062857100c605a434892f7018e05ec899819b004e13f4195835f0a6212d479a8539044e240c0d740c78d220c5c022807b0b0605a40c18fe703b609ba062c1b300f7011402380c50d22177c03d40c58f2201ee0d886fc808b068c0228317063203140228181062e))) (q (q (ReplayFast.packedGroup 6 0x244047817b022a02bc08384b5056e1ab408e4107822a242c3468106823b3cd435c82c30cea164433740fd820205ec0588115017e043c047803702ea02bc05980ef0926047401a862d029a19d483b80fd06be19ba07ec0fd0cd104760cb80990c4e047407192de823b189c1588197020205ec0588115017e05d40778f350ba60b0c1b280af00ea149408780370c2e016c4a1892702d60e741178d3f0cd10456257811c821f04040ba80af021e206403a410f806e04040ba80af004202448998820806f04040ba80bf015e00dc88180ef09fa195c0964037816248ec0808175017e17dc092803725ee1b3c11040b1820205d405f8617015e01242e880b100ea195c02d80e708d60f4427f862908ba13f43cf82230bf219a2073c1250556039a080c0bf015e040408781150136031c09b80ab095e018c16e81470fed04de98b92030b16018c1384115815e195c04080b31259043e08080bf015e045432b841d021e020407d802709ee3fdc0b3816905e2002a08ac1010ba202fc30b80af013649741f281cd026e01ac02d81e9028e0f44257853b0c1e00d408a818309f6052435682f1009649ba08ac4af015e05bc0b483ef022a2074867918f24dd051e05780130b1613b41684137820202fc057808100ea03ec05981371fee049e0c18169024e49ba080c099015e09bc32b80b30226020405f81970562046c30084310202092c0a3814d82d21ab4077414789b6259a080c0dd220a22cc00c86cf1d6102fe0cb8099056202bc0c0817d02ee051c0a080bf0cae171c072810101de048c825878d07ca0fac0a7824b01ba05320a7c0ef02460f941f580af020206e46488675063a0d7c1628251029b044c48b814d089e388c1028e92829b3d9c1028e5a817f06040bb8147028202bc137809b0ba20f940e680bf077e07143b381e8817f06040bb8147028209bc2e881cd013605f40cb8099056202bc05f831709b6053406e8c910c5a2ccc14282cb0c1e184429c80c1262a0f4496a827b25bd0536057824b06be12d40a1828f09f64a7c0608178817f06040bb8147028209bc2e881cd013605f40cb8099056202bc18e81f904960b2c01a80bf01ba0d9430880c1050a0f4496a82df25bd051e0bb817d0302065c04c8021028e031c04d826f015e053405580e7095e030414f89350bee1a241fe84c6829b09bc04d9203262e004431492d50be64b7a0a3c181015e195c32580810166165408d4143815e4c620a0c94d24b904de0299074814303740509002826702bc263403782660fcc01b41339f020eec7c7412d8bee04b2098d0e91d3904b697b815a81e730bc185802117f100160798004804b009400240cd819a0012001c003000904ae24a8004825309040024127836e0012092d3810009048e1cc8004824314040024027804e001201dc03b000904768af8004822b1414002410f844a0012085c34f000904168ae80048207252400241018e1a001207dc1d7000903e61bc8004810f021c00240f58b260012077c1c3000903b610e800481d7243c00240e790ea0012072c83f0009038e11b800481bf099400240818102001206dc7e50009034e3c98004819f0e9400240c9a72a0012060d00d000902ce46080048163437400240af8ae20012055c551000902660d9800481231bdc002408b8ae60012042c6fb000901de24d800480eb1614002406d8b060012035c5810009011e2a98004806f0c6c7bf4031800a160c03b401f8bda040200ec0050aa216b200cc113026a0a0c05a897a802f01ac866400f886a01b2006c50b0009002e35e821b0ef9001607d800b0a9e0d5c023801f001e0aec25c8005001a06c404683c3094e0aa41b9856d002e0a5c0a482b90f0e19e47658104802f129c36a85410726049c9048459024a15d42578ecb02560762006c0170322003c0058005008e06c40f283c3094e0e4c1b9901d05521fec2b690090af200340d340178016153c1ab8191030e011c00f800f057612e4002829703620eac1e184a707460dcc0f2878f05520c4413682db0ada10ec3a6875101da02cc05782b90e820b3c3d187150f0e1f448ac84830cfa19ec30c811d02660f5c0a1400f8016026400c400b8132002c002834d001e09741e18047003e005c158810303420e4c18b828b02ca37c43fd8288802f0014069800f813209f2005c005008e06c415883ab0786040c007825d00160c041c9400b808e06c4158800f04ba0f0c06f80d2800b011c00f838b001601d415881030a9e005c0028255084200c41bf80e3018205b200bc04700ea0ac41c580190a7e040c00b85b507a61e3c1408502802f01d4023838b028e007c15881030a7e00dc30b854f232202ac22a924b06960e343c180190576005c1598417084211f413185750f1e36ec17b801d0302045200bc075008e0e2c0a3801f0562040c29f80370c2e153c8c880ab08aa006415d84b906961c940cc829701b6005c114864303ba342203ac2b10191002e158838b0dc21bf4023801f0016199c30b836f02060c4c01b400b80160d2c03a846100ff0c4c2044075862615bc1c586e106961bf41b78047003e493431786630c2e00dc07d400b87161b8437e807507161b841a5801906de011c00f802102d2024427e81a90d32040c005856b0dc620343fe87d10c2e198c01884490fd2247203ac38b0dc200640238f410042) (ReplayFast.packedGroup 6 0x5c0138521024a091400284fd030205ec26e8429073a0f8400c87990f3a1efc1f88041007e3c1a020c42903c60914366804112663fdc022404180d2111c1de8129013e412c7628ec308f60a6201fc095048a3b8408c84c10e0a3e8401e8933000600fc7934039801205d404c8017024a091401c8041212e082c0fe8f36808300e400481750132005c0928245000a05ec214839d003201043688f0e8083025421481bd004e1484092824509ba019416686d11dda046489387390d9e1c147ed803d1266000c79b803f81862cca01cc1750132002400b84fd024a0eb40c080c50d9a3e4c017c5d52095005e0248071083e024a00ac11921f60f82004c175030205ec04c84dd0012005401084db002e00e476e8f051ea600bc16a91ad1f1500be03293111e4606ec08c80710126010c74a802f224e1ce439e87050ec2025c76080f72336097c7c385e303cd00e60cb817b022a005426e84050081005e04c800900e2005404980430042136c988817b080e005c01f803900da3bdc00a817b002e04540cb84dd097e010618980f28073101c18d801902ba00e4777403f9e82002201cc31b097e0a740fe8e8d00823daa00bc0091e820054203831b02f6060426e80eb01790056004807102ea06040bd82b101321374212808f0846006402d8039007e3b7c7708ee3089a005c02e807b040e19840898ed9002a240c29b4017802e01761cd81128073016c0048423003210940c0809900723b0400b839b01e2044a01cc05b030200242128f83084600640bd8edd02ea3c1408c8d7f0826023c1f182b1013202bc26e805f00721b343638f8d00ba3e2c03584eb1a7a01e4164816b0b1a0e7439c80950162028c38280f1107501e6048929e80733b7408a84dd007200f474a8f2300f609347c186cd0d8e01747c5918f037e19ba02dc0090826023c212817502f6137402d80bf0da2369c786811900f23d940de82cd00ca449c39c86cf0d963f2c7e38fc900d613ac69e80cd0e0a00e401e8ea11e66028c4b2918e819b01ac0bd8095073a1fe408b407989ba05ec0ba8009084a108c00c805b017e104c3688f0d02320f8c0388079059205ac1ce8095019a3b242c6805f0e721b3c7e382ed1e6606ec01e8704819b108c21287e90cc102fe3688eea80b700240bd81150da2016a03dc0d701ba028c082405b89ba05d4212808f0846006401f817b00b6083c76b405b82f613740ba8425011e108c00c803f0d9e3bcc2eb86cf0d963bcc8258ef4807f12fc2b2803f07e21ef4824872f076e16cc2e285bd1e22034c7a3400982ea05ec26e805b011e01ec217806d017e033406784bf0aca00fc1f887bd20921cbc1db85b30b8a00247878f3701a7034c87b4009807e12fc1f887bd20920edc2e285b30b0e1eec853872f0aca0f8400480671d6a3bfc069c29703bd033e3688ef6819b016c03d842f00da3f2c36880bf80b601ec217806d030205ec26e80bd9f4a3ba42b28f8c80f705d4002805b073a009c29a85310a4213f405785eb085a01ec03a405b82ea009c29082b1032e02640578021017a016c03a80b3030a009c29080af09fa016c03a85eb1042181405b8951263d016e27e85eb015e016a05ec0cd00da02fc1c780bc817f02fc1f9831b1f6902fe05f8fbc819b03341dd84071fb903367dd83f71f95031e74f86d11d55030600c8660817f0eec7e840bd87ee101c7d9401d803a17b430280bd030205ec92d40bd8b9a172400e85ed004202f44a180bf013205f40bb9309262a03bc32883a7035502fe01084db0b9217349a88d3924b602640b780ef0ca20c3413992de817b172c048811a803b02bc00e80bd017e165c92d817700b6048a05fc0bd0002006405780bf012201d407d81230a4613dc0bb87dd072220d445240bf817a007400080bf22aa026405e8001003202bc27e84f7227a05dc0ba80fb096a194434682c3106a425c30a8903044e07c401a85ef0226113471e40bf8ff200640578601104207340bb817502ce10c405f84f7227a14d407d84b50a72194401a88350c2902fe05784ef0fba0b0c7fb80b120f502f600e80af02de048c27e85eb00b70244410401d800205a418b80250245000604080910002007402d80c1017a034c09285eb02d24a7a05ec0af0bda1074010929f05f5016e000801d010219440488099056205bc0a48125083a008400f80bd051a0d4402d818b01da0b5a02dc4af015602bc3c08783201225841be8108803b02bc08a80cf02de05243a291028003000408a817b04dd000600e84af00b6020404880bf000205d407340bf815e05dc88185f7253e0c5c8734001803a175426784af00b602ac057818302ce058c27a80bf000241ec02a81d9031e00ec29d83e3088600d434481de817f12bc00e84cf024d0076257805b0032030406d80f902fa05ec05f812b20c2007493740bf818205ec257805b017e071c1f280c7019902fe060816f095e016c05791030bee05ec0be80f901b6033c055801b031e41b41e081cd1a7a110c01a81f9003a01e493740b1808e063c80f405b804e05d404d4037827a264200cc10102ea006432b8f410245006601b810102f602c408a80bf032e0264158810f085e03f402d86270c4a173c2e980dd058642ec00c813080b701ac047861700b605ec08a81cd020e1a448f1811d006a183c07f411d815e07e483b8668820f)) (q (ReplayFast.packedGroup 6 0x6c00980dd010212bc0038021015e0324005800f22060bec0bb80c6803b26644c88993134214544b8401b810a01b40004013815612bc003800520e2008404c80af067a004c08180f502de165c27c9103053e41b401387ed0656094a009c0af095e02ac19e808120e23f9c2ea803b0f72004c129832b065a214401a802b084e042a007cfe70076004c94f85a10bee17ac22284c719620fdc65b400b895e02ac0038005020646941ac865e800f001400380030062002a003c0030016001432e8201000a026400582b100ee41bc3f685ed0cb2001c0108197001e4d7c04c8653003e3be4830865d261602dc99780b908160b5a007c00b032e0014158906f1e9e001c0108153063a060a005c007000a02640058003032e007434890bb0045002e001826e800f04540a480ab095e134400280af000e1d1417d4007800e04540928171001d001e08a8149015612bc2688b65000a0084057913320da00f4137801b02ce23bc03b829f21d6219469e4005893e00140bb80030282006400381430122127c33386630c06118a003c197093e001400082ff01320ac400383170f2e22741b790bb0c0e00ba003c197093e0ac404c800505fe05dc05780030282208418e829700661fe426d8019000e00942fe8039001600da01cc97b13ba27e46fa81d50d421fc48c64033893227cc4c1819914210096223826f1fee257c13c8451043e018405080d8800f11bc1f280af093e044c003826f0cc20efc1de802d016204a406184b5023d001e05781130166011c1f2849f083a194408280a70a56110413a87dd005a319496f40058006026424f82b1015e065c0038001000a037c05980250066126401b89928067010400589f113e625ec4ee89f90ada46e41ba82e280170e540a8856f005e217c0868089001500be978898280171fcc041840a800b127c001803308620f940028073001602444b3400b893e001c001803308620f940028073005e026400c82b10072259c328800b04ea2d9c8b990d322f900e624f8007000600cc21883e5000a01cc01786010c06026400c81970712259c328800b26262d9c8b987f906be00b42968ce51729001624f8003006610c41f28197000e000430086030032009401c814d0a4600140fa8966805f127c001803308620f940cb8007000218043018019015e010c4748051028a00bc0fc80250072148c00281f5001500be24f802e8087026424f8003006610c41f28197003205a40398043009a002a021c11301e20106189830b13b900ce0038603093e065c000800307a23fdc008858b02d200be039800a800f000c24f80af013609bc003818302d213b40178041006601540974041893e026c27a826f0baa056a019c49f032e00041e8402f893e000c04d84ed24ba09bc05783bf077a22140e680b0800f127c001809b04de02bc00385310a6614d425a84eb0a72056a003c003093e09bc029816f01360f9492e8019015e001c02383bd039a02c40168139031a11a4143804b00e649ba003c16f015e13ec001849f04de065c000805301360f941e880ad0082127c00c866700d6000c137819700023fdc017809b0132085400391371a7a3fac08984510065010624f80c08067127c74c8181013600cc7108ea70d8e3abc02184db0081010e0c08e2105ca01061068e9080671b3474c81811c3e1b0c7558ea9012202640bb817d1d0239fc02c84c10066010426e83f10f821c843ed40418d760c5c85d403f93e207ac4c0403d807a0e8404e8da4807b32042038c74807302bc03a40358baa212c1e6801300220fa42708132804f17dc8e8802720da004404340278396424a00bc0171fca0e847334017871e10047384015a1120f2413583cb0b2e119404d400987fe0292002c03503920342001c00902ea026400b8125000a000c01384b5048a4b04368813a800b000c01c800902ea026400b8125048a01240c0817b007e00f400290970eba0b0c1fb8f1b1eea0a7426089d4800b13740bd81750012026400b8125048a00e4001803f007a001401384b509fa10a409186d11e0600542f090d91ee500561858014807b1b4476d4005807e000c01c81750132002400b8027096a14840928245000a13f40c0817b09ba008435a8429073a006404a8041007a3b6c10b8ed2808317645998ff701860a1a01ec339059245ac34986d1007900fe00181750132002400b8027096a14d427e8125048a0014024817b09c601bc3b7802d0592025496086d109ba00f43678ef2807b00f43678f48807b00f43678f12807b019c08c803c802b019c00a400382ea02640048017000a00fc1ce80950072009c29a8125048a13f41d6818102f6137400180c51eb23b8478384e30ede04640338f27059200f689381bb007a21aa001c1750132002400b8027096a04940c0800325821b347c9400382ea02640048017007e10a40918019000a0e7401c80270a6a14c429084fd024a06040bd84dd0bba000c3b782c9008224cc3668f9b1e123b945b7806722a5010684c85f9015e0ef41ad863d00ad000e2ee842909ba3c0476c8f5700ce2dbc366879d1eba43d44998003224e111c04f82c9053243941cf403f807200240ba8099002e0494122818100421dbc7aa83f71eb100e60ba80990012005c0928245030200e4101803f07e60fdc0758fa4807f080c01c85e700d206f40ba80990012) (q (ReplayFast.packedGroup 4 0x2c4d080e305022632005d0090f0200241a5851a8013001c08980010296000c0cb897b0052061c00489f9012203944c989f30ad212ac0058755102a27c2005c99301c622da004c1970002052c4bd811313260d5c2a5837b235e02ec9be88310bb627cc4e688110cf226a40a4875306be1f8406540078002052c001849f032e037c00389f912f6264c046840e800f000c06f80010296127c002898913420db4046831325e22872002c34b00fd000e04c8009000302bc0028021000e002c023807701be02cc042800300c6000484b800f002221a4027845f01864cc41e78249001a00b403e894303fe1b0c00b4011801e001c002800b00ee02bc05980850002425c00c8256801f001c002800b00ee02bc05980850002000c02380190562037c0078f3f0efe004c008801502ee006c39a812d20d9006e0028099001601dc00c8007056202bc00180b3010a0004007909701aa04d200ac0af03c1004e01080af079e22144a184fa801f0264027935d26620f3c8ba800c80170ac400380050016003c0718327032e026496f400f800e0014005884b211200841e48943002a01b411a400b8036065c0098081013204d400580e301c2263413f89928017006c0cb800500c6004c04c81350226008400e800b0a1e02a405a803f022225ea005c0050132) (ReplayFast.packedGroup 2 0x1800101320292001c0990012001400480070226152c000814b000602444c489a108420c4c2b4836d0339000e0058009001a321409f80030ad23264642849f011601d4071800101d204848768603039e20a2006c1971342038c979400b8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31814 : (runProg 6 (evenMask 217) (s31814,get4 s31814 0) p31814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h64 h76 h79 h80 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s31814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z993 20),(R Z4862 u8 8),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u44 Z1826 44),(R Z5664 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2660 120),Z6680,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z141,Z4168,Z141,Z141⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5141,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1996,Z6006,Z1996,Z1996⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6926,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z380,Z4450,Z380,Z380⟩,⟨Z1414,(R Z5262 u79 79),Z1414,Z1414⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨Z3318,Z7321,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4760 u8 8) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1583 93),Z5515,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2477 80),Z6498,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3614,Z7689,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3983 u8 8) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1009 20),(R Z4893 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1850,Z5719,Z1850,Z1850⟩,⟨(R u120 Z2764 120),Z6728,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4224 u79 79) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R Z5171 u103 103),Z1323,Z1323⟩,⟨Z2074,Z6046,Z2074,Z2074⟩,⟨(R u60 Z3006 60),Z6995,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4525,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1477 29),(R Z5292 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6274,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R Z7500 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z742,(R (R Z4783 u8 8) u79 79),Z742,Z742⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6538,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,Z7720,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4018 u8 8) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),Z5090,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),(R Z5762 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),Z6812,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z282,Z4333,Z282,Z282⟩,⟨Z1356,(R Z5217 u79 79),Z1356,Z1356⟩,⟨(R u44 Z2152 44),Z6088,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3054 60),Z7118,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4592 u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1498 93),Z5436,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6378,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,Z7543,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4817 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,Z5572,Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z6580,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3732,Z7745,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1152 24),Z5109,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6855 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z299,Z4385,Z299,Z299⟩,⟨Z1391,(R (R Z5239 u79 79) u103 103),Z1391,Z1391⟩,⟨(R u44 Z2197 44),Z6146,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3211,Z7242,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z541 76),Z4650,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1532 93),Z5472,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2384 45),Z6416,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3505,(R Z7587 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z934,(R Z4840 u8 8),Z934,Z934⟩,⟨Z1789,Z5611,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6620,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3813,(R Z7795 u64 64),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z997 20),(R Z4869 u8 8),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,(R Z5682 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2688 49),Z6690,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z176 76),Z4188,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1278,Z5148,Z1278,Z1278⟩,⟨Z2032,Z6014,Z2032,Z2032⟩,⟨Z2982,Z6956,Z2982,Z2982⟩⟩,⟨⟨Z386,Z4470,Z386,Z386⟩,⟨(R u60 Z1420 60),(R (R Z5269 u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2247 44),Z6218,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3323,Z7350,Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4767 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1604 u79 79),Z5522,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2491 49),Z6510,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3620,Z7694,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3994 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R Z5060 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R Z5726 u103 103),Z1857,Z1857⟩,⟨(R u120 Z2776 120),Z6742,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z244,(R Z4234 u79 79),Z244,Z244⟩,⟨Z1333,Z5178,Z1333,Z1333⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨Z3037,Z7025,Z3037,Z3037⟩⟩,⟨⟨Z466,Z4533,Z466,Z466⟩,⟨(R u93 Z1486 93),(R Z5306 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6288,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,Z7517,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4802 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5544,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6550,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3677,(R Z7726 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4022 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R Z5094 u103 103),Z1127,Z1127⟩,⟨Z1930,Z5769,Z1930,Z1930⟩,⟨(R Z2839 u103 103),Z6829,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z287,(R Z4338 u103 103),Z287,Z287⟩,⟨Z1360,(R Z5224 u79 79),Z1360,Z1360⟩,⟨Z2171,Z6108,Z2171,Z2171⟩,⟨(R u60 Z3061 60),Z7131,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4602,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1503 29),Z5449,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7554,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4821 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5592,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6590,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3741,Z7757,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5117,Z1167,Z1167⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨Z2893,(R Z6862 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z317,Z4393,Z317,Z317⟩,⟨Z1400,(R Z5246 u79 79),Z1400,Z1400⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨Z3242,(R Z7247 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z548 76),Z4671,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),Z5476,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3553,Z7606,Z3553,Z3553⟩⟩,⟨⟨Z979,(R Z4844 u8 8),Z979,Z979⟩,⟨(R Z1813 u103 103),(R Z5627 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z6654,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3823,(R Z7816 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4876 u8 8) u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1834,Z5708,Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R Z6700 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4202 u79 79),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1292 93),Z5152,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6022,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6968,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z394 80),Z4510,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5276 u79 79),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6242,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3328,Z7383,Z3328,Z3328⟩⟩,⟨⟨Z671,(R (R Z4772 u8 8) u79 79),Z671,Z671⟩,⟨Z1639,Z5526,Z1639,Z1639⟩,⟨(R u49 Z2498 49),Z6518,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3637,Z7699,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R Z5064 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),Z5733,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2801,Z6798,Z2801,Z2801⟩⟩,⟨⟨Z264,(R Z4251 u79 79),Z264,Z264⟩,⟨Z1344,(R Z5209 u79 79),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6066,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3043,(R Z7035 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z482 u12 12),Z4553,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1490 93),Z5422,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,Z7523,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4806 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1733,Z5552,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6558,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3691,(R Z7731 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4027 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z5101,Z1140,Z1140⟩,⟨Z1940,(R Z5817 u103 103),Z1940,Z1940⟩,⟨(R u120 Z2871 120),(R Z6838 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z291,Z4352,Z291,Z291⟩,⟨Z1370,(R Z5228 u79 79),Z1370,Z1370⟩,⟨(R Z2183 u108 108),Z6126,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7169 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z505,(R Z4623 u103 103),Z505,Z505⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5457,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2356 109),Z6396,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R Z7565 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z926,(R Z4829 u8 8),Z926,Z926⟩,⟨Z1763,(R Z5600 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2554 113),(R Z6600 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3762,Z7770,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z5122,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,Z5986,Z1973,Z1973⟩,⟨(R u113 Z2928 113),Z6872,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4403,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1406,(R Z5251 u79 79),Z1406,Z1406⟩,⟨Z2232,Z6180,Z2232,Z2232⟩,⟨Z3260,(R Z7271 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4751 u8 8) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1564 29),(R Z5483 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6436,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3566,Z7618,Z3566,Z3566⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4851 u8 8) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6662,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3859,(R Z7842 u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1005 20),(R Z4883 u8 8),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1838 44),Z5712,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2742 62),Z6718,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4211 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1310,Z5164,Z1310,Z1310⟩,⟨Z2069,Z6030,Z2069,Z2069⟩,⟨Z2999,Z6986,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4519,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1445 76),(R Z5284 u79 79),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2297 45),Z6258,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7493,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4776 u8 8) u79 79) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1654 u88 88),Z5533,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2507 113),(R Z6530 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3644,Z7707,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1098 24),(R Z5068 u79 79),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1870 u108 108),(R Z5753 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2810 u56 56),(R Z6805 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z273 u8 8),Z4320,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1350,(R Z5213 u79 79),Z1350,Z1350⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R Z3047 u124 124),Z7096,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4566,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,Z7534,Z3424,Z3424⟩⟩,⟨⟨Z830,(R Z4813 u8 8),Z830,Z830⟩,⟨Z1737,(R Z5561 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z6568 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3706,Z7738,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4032 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),Z5105,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,(R Z5831 u103 103),Z1948,Z1948⟩,⟨(R u120 Z2878 120),Z6845,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z295,Z4377,Z295,Z295⟩,⟨Z1383,(R Z5235 u79 79),Z1383,Z1383⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7216,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,(R Z4628 u103 103),Z531,Z531⟩,⟨(R u93 Z1527 93),Z5464,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6408,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3491,Z7582,Z3491,Z3491⟩⟩,⟨⟨(R Z930 u84 84),(R Z4833 u8 8),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1783,Z5607,Z1783,Z1783⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3767,Z7782,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5133,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1983,Z5994,Z1983,Z1983⟩,⟨Z2946,(R Z6877 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4426,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1410,(R Z5258 u79 79),Z1410,Z1410⟩,⟨(R Z2237 u108 108),Z6196,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u120 Z3299 120),Z7285,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4756 u8 8),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1568 29),Z5502,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6446 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3591,Z7625,Z3591,Z3591⟩⟩,⟨⟨Z988,(R Z4858 u8 8),Z988,Z988⟩,⟨Z1822,Z5656,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R Z6672 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3868,(R Z7852 u64 64),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z994 20) 24),(R Z4863 u8 8),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u44 Z1827 44),Z5666,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2666 120),Z6682,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z4170,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5142,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1999,Z6008,Z1999,Z1999⟩,⟨(R u60 Z2962 60),Z6946,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z381 80),Z4451,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u20 Z1415 20),(R Z5263 u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2243 44),Z6212,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3319,Z7326,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4761 u8 8),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2481 80),Z6500,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3615,Z7691,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3990 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,(R Z4897 u8 8),Z1042,Z1042⟩,⟨Z1851,Z5720,Z1851,Z1851⟩,⟨Z2770,(R Z6730 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R Z4226 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z5172,Z1327,Z1327⟩,⟨(R u120 Z2075 120),Z6048,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u60 Z3009 60),Z7004,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z455,Z4526,Z455,Z455⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5293 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2315 109),Z6278,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,Z7512,Z3373,Z3373⟩⟩,⟨⟨(R Z746 u16 16),(R Z4799 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5541,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3668,Z7721,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4019 u8 8) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),Z5091,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1917 109),(R Z5763 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2822 120),Z6813,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z283,Z4334,Z283,Z283⟩,⟨Z1357,(R Z5221 u79 79),Z1357,Z1357⟩,⟨Z2154,Z6092,Z2154,Z2154⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7122,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u76 Z498 76),Z4595,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6380,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3454,Z7544,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4818 u8 8) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,Z5580,Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6582,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3733,(R Z7747 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1154 24),Z5110,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1963,Z5960,Z1963,Z1963⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6857,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z300,Z4386,Z300,Z300⟩,⟨Z1394,(R Z5240 u79 79),Z1394,Z1394⟩,⟨(R u44 Z2198 44),Z6148,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7243,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4652,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1534 93),(R Z5473 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6418,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3531,Z7589,Z3531,Z3531⟩⟩,⟨⟨Z936,(R (R Z4841 u8 8) u103 103),Z936,Z936⟩,⟨Z1799,Z5616,Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6624,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3816,Z7805,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z998 20),(R Z4870 u8 8),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z5688,Z1831,Z1831⟩,⟨(R u49 Z2693 49),Z6692,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4194 u79 79),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1281 93),(R Z5149 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,Z6016,Z2035,Z2035⟩,⟨Z2992,(R Z6958 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z388 80),Z4490,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5270 u79 79),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6224,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3325,Z7351,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4769 u8 8) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6512,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3632,Z7695,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3996 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R Z5061 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R Z5727 u103 103),Z1860,Z1860⟩,⟨Z2779,(R Z6747 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z247,(R Z4235 u79 79),Z247,Z247⟩,⟨Z1335,Z5182,Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z6060,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3038,(R Z7026 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z476,Z4535,Z476,Z476⟩,⟨(R u93 Z1487 93),Z5419,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R Z6292 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,Z7519,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4803 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6552,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3684,Z7727,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4023 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5095,Z1128,Z1128⟩,⟨Z1934,Z5773,Z1934,Z1934⟩,⟨(R u120 Z2867 120),Z6831,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z288,(R Z4340 u103 103),Z288,Z288⟩,⟨Z1363,(R Z5225 u79 79),Z1363,Z1363⟩,⟨Z2179,Z6114,Z2179,Z2179⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7160,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z502,Z4604,Z502,Z502⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5454,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6388,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3460,(R Z7556 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z883,(R Z4825 u8 8),Z883,Z883⟩,⟨Z1760,Z5593,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3756,(R Z7758 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,Z5118,Z1186,Z1186⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z6869,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z318,Z4395,Z318,Z318⟩,⟨Z1401,(R Z5247 u79 79),Z1401,Z1401⟩,⟨Z2229,Z6160,Z2229,Z2229⟩,⟨Z3244,Z7251,Z3244,Z3244⟩⟩,⟨⟨Z554,Z4676,Z554,Z554⟩,⟨(R u29 Z1555 29),Z5480,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),Z6430,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3555,Z7607,Z3555,Z3555⟩⟩,⟨⟨Z980,(R Z4848 u8 8),Z980,Z980⟩,⟨(R Z1814 u103 103),(R Z5631 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3824,Z7835,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4877 u8 8) u103 103),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u44 Z1835 44),(R Z5709 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2719 113),Z6704,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4206 u79 79),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1293 93),Z5156,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6024,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2996 u124 124),(R Z6970 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z397 80),Z4513,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5278 u79 79),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6244,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3333,Z7385,Z3333,Z3333⟩⟩,⟨⟨Z688,(R (R Z4773 u8 8) u79 79),Z688,Z688⟩,⟨(R u80 Z1644 80),Z5527,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2502 49),Z6520,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3639,Z7702,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4006 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R (R Z5065 u79 79) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1867,Z5737,Z1867,Z1867⟩,⟨Z2803,Z6800,Z2803,Z2803⟩⟩,⟨⟨Z265,Z4314,Z265,Z265⟩,⟨Z1347,(R Z5210 u79 79),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6070,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3044,Z7082,Z3044,Z3044⟩⟩,⟨⟨(R Z483 u12 12),Z4556,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5423 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3418,Z7525,Z3418,Z3418⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4807 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1734,Z5554,Z1734,Z1734⟩,⟨Z2522,Z6560,Z2522,Z2522⟩,⟨Z3697,Z7733,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4028 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z5102,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R Z5818 u103 103),Z1943,Z1943⟩,⟨(R u120 Z2872 120),Z6839,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z292,Z4366,Z292,Z292⟩,⟨Z1376,(R Z5229 u79 79),Z1376,Z1376⟩,⟨(R Z2184 u108 108),Z6128,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7202,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z510,(R Z4624 u103 103),Z510,Z510⟩,⟨(R u29 Z1508 29),Z5458,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R Z6398 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,Z7578,Z3465,Z3465⟩⟩,⟨⟨Z927,(R (R Z4830 u8 8) u103 103),Z927,Z927⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6606,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3763,Z7771,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4159 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5126,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1974,Z5988,Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R Z6873 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z329,Z4404,Z329,Z329⟩,⟨Z1407,(R Z5252 u79 79),Z1407,Z1407⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨Z3261,Z7280,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z594 76),(R Z4753 u8 8),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1565 29),Z5489,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z6438,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3574,Z7619,Z3574,Z3574⟩⟩,⟨⟨(R Z984 u84 84),(R Z4852 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3860,Z7844,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3979 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z4884 u8 8),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1845,Z5716,Z1845,Z1845⟩,⟨(R u62 Z2754 62),Z6721,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4216 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,(R Z5165 u103 103),Z1317,Z1317⟩,⟨(R u120 Z2070 120),Z6032,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3000 60),Z6987,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4521 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1451 76),(R (R Z5286 u79 79) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2303 45),Z6260,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨Z714,(R (R Z4777 u8 8) u79 79),Z714,Z714⟩,⟨Z1659,(R Z5534 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R Z6532 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3645,Z7709,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4013 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1099 24),(R Z5072 u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z1873 45),Z5755,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2815 120),Z6807,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z276,Z4322,Z276,Z276⟩,⟨Z1353,(R (R Z5214 u79 79) u103 103),Z1353,Z1353⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨(R Z3048 u124 124),Z7099,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4568,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1495 93),Z5433,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,Z7540,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4814 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5566,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6570,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3725,(R Z7740 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4046 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,Z5106,Z1146,Z1146⟩,⟨Z1951,Z5856,Z1951,Z1951⟩,⟨(R u120 Z2880 120),(R Z6847 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z296,Z4378,Z296,Z296⟩,⟨Z1384,(R Z5236 u79 79),Z1384,Z1384⟩,⟨(R Z2188 u108 108),Z6136,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7221,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4631 u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1528 93),(R Z5465 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z6410,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,Z7583,Z3495,Z3495⟩⟩,⟨⟨(R Z931 u84 84),(R Z4837 u8 8),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1786,Z5608,Z1786,Z1786⟩,⟨Z2575,Z6614,Z2575,Z2575⟩,⟨Z3773,Z7784,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z5138,Z1200,Z1200⟩,⟨Z1984,Z5996,Z1984,Z1984⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z6882 u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4442,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1411,(R Z5259 u79 79),Z1411,Z1411⟩,⟨(R Z2238 u108 108),Z6198,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u120 Z3310 120),(R Z7291 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4757 u8 8),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1569 29),Z5509,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2470 80),(R Z6448 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3595,(R Z7629 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4859 u8 8),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u44 Z1823 44),Z5657,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2617 113),Z6674,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z4867 u8 8),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R (R Z2678 u84 84) u124 124),Z6684,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z172 76),Z4171,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5143,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2001,Z6010,Z2001,Z2001⟩,⟨(R u62 Z2963 62),Z6950,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z383,Z4452,Z383,Z383⟩,⟨(R u60 Z1417 60),(R Z5267 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2244 44),Z6214,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3320,Z7343,Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4762 u8 8),Z618,Z618⟩,⟨(R u93 Z1592 93),Z5520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u108 108),Z6502,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3618,Z7692,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3991 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z5058 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z5724,Z1854,Z1854⟩,⟨(R u120 Z2772 120),Z6734,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4227 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,Z5173,Z1329,Z1329⟩,⟨(R u120 Z2076 120),Z6050,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3016,Z7011,Z3016,Z3016⟩⟩,⟨⟨Z459,Z4527,Z459,Z459⟩,⟨(R u93 Z1484 93),(R Z5297 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6280,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩,⟨⟨(R Z747 u16 16),(R Z4800 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5542,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6546,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3672,(R Z7722 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4020 u8 8) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R Z5767 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,Z6815,Z2828,Z2828⟩⟩,⟨⟨Z285,Z4336,Z285,Z285⟩,⟨Z1358,(R Z5222 u79 79),Z1358,Z1358⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R u60 Z3056 60),Z7125,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4596,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),Z5443,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6382,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R Z7545 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4819 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5587,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3735,Z7754,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1155 24),Z5114,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6860,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z314,Z4388,Z314,Z314⟩,⟨Z1395,(R Z5241 u79 79),Z1395,Z1395⟩,⟨(R u44 Z2199 44),Z6150,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7245,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4654,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1552 u126 126),Z5474,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2386 45),Z6420,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3547,Z7591,Z3547,Z3547⟩⟩,⟨⟨(R u20 Z941 20),(R Z4842 u8 8),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R Z6626 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3817,Z7806,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z999 20),(R Z4871 u8 8),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1832 44),Z5693,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z180,(R Z4196 u79 79),Z180,Z180⟩,⟨(R u93 Z1286 93),Z5150,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6018,Z2041,Z2041⟩,⟨(R (R Z2993 u124 124) u126 126),Z6963,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z390 80),Z4493,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u20 Z1424 20),(R Z5271 u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6232 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3326,Z7356,Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4770 u8 8) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5524 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),Z6514,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3633,(R Z7696 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3998 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z5062 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R Z5731 u103 103),Z1863,Z1863⟩,⟨(R Z2785 u126 126),Z6793,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z255,(R Z4236 u79 79),Z255,Z255⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨Z2107,Z6062,Z2107,Z2107⟩,⟨Z3041,Z7029,Z3041,Z3041⟩⟩,⟨⟨Z477,Z4536,Z477,Z477⟩,⟨(R u93 Z1488 93),Z5420,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z7520,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4804 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6554,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3689,(R Z7729 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z5096,Z1138,Z1138⟩,⟨Z1936,Z5774,Z1936,Z1936⟩,⟨(R u120 Z2868 120),Z6833,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z289,Z4350,Z289,Z289⟩,⟨Z1368,(R Z5226 u79 79),Z1368,Z1368⟩,⟨Z2180,Z6118,Z2180,Z2180⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7162 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z503,Z4619,Z503,Z503⟩,⟨(R u29 Z1505 29),Z5455,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6392,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7558,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z894 20),(R Z4827 u8 8),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3758,Z7761,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R Z5119 u103 103),Z1187,Z1187⟩,⟨Z1971,Z5978,Z1971,Z1971⟩,⟨(R u49 Z2907 49),Z6870,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z320,Z4396,Z320,Z320⟩,⟨Z1403,(R Z5248 u79 79),Z1403,Z1403⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨Z3258,Z7259,Z3258,Z3258⟩⟩,⟨⟨(R Z564 u79 79),Z4690,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1556 29),(R Z5481 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6432,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3560,Z7608,Z3560,Z3560⟩⟩,⟨⟨Z981,(R Z4849 u8 8),Z981,Z981⟩,⟨Z1815,Z5633,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3830,Z7840,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1003 20),(R (R Z4878 u8 8) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1836 44),Z5710,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2731,(R Z6708 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z194,(R Z4207 u79 79),Z194,Z194⟩,⟨Z1304,Z5158,Z1304,Z1304⟩,⟨Z2067,(R Z6026 u64 64),Z2067,Z2067⟩,⟨(R Z2997 u126 126),Z6982,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z402 u88 88),Z4517,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1440,(R Z5279 u79 79),Z1440,Z1440⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6250,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3335,Z7390,Z3335,Z3335⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4774 u8 8) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1648 80),Z5531,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3641,(R Z7704 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4007 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5066 u79 79),Z1095,Z1095⟩,⟨(R Z1868 u108 108),Z5738,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2804,Z6801,Z2804,Z2804⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨Z1348,(R Z5211 u79 79),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6072,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,Z7087,Z3045,Z3045⟩⟩,⟨⟨(R Z485 u12 12),(R Z4560 u103 103),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1492 93),Z5425,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3420,Z7531,Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4808 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1735,(R Z5559 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3699,Z7735,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4029 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z5103,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,(R Z5822 u103 103),Z1945,Z1945⟩,⟨(R u120 Z2874 120),Z6840,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z293,Z4369,Z293,Z293⟩,⟨Z1380,(R Z5230 u79 79),Z1380,Z1380⟩,⟨(R Z2185 u108 108),Z6130,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7207,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,(R Z4626 u103 103),Z512,Z512⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5459,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2359 109),(R Z6400 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,Z7579,Z3467,Z3467⟩⟩,⟨⟨Z928,(R Z4831 u8 8),Z928,Z928⟩,⟨Z1770,Z5602,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6608,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3764,Z7773,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4160 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z5127,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z5990,Z1975,Z1975⟩,⟨(R u113 Z2934 113),Z6875,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z332,Z4418,Z332,Z332⟩,⟨Z1408,(R Z5253 u79 79),Z1408,Z1408⟩,⟨Z2235,Z6190,Z2235,Z2235⟩,⟨Z3263,Z7281,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4754 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1566 29),Z5493,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3575,Z7620,Z3575,Z3575⟩⟩,⟨⟨(R Z985 u84 84),(R Z4853 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1820 44),Z5654,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2614 113),Z6666,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3861,Z7846,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z4888 u8 8),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1847,(R Z5717 u103 103),Z1847,Z1847⟩,⟨(R Z2757 u56 56),Z6722,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4220 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1321,(R Z5166 u103 103),Z1321,Z1321⟩,⟨(R u120 Z2072 120),Z6034,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z3002 60),Z6989,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4523 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5287 u79 79) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6270,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,Z7496,Z3352,Z3352⟩⟩,⟨⟨Z722,(R (R Z4778 u8 8) u79 79),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5535,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6534,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3647,(R Z7711 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4015 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z5088,Z1105,Z1105⟩,⟨Z1894,Z5760,Z1894,Z1894⟩,⟨(R u120 Z2817 120),Z6808,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z277,Z4325,Z277,Z277⟩,⟨Z1354,(R Z5215 u79 79),Z1354,Z1354⟩,⟨(R u44 Z2150 44),Z6084,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3049 u124 124),Z7103,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z495,Z4572,Z495,Z495⟩,⟨(R u93 Z1496 93),Z5434,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6370,Z2329,Z2329⟩,⟨Z3428,Z7541,Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4815 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5567,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6572,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3726,Z7742,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4122 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R Z5107 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,Z5954,Z1956,Z1956⟩,⟨(R u120 Z2883 120),Z6848,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z297,Z4381,Z297,Z297⟩,⟨Z1385,(R Z5237 u79 79),Z1385,Z1385⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7238,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4632 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1529 93),Z5466,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2381 u126 126),Z6412,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3498,Z7585,Z3498,Z3498⟩⟩,⟨⟨(R Z932 u84 84),(R Z4838 u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1787,(R Z5609 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2578 49),Z6616,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3810,(R Z7786 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5139,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1987,Z5998,Z1987,Z1987⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6909,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4446,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1412,(R (R Z5260 u79 79) u103 103),Z1412,Z1412⟩,⟨(R Z2239 u108 108),Z6202,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7312,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4758 u8 8),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),Z6494,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3596,(R Z7631 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4860 u8 8) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨Z2628,Z6676,Z2628,Z2628⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R Z4868 u8 8) u103 103),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u44 Z1829 44),Z5675,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2682 49),(R Z6688 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z174,Z4186,Z174,Z174⟩,⟨(R u29 Z1255 29),Z5147,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨(R u62 Z2965 62),Z6951,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u80 Z384 80),Z4466,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u20 Z1418 20),(R Z5268 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6216,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3321,Z7347,Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4763 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z5521,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6504,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3619,Z7693,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3992 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1056 29),(R Z5059 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1856,(R Z5725 u103 103),Z1856,Z1856⟩,⟨(R u120 Z2773 120),Z6735,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4231 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5177,Z1330,Z1330⟩,⟨(R Z2078 u103 103),Z6052,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3018,Z7024,Z3018,Z3018⟩⟩,⟨⟨Z465,Z4530,Z465,Z465⟩,⟨(R u93 Z1485 93),(R Z5298 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6284,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3378,Z7516,Z3378,Z3378⟩⟩,⟨⟨(R Z748 u16 16),(R Z4801 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5543 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6548,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3675,Z7725,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4021 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,Z5093,Z1120,Z1120⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨Z2831,(R Z6817 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z286,(R Z4337 u103 103),Z286,Z286⟩,⟨Z1359,(R Z5223 u79 79),Z1359,Z1359⟩,⟨Z2170,(R Z6100 u64 64),Z2170,Z2170⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7127 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4600,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),(R Z5446 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6384,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3456,Z7552,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4820 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5588,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3739,Z7756,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),Z5116,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,Z5966,Z1967,Z1967⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6861,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z315,(R Z4392 u103 103),Z315,Z315⟩,⟨Z1396,(R Z5242 u79 79),Z1396,Z1396⟩,⟨Z2205,Z6154,Z2205,Z2205⟩,⟨(R Z3237 u61 61),Z7246,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u76 Z547 76),Z4656,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6426,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3551,(R Z7596 u64 64),Z3551,Z3551⟩⟩,⟨⟨Z962,(R Z4843 u8 8),Z962,Z962⟩,⟨(R Z1812 u103 103),Z5624,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6628 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3821,Z7810,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z4875 u8 8),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u44 Z1833 44),Z5701,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),Z6696,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4198 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1287 93),Z5151,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u56 56),Z6020,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6965,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z392,Z4496,Z392,Z392⟩,⟨(R u60 Z1426 60),(R Z5272 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2253 44),Z6238,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3327,Z7364,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4771 u8 8) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1638 80),Z5525,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2495 49),Z6516,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3635,Z7697,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,(R Z3999 u8 8),Z35,Z35⟩,⟨(R u93 Z1082 93),(R Z5063 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),Z5732,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z6795,Z2787,Z2787⟩⟩,⟨⟨Z256,(R Z4250 u79 79),Z256,Z256⟩,⟨Z1342,(R Z5208 u79 79),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z6064,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3042,Z7034,Z3042,Z3042⟩⟩,⟨⟨Z478,Z4550,Z478,Z478⟩,⟨(R u93 Z1489 93),Z5421,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6352,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,(R Z7521 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4805 u8 8) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1723,(R Z5551 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6556,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3690,Z7730,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4025 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z5097,Z1139,Z1139⟩,⟨Z1937,Z5810,Z1937,Z1937⟩,⟨(R u120 Z2869 120),Z6834,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z290,Z4351,Z290,Z290⟩,⟨Z1369,(R (R Z5227 u79 79) u103 103),Z1369,Z1369⟩,⟨Z2182,Z6120,Z2182,Z2182⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7165,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z504,(R Z4621 u103 103),Z504,Z504⟩,⟨(R u29 Z1506 29),(R Z5456 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6394,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3463,Z7559,Z3463,Z3463⟩⟩,⟨⟨Z908,(R Z4828 u8 8),Z908,Z908⟩,⟨Z1762,Z5599,Z1762,Z1762⟩,⟨(R u113 Z2553 113),(R Z6598 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3759,(R Z7767 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5120,Z1193,Z1193⟩,⟨Z1972,Z5980,Z1972,Z1972⟩,⟨(R u113 Z2921 113),Z6871,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4402,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1404,(R (R Z5250 u79 79) u103 103),Z1404,Z1404⟩,⟨Z2231,(R Z6168 u64 64),Z2231,Z2231⟩,⟨Z3259,Z7266,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4708,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5482 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z6434,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3564,(R Z7611 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z982,(R Z4850 u8 8),Z982,Z982⟩,⟨(R Z1817 u103 103),Z5638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z6660,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3854,(R Z7841 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1004 20),(R (R Z4882 u8 8) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨Z2734,(R Z6712 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R Z4210 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u120 Z2068 120),(R Z6028 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6984,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z406,Z4518,Z406,Z406⟩,⟨(R u76 Z1442 76),(R Z5280 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6252,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3337,Z7490,Z3337,Z3337⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4775 u8 8) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u80 Z1651 80),Z5532,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2506 113),Z6528,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3642,Z7706,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4008 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),(R Z5067 u79 79),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1869 u108 108),Z5746,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2807,Z6803,Z2807,Z2807⟩⟩,⟨⟨(R Z270 u8 8),Z4318,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1349,(R Z5212 u79 79),Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6078,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3046 u124 124),Z7091,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4564,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6364,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,Z7533,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R Z827 u79 79) 80),(R Z4812 u8 8),(R u80 (R Z827 u79 79) 80),(R u80 (R Z827 u79 79) 80)⟩,⟨Z1736,(R Z5560 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R Z6566 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3703,Z7736,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,(R Z4031 u8 8),Z88,Z88⟩,⟨(R Z1144 u88 88),Z5104,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,(R Z5823 u103 103),Z1946,Z1946⟩,⟨(R u120 Z2877 120),Z6842,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z294,Z4374,Z294,Z294⟩,⟨Z1382,(R Z5234 u79 79),Z1382,Z1382⟩,⟨(R Z2186 u108 108),Z6132,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7209,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z524,(R Z4627 u103 103),Z524,Z524⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5463,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2360 109),Z6406,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7580,Z3488,Z3488⟩⟩,⟨⟨Z929,(R Z4832 u8 8),Z929,Z929⟩,⟨Z1782,Z5603,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z6610,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3765,(R Z7775 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),(R Z5130 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,Z5992,Z1976,Z1976⟩,⟨Z2942,Z6876,Z2942,Z2942⟩⟩,⟨⟨(R Z347 u79 79),Z4425,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1409,(R Z5257 u79 79),Z1409,Z1409⟩,⟨(R Z2236 u108 108),Z6192,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u120 Z3298 120),(R Z7282 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4755 u8 8),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1567 29),Z5494,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3589,(R Z7622 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z986 u84 84),(R Z4854 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,(R Z5655 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3866,(R Z7848 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3982 u8 8) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z4889 u8 8),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1848,Z5718,Z1848,Z1848⟩,⟨(R u120 Z2763 120),Z6725,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4223 u79 79) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R Z5167 u103 103),Z1322,Z1322⟩,⟨(R u120 Z2073 120),Z6036,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3005 60),(R Z6991 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4524 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1473 29),(R (R Z5291 u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6272,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,Z7498,Z3353,Z3353⟩⟩,⟨⟨Z741,(R (R Z4779 u8 8) u79 79),Z741,Z741⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,Z7718,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),Z5089,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),(R Z5761 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2818 120),Z6810,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z281,Z4326,Z281,Z281⟩,⟨Z1355,(R Z5216 u79 79),Z1355,Z1355⟩,⟨(R u44 Z2151 44),Z6086,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3050 u124 124),(R Z7106 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4590 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1497 93),(R Z5435 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6372,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,Z7542,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4816 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,Z5571,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6578,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3729,Z7743,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4123 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,Z5108,Z1148,Z1148⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6850,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z298,Z4382,Z298,Z298⟩,⟨Z1388,(R Z5238 u79 79),Z1388,Z1388⟩,⟨(R u44 Z2193 44),Z6140,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7240,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4648 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),Z5467,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6414,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,Z7586,Z3503,Z3503⟩⟩,⟨⟨(R Z933 u84 84),(R Z4839 u8 8),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1788,Z5610,Z1788,Z1788⟩,⟨(R u49 Z2586 49),Z6618,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3811,Z7789,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,⟨(R u24 Z1203 24),(R Z5140 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1993,Z6000,Z1993,Z1993⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6911,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4449,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1413,(R Z5261 u79 79),Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6204,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z605 76),(R Z4759 u8 8),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1581 93),Z5514,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z6496,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3613,Z7688,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z992 20),(R Z4861 u8 8),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,Z5662,Z1825,Z1825⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6678,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31814 ok31814)
