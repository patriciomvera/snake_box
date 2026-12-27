import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s39650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13724904574675183108148) (lf 7969885229540465754124) (lf 57349)) (node (lf 1302683) (lf 89620801486878) (lf 891813889879621688) (lf 1302683)) (node (lf 9076653869361651925142) (lf 7379472335485979164702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 891797947497889800) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 13355901063) (lf 3449251) (lf 127553416003606) (lf 13355901063)) (node (lf 92919941079177) (lf 11677319203) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592311) (lf 819754099502661684) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 114359612391446) (lf 1810645) (lf 1810645))) (node (node (lf 25840603750407) (lf 3424567) (lf 135252279214136) (lf 25840603750407)) (node (lf 1433647) (lf 684626313297985552) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 8265006130714777223212) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 107762542444612) (lf 15906709733) (lf 15906709733))) (node (node (lf 810731505810817156) (lf 3162479) (lf 8781442903887011250214) (lf 810731505810817156)) (node (lf 7084346957107568115856) (lf 783718704340123672) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1071978771065159822) (lf 864791189114060854) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13429720636300764741676) (lf 7305703361494888349704) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597575) (lf 16443416757) (lf 96766553096206) (lf 1597575)) (node (lf 999903581552459926) (lf 107215269986368) (lf 972891881875374148) (lf 999903581552459926)) (node (lf 106115288719529) (lf 8855247890182446678046) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792317210438467608) (lf 792710508485935116) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 92919001325703) (lf 3375377) (lf 882787998927192086) (lf 92919001325703)) (node (lf 128104984289417) (lf 900827140743299136) (lf 128104984289417) (lf 128104984289417)) (node (lf 11806208975238779568176) (lf 963875884648546368) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585337444088922204) (lf 15838961772) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 10671480967) (lf 3178821) (lf 13288603718) (lf 10671480967)) (node (lf 105015240155279) (lf 92368641032208) (lf 105015240155279) (lf 105015240155279)) (node (lf 110514274869385) (lf 123156845821996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 118757658722392) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 3342711) (lf 9002983976757023670310) (lf 84023517546404981246148614)) (node (lf 31339638579221) (lf 6715398552731947221016) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 7822320312737077985344) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 9002893888271801679880) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630683653) (lf 16577667257) (lf 9076770939857856561166) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 783720904101576748) (lf 1044949476047650886) (lf 88255274414894044026257412)) (node (lf 7084382990303170461848) (lf 7896107270340352737310) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101272217) (lf 738675560569667598) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793767399556) (lf 3522845) (lf 1071939183277096982) (lf 7379454317793767399556)) (node (lf 11745452171) (lf 13422362659) (lf 11745452171) (lf 11745452171)) (node (lf 614467) (lf 1008923975550238806) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1098968479434702884) (lf 876647) (lf 876647))) (node (node (lf 114910844559503) (lf 3539277) (lf 135255768875116) (lf 114910844559503)) (node (lf 62125695688749) (lf 783705505100316688) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668906121) (lf 8855337970971087274030) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 6789068426640514777096) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900690) (lf 878296495001272336) (lf 8560172052492199690288) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 864774696439644184) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 954873077803089992) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084153393) (lf 1071931486695702536) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 2617319431) (lf 16376496316) (lf 135249863294996) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 13087637548) (lf 1071984268622545000) (lf 10847144907794593103878)) (node (lf 1466523) (lf 810742502201393196) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 792718756500865044) (lf 1827027) (lf 1827027))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 13960003622) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 14362001475) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 954873085387358340) (lf 7379508371979579588652) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990891) (lf 891809493645049904) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 3490145) (lf 7969876235535350530084) (lf 1220629)) (node (lf 106114751783081) (lf 8855337954478412857360) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939107644646129676) (lf 864790089602433076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145129) (lf 13959757832) (lf 16175145129) (lf 16175145129))) (node (node (lf 84122774184073) (lf 783715955561054232) (lf 8781623053369664536624) (lf 84122774184073)) (node (lf 34638307581975) (lf 8855401009271242670104) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 123159530176596) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367650955440) (lf 129751768203276) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 548871) (lf 16443662549) (lf 1062963870664851468) (lf 548871)) (node (lf 156136825323532) (lf 1080971123556745246) (lf 114361558368312) (lf 156136825323532)) (node (lf 1515577) (lf 8855211861385427648542) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1098963530357309448) (lf 1777753) (lf 1777753))) (node (node (lf 13745036271623) (lf 3178761) (lf 8707601875600417259542) (lf 13745036271623)) (node (lf 128104984289447) (lf 878301994975412276) (lf 128104984289447) (lf 128104984289447)) (node (lf 4228309023) (lf 1008905283852566580) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1098963531296833558) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387275) (lf 3359035) (lf 118760409858116) (lf 96216999387275)) (node (lf 61026184060967) (lf 756691608480759824) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 8855337969871575646252) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1071965573368102982) (lf 16443613413) (lf 16443613413))) (node (node (lf 954862087049461892) (lf 3457393) (lf 936856485773213734) (lf 954862087049461892)) (node (lf 8855301943827363070096) (lf 900812294651969560) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16174948553) (lf 7896107283534492270646) (lf 16174948553) (lf 16174948553)) (node (lf 16175177957) (lf 792708309798223880) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1335443) (lf 16577880279) (lf 118756785979406) (lf 1335443)) (node (lf 319523) (lf 11275624524) (lf 1098992671441977412) (lf 319523)) (node (lf 12416639145) (lf 819741998700740638) (lf 12416639145) (lf 12416639145)) (node (lf 119311441764505) (lf 114359612309516) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 92918464454789) (lf 3178773) (lf 1062963871335940118) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 954870336271843392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11806492703664571351088) (lf 954873083440300104) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 123709890961617) (lf 16509788278) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1187857) (lf 3293509) (lf 15973613678) (lf 1187857)) (node (lf 105015105872015) (lf 6420241635954756255760) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906183) (lf 8855247898978539700270) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 1108013062084804712) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985504407) (lf 3416479) (lf 1062940780115361830) (lf 100615985504407)) (node (lf 31339638464533) (lf 95667712540696) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 954868679756578880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 9002902895471056437256) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074084997) (lf 15638143161) (lf 82473304375316) (lf 11074084997)) (node (lf 125906229469349) (lf 864785697394393132) (lf 9002983994349209714758) (lf 125906229469349)) (node (lf 516139) (lf 954849988058906654) (lf 516139) (lf 516139)) (node (lf 761931) (lf 882790748645785614) (lf 761931) (lf 761931))) (node (node (lf 13624254603) (lf 3473695) (lf 101166076067876) (lf 13624254603)) (node (lf 26941055131685) (lf 131954482479180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 15033761888) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 792724804284579878) (lf 942187) (lf 942187))) (node (node (lf 114910844559497) (lf 3359063) (lf 135256305746036) (lf 114910844559497)) (node (lf 35737416605713) (lf 7379508356586416799760) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262138234951729288) (lf 7896161322331974303790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059760200) (lf 8559955857719852957704) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1253401) (lf 878307490117713936) (lf 882802292578353200) (lf 1253401)) (node (lf 134702322458773) (lf 105563317338136) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 117661166649416) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 936830095748923404) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4764852231) (lf 70926084087873) (lf 972891878654148628) (lf 4764852231)) (node (lf 96218610196615) (lf 900815587817930787) (lf 129756331769964) (lf 96218610196615)) (node (lf 4362575917) (lf 954857690277511212) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 114359612375060) (lf 1728667) (lf 1728667))) (node (node (lf 79174300680324) (lf 3391789) (lf 11141120038) (lf 79174300680324)) (node (lf 103915728511141) (lf 15033172035) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 8855247897879028072492) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1071953478740197424) (lf 1990819) (lf 1990819))) (node (node (lf 5704458261) (lf 3195235) (lf 7969885242734605287460) (lf 5704458261)) (node (lf 132504104607919) (lf 116557896908816) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966988999) (lf 8855337974269622157364) (lf 14966988999) (lf 14966988999)) (node (lf 1925227) (lf 130851011411976) (lf 1925227) (lf 1925227))) (node (node (lf 119307280507017) (lf 900809545872900120) (lf 1098975074692530224) (lf 119307280507017)) (node (lf 93696104730989123407855638) (lf 774711505488019486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 131956428636256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395719213236274) (lf 9396289548) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1106053) (lf 2007269) (lf 972854493916626956) (lf 1106053)) (node (lf 1302559) (lf 94569275613228) (lf 8781713129760258621496) (lf 1302559)) (node (lf 35737953542169) (lf 8264925058224903012382) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 698139315498287116) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760533807327459983364) (lf 3293449) (lf 8707655918795945803798) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 12080021539) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575583) (lf 900819992307105846) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 11812429872) (lf 1827031) (lf 1827031))) (node (node (lf 9731956871) (lf 3522875) (lf 135253084520516) (lf 9731956871)) (node (lf 61027123585063) (lf 7379409277394614468624) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259986953) (lf 1008900880974053420) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 118761215713368) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238247673875) (lf 3195253) (lf 882796795020214310) (lf 30238247673875)) (node (lf 12282405043) (lf 1080956279747117080) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 1080963973643862070) (lf 16174948497) (lf 16174948497)) (node (lf 1080994218402152620) (lf 7969822176946659196936) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 872488965) (lf 16577650871) (lf 135249460641806) (lf 872488965)) (node (lf 1466531) (lf 123156577935456) (lf 9002983993249698086980) (lf 1466531)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 119311441666201) (lf 1071941932861472780) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110511187435657) (lf 3211543) (lf 114359276666902) (lf 110511187435657)) (node (lf 1400875) (lf 1080971125838446656) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 13423149128) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 792723704772952100) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26939175837705) (lf 3227975) (lf 127557845188696) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 7379472327789397770256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 8855256906177794457646) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 134150821511284) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782161559) (lf 3244417) (lf 936849889374437424) (lf 118209782161559)) (node (lf 93089501971846011145191444) (lf 7896017195049270280216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 12885524544) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202605) (lf 1098992667415445512) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 13221601413) (lf 1108019664322756792) (lf 96766955749396) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 107213927055404) (lf 1071965571556163654) (lf 6641602578041397330052)) (node (lf 1564861) (lf 8855392005370522796062) (lf 1564861) (lf 1564861)) (node (lf 1007711) (lf 1044920335231418382) (lf 1007711) (lf 1007711))) (node (node (lf 3020005387) (lf 3227941) (lf 118758262374436) (lf 3020005387)) (node (lf 26941055082509) (lf 1597516) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412128261) (lf 7379481350381815316524) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 114360350629926) (lf 1925349) (lf 1925349))) (node (node (lf 936845489248256136) (lf 3277145) (lf 8707610890496253411364) (lf 936845489248256136)) (node (lf 11215908654132681342992) (lf 7084369458605781860368) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1925323) (lf 8855446057362144362542) (lf 1925323) (lf 1925323)) (node (lf 132506789404873) (lf 936831194992132104) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 31337759301641) (lf 954852740864573456) (lf 891809491833110576) (lf 31337759301641)) (node (lf 9002839869819446395028) (lf 109961363914776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1008922871206674508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 91268860657676) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 1098959681529741332) (lf 9597689991)) (node (lf 127005875364007) (lf 95662612267043) (lf 8781713147352444665944) (lf 127005875364007)) (node (lf 499757) (lf 11544100908) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 85222084313108) (lf 6510321749) (lf 6510321749))) (node (node (lf 94567664820356) (lf 3408175) (lf 13960085552) (lf 94567664820356)) (node (lf 130304007577741) (lf 16107724912) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736542807803314182) (lf 7896026213243641315372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 972878684984377400) (lf 7852597349) (lf 7852597349))) (node (node (lf 5704687637) (lf 3228009) (lf 8707836070477622345764) (lf 5704687637)) (node (lf 132503030833321) (lf 756691609017630744) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966988943) (lf 12080218164) (lf 14966988943) (lf 14966988943)) (node (lf 15906726059) (lf 7231862342004387381256) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007061) (lf 10201096216) (lf 8560172056890246201400) (lf 119309428007061)) (node (lf 101717107859607) (lf 900812295054622750) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 698136016694919176) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 7231916387398939181068) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597573) (lf 16443547829) (lf 82472901722126) (lf 1597573)) (node (lf 1288081174635470862) (lf 98967322124340) (lf 7969885260326791331908) (lf 1288081174635470862)) (node (lf 106115288719541) (lf 7379508364282998194206) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 9396248588) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9740205143287027277828) (lf 3293453) (lf 8707691947592964833302) (lf 9740205143287027277828)) (node (lf 128105521160357) (lf 864791188308672547) (lf 128105521160357) (lf 128105521160357)) (node (lf 864796144030826654) (lf 1080963977402253366) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 70925010329689) (lf 13288824902) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 96217938911371) (lf 3473729) (lf 127556637229126) (lf 96217938911371)) (node (lf 97318524510351) (lf 774711504548495376) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745161) (lf 116559775957036) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 135253890130038) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447000599) (lf 3228023) (lf 1098992669428711462) (lf 47832447000599)) (node (lf 16308953267) (lf 7895981166252251250712) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898621072) (lf 117659958689846) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1648379043718709294) (lf 828737106817253384) (lf 1648379043718709294) (lf 1648379043718709294)))) (node (node (node (lf 1409392645) (lf 16577896665) (lf 792711608333107214) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 1376419) (lf 9003083072441500418116) (lf 10773132750418740527108)) (node (lf 106115288604825) (lf 8265006123018195828766) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368585) (lf 698139315632504846) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 972859991474765846) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 109964249628744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115490054320) (lf 963886879764824148) (lf 106115490054320) (lf 106115490054320)) (node (lf 876645) (lf 972867689868099620) (lf 876645) (lf 876645))) (node (node (lf 79724190736521) (lf 3391821) (lf 130857453863016) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 94567664025616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 7896071250339426730030) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 78074452492296) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532423) (lf 92369916657680) (lf 828759097049808944) (lf 118208171532423)) (node (lf 101716973740181) (lf 8264961083723387158552) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 117660629778496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084202545) (lf 972852294893371400) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 7231862348606289805445) (lf 1007723) (lf 13959856148) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 1080958479508570156) (lf 1071975472529522776) (lf 8412526040113556504708)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 10403086356) (lf 1827037) (lf 1827037))) (node (node (lf 42334217707533) (lf 3162407) (lf 11006902308) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 14228414548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125908377215173) (lf 8264925065921484406828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1098969578946330662) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 3318163) (lf 8707655926492527198244) (lf 14161191059)) (node (lf 97318524526761) (lf 864770298393133072) (lf 97318524526761) (lf 97318524526761)) (node (lf 12249124504285601153092) (lf 7379517383576880857140) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638241481) (lf 96766150443016) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945329673) (lf 10939924496) (lf 1071971072335527984) (lf 48929945329673)) (node (lf 31339772796951) (lf 7896161310237346398232) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834291348) (lf 15033172044) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587536) (lf 108861046964236) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 101165136543766) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 1008901984982138926) (lf 9076870059731589120088) (lf 8486322021408760414342)) (node (lf 12685058221) (lf 954858789789138990) (lf 12685058221) (lf 12685058221)) (node (lf 761941) (lf 747682760361295894) (lf 761941) (lf 761941))) (node (node (lf 17043571204103) (lf 3391797) (lf 107764488110136) (lf 17043571204103)) (node (lf 8707655931444491223180) (lf 6420151563962208682000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512007) (lf 7379562415175108132908) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 972885282054144068) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283283) (lf 3195245) (lf 1062939680603734052) (lf 117110136283283)) (node (lf 106114751733905) (lf 8264852997332330070040) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040648847) (lf 117659824472116) (lf 16040648847) (lf 16040648847)) (node (lf 59930564993069) (lf 8781388844198808289288) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 972878684850667668) (lf 783715955963707422) (lf 936857586492817464) (lf 972878684850667668)) (node (lf 105015642742935) (lf 6420241643651337650206) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 738675560167014408) (lf 135804116164759) (lf 135804116164759)) (node (lf 64329148440629) (lf 7305793435686459179020) (lf 64329148440629) (lf 64329148440629)))))) (node (node (node (node (node (lf 90117) (lf 13724904574675183108148) (lf 891789700623810572) (lf 90117)) (node (lf 1269907) (lf 954852741804097566) (lf 972891881070067768) (lf 1269907)) (node (lf 9076626847213796245654) (lf 774706002426953758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 114359612276744) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13356032135) (lf 3482023) (lf 135249997512726) (lf 13356032135)) (node (lf 128104447402149) (lf 11678277678) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592303) (lf 864790095776448564) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 972862741730230294) (lf 1826911) (lf 1826911))) (node (node (lf 81604190059559036492267526) (lf 3178809) (lf 12349079608) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 7822104113566684741648) (lf 26941189349415) (lf 26941189349415)) (node (lf 8486466154191170060422) (lf 8855301941074556616748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 114362498113606) (lf 16443580645) (lf 16443580645))) (node (node (lf 954846693886673028) (lf 3244399) (lf 792724802472640550) (lf 954846693886673028)) (node (lf 8855234388183685070992) (lf 810740302104395800) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1071978771065127054) (lf 7822284278442500816950) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175177963) (lf 936845488643506184) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 1204363) (lf 2023543) (lf 107761669537806) (lf 1204363)) (node (lf 999903581552459918) (lf 109962438402120) (lf 1044949475913433156) (lf 999903581552459918)) (node (lf 106115288719513) (lf 98966650126366) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509781) (lf 828747552983023628) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110511187370119) (lf 3408145) (lf 891795198181949462) (lf 110511187370119)) (node (lf 128105521160329) (lf 105564055633984) (lf 128105521160329) (lf 128105521160329)) (node (lf 11806492703664705601592) (lf 1008911880922333248) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585337444088922200) (lf 15973179502) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 11745222791) (lf 3195205) (lf 14497218648) (lf 11745222791)) (node (lf 131404458762415) (lf 963862688898400272) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013063) (lf 131952938975276) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 118755846742104) (lf 7449927719) (lf 7449927719))) (node (node (lf 87421443301523) (lf 3449251) (lf 972868787567788070) (lf 87421443301523)) (node (lf 29140480991253) (lf 7379481339386699038744) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 7896107289032050409536) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 882780302345797640) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630814725) (lf 16443580633) (lf 972855593428254734) (lf 4630814725)) (node (lf 99517413531813) (lf 783720897659125804) (lf 1062963874557165638) (lf 99517413531813)) (node (lf 516157) (lf 8265042151815214858270) (lf 516157) (lf 516157)) (node (lf 14564270233) (lf 747682759824424974) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 3359007) (lf 1098960781041369110) (lf 1138699)) (node (lf 15772016811) (lf 13422362691) (lf 15772016811) (lf 15772016811)) (node (lf 680003) (lf 1080981569588297814) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1098968477287219236) (lf 942183) (lf 942183))) (node (node (lf 97316510998665) (lf 3391829) (lf 15838740588) (lf 97316510998665)) (node (lf 35737416622097) (lf 7895990169053459496976) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262142083443769540) (lf 109962840309806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 7231790284410349322248) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026202252887867526) (lf 783715955024183312) (lf 8707746005082144538672) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 7822284261949826400280) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237829) (lf 1080973869248512072) (lf 121510599237829) (lf 121510599237829)) (node (lf 13577380161132323242032) (lf 1098953084459974664) (lf 13577380161132323242032) (lf 13577380161132323242032)))) (node (node (node (lf 4764803079) (lf 16376365244) (lf 9933160468) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 810743601377476654) (lf 127557308514408) (lf 10847144912192639614982)) (node (lf 1400987) (lf 864785697729937452) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 828747553519894548) (lf 1827019) (lf 1827019))) (node (node (lf 95117487743115) (lf 3326247) (lf 118758396592166) (lf 95117487743115)) (node (lf 97318390292645) (lf 14362894422) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026930679425286276) (lf 810742496027377708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 114361021718576) (lf 1925315) (lf 1925315))) (node (node (lf 3556941843) (lf 3514795) (lf 8707745998485074772004) (lf 3556941843)) (node (lf 97318524493969) (lf 109960827043856) (lf 97318524493969) (lf 97318524493969)) (node (lf 12249124504285601103884) (lf 8855301945472603127860) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132506789159081) (lf 118756383326216) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 101715094462613) (lf 810737553325326360) (lf 9002983982254581809200) (lf 101715094462613)) (node (lf 65424633159703) (lf 117657945423896) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 131955623329876) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085497268139327664) (lf 130851279847436) (lf 1085497268139327664) (lf 1085497268139327664))))) (node (node (node (node (lf 286739) (lf 16443662517) (lf 1071971069919608844) (lf 286739)) (node (lf 156136825651220) (lf 10940039198) (lf 8707836081472738623544) (lf 156136825651220)) (node (lf 35737953558581) (lf 94568603549726) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 1107970729612066824) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 40133315338247) (lf 3211529) (lf 738672810851074070) (lf 40133315338247)) (node (lf 101716168335497) (lf 864790095440904244) (lf 101716168335497) (lf 101716168335497)) (node (lf 4228243487) (lf 1080962877890625588) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 85222218530838) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731956875) (lf 3391803) (lf 127556503011396) (lf 9731956875)) (node (lf 61026184060943) (lf 6346391609265000529936) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 109962706092076) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1098987171132375110) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087250813060) (lf 3482023) (lf 7969876236634862157862) (lf 954862087250813060)) (node (lf 1466419) (lf 954855490180513816) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 8855337975369133785142) (lf 14027399313) (lf 14027399313)) (node (lf 132507057823917) (lf 7231952413996934955016) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1597587) (lf 16577880247) (lf 127552879132686) (lf 1597587)) (node (lf 1351843) (lf 13087604812) (lf 114362363674692) (lf 1351843)) (node (lf 12416639129) (lf 7822239229252087496734) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 972862741059141644) (lf 15101272279) (lf 15101272279))) (node (node (lf 110511187370117) (lf 3195157) (lf 1071971070590697494) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 1008911880586788928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691389105) (lf 963880282695057480) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 1269888) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9346855575561) (lf 3342661) (lf 16376266868) (lf 9346855575561)) (node (lf 131403384938639) (lf 6641602564839673528336) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502125705) (lf 98967723868206) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 1099009161364930670) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171548823) (lf 3383707) (lf 1071947979370119206) (lf 118208171548823)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 963875879145537600) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 891787501600555016) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 13221568645) (lf 135256306680024) (lf 936831195797438484) (lf 13221568645)) (node (lf 99517413499013) (lf 878307491996762156) (lf 972886379753832518) (lf 99517413499013)) (node (lf 1007679) (lf 963857187447865374) (lf 1007679) (lf 1007679)) (node (lf 1007709) (lf 891797947900542990) (lf 1007709) (lf 1007709))) (node (node (lf 11476787339) (lf 3522847) (lf 107763145932836) (lf 11476787339)) (node (lf 26941055131661) (lf 622627) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 16107503728) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 828753601303609382) (lf 942147) (lf 942147))) (node (node (lf 792713258540826760) (lf 3408215) (lf 16375611508) (lf 792713258540826760)) (node (lf 62126769446957) (lf 810727102864588816) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560262142083443769480) (lf 116559910174766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551800392) (lf 9002677715489687502856) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 13745439023113) (lf 900809545336029200) (lf 7969885249331675054128) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 7822320290746845429784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 123158724870216) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 7969660049559096819724) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617434119) (lf 211114890494048) (lf 114359142449172) (lf 2617434119)) (node (lf 127005338443943) (lf 900815593925050414) (lf 134154378281076) (lf 127005338443943)) (node (lf 532541) (lf 963864889532268588) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 972862741596012564) (lf 1663131) (lf 1663131))) (node (node (lf 774698310208405636) (lf 3457325) (lf 101166881374256) (lf 774698310208405636)) (node (lf 97318390243469) (lf 15033983072) (lf 97318390243469) (lf 97318390243469)) (node (lf 47833655336967) (lf 98967589650476) (lf 47833655336967) (lf 47833655336967)) (node (lf 8929278100447367282850) (lf 882806692436803640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801155093) (lf 3309923) (lf 8707755005684329529380) (lf 46732801155093)) (node (lf 132503030849681) (lf 117657408552976) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040730823) (lf 109963242962996) (lf 16040730823) (lf 16040730823)) (node (lf 7449976939) (lf 134149546344456) (lf 7449976939) (lf 7449976939))) (node (node (lf 119309428007063) (lf 954852741401444376) (lf 7305793459875714990136) (lf 119309428007063)) (node (lf 101717107957927) (lf 783718704742776862) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 85221278965768) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 936838891842076684) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1138821) (lf 2007253) (lf 8781713105571002810380) (lf 1138821)) (node (lf 1288063580368977934) (lf 107213927809068) (lf 1062950675720011832) (lf 1288063580368977934)) (node (lf 1405154423445291032) (lf 8855220868584682405918) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348761) (lf 666609718919331852) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9740205138888510980100) (lf 3326217) (lf 9002803823975835500566) (lf 9740205138888510980100)) (node (lf 97318121808009) (lf 12080930868) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819292335) (lf 100066833039414) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 11812167728) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938927759) (lf 3350935) (lf 13154385988) (lf 96217938927759)) (node (lf 61026049777679) (lf 711647911062257680) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745221) (lf 1080958476085723180) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 127557308735592) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 3277173) (lf 891803994274971686) (lf 30238650343447)) (node (lf 12148170899) (lf 11275534360) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 12214435894) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409359877) (lf 135805189939383) (lf 9530507278) (lf 1409359877)) (node (lf 1351717) (lf 131952670957680) (lf 972885280242204740) (lf 1351717)) (node (lf 101716973658265) (lf 864777994974527518) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564384921) (lf 1098963530625744908) (lf 14564384921) (lf 14564384921))) (node (node (lf 110512261177481) (lf 3326231) (lf 8707836062781040951318) (lf 110512261177481)) (node (lf 3154485291) (lf 12886237248) (lf 3154485291) (lf 3154485291)) (node (lf 106115624304824) (lf 116559507521612) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958062288) (lf 828752501791981604) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1224988445433233416) (lf 3260743) (lf 130856380121176) (lf 1224988445433233416)) (node (lf 8781442908838841073806) (lf 774698305845559312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 100067235512366) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 135250333139062) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488019) (lf 3342721) (lf 7969822198936891752496) (lf 100615985488019)) (node (lf 93091568025198314593337380) (lf 8264952076524132401176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 7896161332227578953792) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 114358337142792) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 11074183301) (lf 135255501242552) (lf 101165002326036) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 954857684640038947) (lf 1098987169320435782) (lf 8412526040113757855906)) (node (lf 1548467) (lf 116558836432926) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1071941932995690510) (lf 680011) (lf 680011))) (node (node (lf 5167489035) (lf 3260709) (lf 127554355527716) (lf 5167489035)) (node (lf 59926672416805) (lf 963886879429279828) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 783720898263105580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 972868789379727398) (lf 1990885) (lf 1990885))) (node (node (lf 936845489248239752) (lf 3293529) (lf 7231916400593078714404) (lf 936845489248239752)) (node (lf 11216124826914795126800) (lf 819734302119346192) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1663115) (lf 123156980039726) (lf 1663115) (lf 1663115)) (node (lf 15638257865) (lf 675614719486377992) (lf 15638257865) (lf 15638257865))) (node (node (lf 48929945346057) (lf 1080953530431176720) (lf 972891880533196848) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 954846689524023320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 14227767372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 96766418878476) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 90170020102166) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 95668450983982) (lf 9003074076237361938520) (lf 6715398561535624495238)) (node (lf 12953559221) (lf 819750800967778350) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 10403102742) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3178801) (lf 118759067680816) (lf 1171471)) (node (lf 130303739076749) (lf 5829855753602429288464) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 8264961094718503436332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1071957876786708536) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840614172431630340) (lf 3260777) (lf 8781623046772594769956) (lf 83418980840614172431630340)) (node (lf 106114751766673) (lf 6641539518842936737816) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730767) (lf 8265096207105371308084) (lf 16040730767) (lf 16040730767)) (node (lf 16040943819) (lf 7305649318299359805448) (lf 16040943819) (lf 16040943819))) (node (node (lf 119309428007049) (lf 13087473688) (lf 8707746009480191049784) (lf 119309428007049)) (node (lf 135802102669479) (lf 1008898686111711262) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 698139315229851656) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 936845488911941644) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1138823) (lf 16443416757) (lf 675618018021261326) (lf 1138823)) (node (lf 105014031999119) (lf 100066832859171) (lf 8707755023276515573828) (lf 105014031999119)) (node (lf 101717107974313) (lf 810734799445983262) (lf 101717107974313) (lf 101717107974313)) (node (lf 48933972287513) (lf 738675560435449868) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 84122371432583) (lf 3162383) (lf 828744803398647830) (lf 84122371432583)) (node (lf 128104447385737) (lf 12215148598) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581121) (lf 12215189558) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695256) (lf 1704091) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 10671480971) (lf 3506497) (lf 129755660517446) (lf 10671480971)) (node (lf 105015240155303) (lf 783718703803252752) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614661) (lf 8855401020266358947884) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 13959913600) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238650327059) (lf 3252619) (lf 114360350408742) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 8264916047727113371672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 1648379043718676526) (lf 936856483759947784) (lf 1648379043718676526) (lf 1648379043718676526)))) (node (node (node (lf 2483134469) (lf 16577896633) (lf 7969822180245194080270) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 1376323) (lf 1071964472044535876) (lf 10773348927599370608674)) (node (lf 12953526441) (lf 8855301933377975222302) (lf 12953526441) (lf 12953526441)) (node (lf 119311307448473) (lf 698140415144149006) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 7379454313395251101828) (lf 3440925) (lf 8781713111068560949270) (lf 7379454313395251101828)) (node (lf 11745468587) (lf 954873083104755784) (lf 11745468587) (lf 11745468587)) (node (lf 1597507) (lf 1008922876038611028) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 972867687720615972) (lf 942181) (lf 942181))) (node (node (lf 114908697059469) (lf 3440973) (lf 134155988795496) (lf 114908697059469)) (node (lf 1450033) (lf 6715398548333900709904) (lf 1450033) (lf 1450033)) (node (lf 128107668971721) (lf 8265006131814288850990) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 639585922467348488) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 107213659176976) (lf 7305793455477668479024) (lf 118209782210711)) (node (lf 134702322573477) (lf 8855256894083166552088) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 8855446067257749012544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084186217) (lf 9003074032256896827400) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1105927) (lf 16443613373) (lf 118757188632596) (lf 1105927)) (node (lf 1368103) (lf 1080971124496269356) (lf 1098997070293794904) (lf 1368103)) (node (lf 1564843) (lf 123155906297886) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 9933119508) (lf 1810643) (lf 1810643))) (node (node (lf 3020005381) (lf 3211559) (lf 101166210285606) (lf 3020005381)) (node (lf 90673421238059478307651620) (lf 14227767363) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111478853765) (lf 8855220876281263800364) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1107976778201088038) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 3375457) (lf 792723702961012772) (lf 12013723795)) (node (lf 106114751783085) (lf 8855301925681393827856) (lf 106114751783085) (lf 106114751783085)) (node (lf 12249052438445024641036) (lf 8855256909476329340980) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638241449) (lf 101164197019656) (lf 15638241449) (lf 15638241449))) (node (node (lf 48932092846101) (lf 9664225296) (lf 114361021497392) (lf 48932092846101)) (node (lf 31339772698647) (lf 8265096191712208519192) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 16107044940) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 13959790604) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 107762206408726) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 1080959575597105187) (lf 1071975467160813656) (lf 8486322024707295297670)) (node (lf 1548469) (lf 963865989043896366) (lf 1548469) (lf 1548469)) (node (lf 761933) (lf 792718756635082774) (lf 761933) (lf 761933))) (node (node (lf 25839664226311) (lf 3424565) (lf 108863999754296) (lf 25839664226311)) (node (lf 8707709976289488486540) (lf 6641512492847125954576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023060679) (lf 864785691555921964) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1044942876092203076) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 3244397) (lf 1071946879858491428) (lf 99516071190661)) (node (lf 132504104607913) (lf 8855148807692109463576) (lf 132504104607913) (lf 132504104607913)) (node (lf 1071978771065159878) (lf 123157382692916) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129722466349) (lf 738665114269679624) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7969822186296669536392) (lf 810737553727979550) (lf 7969885253729721565240) (lf 7969822186296669536392)) (node (lf 135801968320663) (lf 6641602572536254922782) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 747682759421771784) (lf 135804116066455) (lf 135804116066455)) (node (lf 1675403390463279188) (lf 7969876222341210996748) (lf 1675403390463279188) (lf 1675403390463279188)))))) (node (node (node (node (node (lf 548869) (lf 1675403389523623988) (lf 972891878117277708) (lf 548869)) (node (lf 1269899) (lf 963859941058854942) (lf 1062963873617641528) (lf 1269899)) (node (lf 9076653869361651826838) (lf 7822194193255813709854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 972862740790706184) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7305658333200028598407) (lf 3514795) (lf 10067378198) (lf 7305658333200028598407)) (node (lf 101716705222823) (lf 11677491246) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362592287) (lf 900818892795478068) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1044920335768289302) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961448974183116652550) (lf 3211577) (lf 108864805060676) (lf 9961448974183116652550)) (node (lf 26941189349391) (lf 7895891089861657165840) (lf 26941189349391) (lf 26941189349391)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 972886381565771846) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087250813074) (lf 3285391) (lf 936849888703348774) (lf 954862087250813074)) (node (lf 8855301943827497320592) (lf 819747501359153176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1071978770662473870) (lf 8265006136212335362102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873069) (lf 7969786148149640167432) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1335435) (lf 1684411689229664310) (lf 108861181181966) (lf 1335435)) (node (lf 8191210140077751713934) (lf 109962437656643) (lf 1062963874422947908) (lf 8191210140077751713934)) (node (lf 12953526455) (lf 7084369466302363254814) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 882790748511567884) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110512261111943) (lf 3457297) (lf 972891878788366358) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 107215269232704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11806492703664705601584) (lf 12886278208) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1585337444088905816) (lf 16375570548) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 11745353871) (lf 3227973) (lf 15570960488) (lf 11745353871)) (node (lf 131403519221903) (lf 1080956279210246160) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035271) (lf 7379508373079091216430) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1071984265065775208) (lf 7986798663) (lf 7986798663))) (node (node (lf 118207768879251) (lf 3187075) (lf 8781713119864653971494) (lf 118207768879251)) (node (lf 64324987412517) (lf 7822203197156533583896) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 8855337980866691924032) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 936857583271591944) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 9463472261) (lf 16443580601) (lf 8781713106670514438158) (lf 9463472261)) (node (lf 95119098552453) (lf 878297596391964716) (lf 114362497892422) (lf 95119098552453)) (node (lf 499755) (lf 8855337962174994251806) (lf 499755) (lf 499755)) (node (lf 8265118743802991411352) (lf 792718756098211854) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 1006739467) (lf 3408159) (lf 91270471270436) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 13423370312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1614019) (lf 14362673238) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 1107975678689460260) (lf 843843) (lf 843843))) (node (node (lf 114908697043081) (lf 3424597) (lf 135255903092846) (lf 114908697043081)) (node (lf 62126769446959) (lf 8855220860888101011472) (lf 62126769446959) (lf 62126769446959)) (node (lf 7969930299079227113608) (lf 1080959575597350958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551800420) (lf 7305577260705321746440) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7896026205551489900678) (lf 810737552788455440) (lf 8781532981377116962864) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 7896071238244798824472) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 13422395464) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107241) (lf 78074720927756) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1543626759) (lf 15839494332) (lf 936849887495389204) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 819750800632234030) (lf 1071986467645800556) (lf 88859811120685952352403462)) (node (lf 855787295240175770) (lf 900814494748966956) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826971) (lf 882790749048438804) (lf 1826971) (lf 1826971))) (node (node (lf 95117487743109) (lf 3162411) (lf 127554489745446) (lf 95117487743109)) (node (lf 130304007577771) (lf 15033172003) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 7822230229749414133804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 972874286937866288) (lf 1925283) (lf 1925283))) (node (node (lf 5704425491) (lf 3539297) (lf 8781532974780047196196) (lf 5704425491)) (node (lf 132503030849705) (lf 954842291477512208) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027415751) (lf 105565196386356) (lf 14027415751) (lf 14027415751)) (node (lf 15638012073) (lf 127552476479496) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307280507029) (lf 878300893584719896) (lf 972874285125926960) (lf 119307280507029)) (node (lf 93694038668630720082395158) (lf 123155503644696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 123159664394326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 134149814779916) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 548883) (lf 16443662549) (lf 114358605578252) (lf 548883)) (node (lf 156136825651212) (lf 10603749406) (lf 8781623057767711047736) (lf 156136825651212)) (node (lf 31339772813337) (lf 6715398556030482104350) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603593) (lf 85221279006728) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 40133852274697) (lf 3227913) (lf 936839992024809494) (lf 40133852274697)) (node (lf 128105521160359) (lf 900818892459933748) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575607) (lf 12080971828) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 11007123492) (lf 1843423) (lf 1843423))) (node (node (lf 87420906365063) (lf 3473723) (lf 129755526299716) (lf 87420906365063)) (node (lf 25841409253391) (lf 6420178585559972954128) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745223) (lf 954857684640301100) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 1107994370387132486) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 3539315) (lf 8707745999584586399782) (lf 1237015)) (node (lf 3691421747) (lf 963862689435271192) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 109963377180726) (lf 16175079633) (lf 16175079633)) (node (lf 16175177901) (lf 7305739390291907379208) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 7158066364012550996100) (lf 16577781975) (lf 129751902421006) (lf 7158066364012550996100)) (node (lf 1368227) (lf 116559508168788) (lf 8707836088069808390212) (lf 1368227)) (node (lf 106115288703145) (lf 8264961087021922041886) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622509721) (lf 1044920335097200652) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261111941) (lf 3277077) (lf 1098992668354969622) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 1008913531800387648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557171377) (lf 1008916278968844360) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714764496) (lf 1048699) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 26939175854093) (lf 3162439) (lf 16510484598) (lf 26939175854093)) (node (lf 131404458745999) (lf 6715389541134645952528) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595147913) (lf 7822239238048180518958) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1108016360619688046) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834823) (lf 3178881) (lf 7231952435987167510576) (lf 100615582834823)) (node (lf 64325255864341) (lf 7379508360984463310872) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1008911876090331200) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 972891877848842248) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10000375941) (lf 135256306679992) (lf 90169885884436) (lf 10000375941)) (node (lf 125906229502117) (lf 900827139401121836) (lf 9003074066341757288518) (lf 125906229502117)) (node (lf 417835) (lf 1080950779504328734) (lf 417835) (lf 417835)) (node (lf 778323) (lf 114359612325902) (lf 778323) (lf 778323))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 108862657576996) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1335372) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613893) (lf 6641611587432091074604) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 882796796832153638) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7674638247921714299016) (lf 3424599) (lf 16509829238) (lf 7674638247921714299016)) (node (lf 62125695672337) (lf 7822230214356251344912) (lf 62125695672337) (lf 62125695672337)) (node (lf 8560262142083443753096) (lf 8855401021365870575662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551784008) (lf 666607520231620616) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 31337759301653) (lf 900827137522073616) (lf 8560181059691454447664) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 7896107267041817853976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 131954818023496) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 82472767504396) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4764917767) (lf 211114890494016) (lf 9002983966861419020308) (lf 4764917767)) (node (lf 127004935774343) (lf 900815587818102830) (lf 135253889908854) (lf 127004935774343)) (node (lf 4094074925) (lf 1008900885806055468) (lf 4094074925) (lf 4094074925)) (node (lf 999920077649821850) (lf 1044920335634071572) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 94567664820362) (lf 3506477) (lf 107763951239216) (lf 94567664820362)) (node (lf 130304007577765) (lf 16107462768) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736550504451858498) (lf 7084369473998944649260) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 891813891691561016) (lf 1876069) (lf 1876069))) (node (node (lf 3556941829) (lf 3178857) (lf 891802894763343908) (lf 3556941829)) (node (lf 106114751766697) (lf 123154966773776) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027382927) (lf 963869282075770932) (lf 14027382927) (lf 14027382927)) (node (lf 16040960235) (lf 135249057988616) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 954870333587488792) (lf 936856486981173304) (lf 101715094446217)) (node (lf 101717107957911) (lf 819747501761806366) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 107762542403652) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 936839991353720844) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1204357) (lf 2007221) (lf 81373390077966) (lf 1204357)) (node (lf 1288081172555022350) (lf 95668787241006) (lf 1071957874974769208) (lf 1288081172555022350)) (node (lf 1405158271937331224) (lf 95668115193886) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48934106505241) (lf 698140415009931276) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 9740205143286557491204) (lf 3178765) (lf 792716006379618326) (lf 9740205143286557491204)) (node (lf 128104984289445) (lf 12080144436) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819292319) (lf 954863187835650102) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 12349300792) (lf 1826975) (lf 1826975))) (node (node (lf 10671497359) (lf 3375425) (lf 13960265798) (lf 10671497359)) (node (lf 91277957943850287122169894) (lf 7822131135164449013776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933166948361) (lf 11543347244) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 130855843618926) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 3342709) (lf 972891879862108198) (lf 47830836387863)) (node (lf 16308936883) (lf 6641602569237720039448) (lf 16308936883) (lf 16308936883)) (node (lf 132505178546321) (lf 116560447045686) (lf 132505178546321) (lf 132505178546321)) (node (lf 1648379043718709350) (lf 8707691939896383438856) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 2483101701) (lf 1112522164304265398) (lf 7969732108252646506510) (lf 2483101701)) (node (lf 29140078338053) (lf 131954482937968) (lf 9003074065242245660740) (lf 29140078338053)) (node (lf 12416622761) (lf 7822284265248361283614) (lf 12416622761) (lf 12416622761)) (node (lf 15101272277) (lf 1107970729880502284) (lf 15101272277) (lf 15101272277))) (node (node (lf 110512261243017) (lf 3424537) (lf 8781623039076013375510) (lf 110512261243017)) (node (lf 3154468875) (lf 12885450816) (lf 3154468875) (lf 3154468875)) (node (lf 106115624304816) (lf 131952670539852) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709823844560) (lf 882795697320525860) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1225005488064806924) (lf 3293511) (lf 135254426697816) (lf 1225005488064806924)) (node (lf 8781505959783715651726) (lf 7822194185559232315408) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906181) (lf 7379562416274619760686) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171532435) (lf 107214463729699) (lf 8707691961886615994416) (lf 118208171532435)) (node (lf 93091568025198314593337364) (lf 98966247473176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 116561118134336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084202601) (lf 8707836055084459556872) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 13221666949) (lf 134155989614776) (lf 107762072190996) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 1008900885470511148) (lf 1044953874765250648) (lf 8412490009117514285188)) (node (lf 1548459) (lf 8265105202209998159902) (lf 1548459) (lf 1548459)) (node (lf 1007691) (lf 85221681659918) (lf 1007691) (lf 1007691))) (node (node (lf 3020038157) (lf 3309861) (lf 129753378816036) (lf 3020038157)) (node (lf 59926672416781) (lf 963886881576763476) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 7822203208151649861676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1044926383417786406) (lf 1876163) (lf 1876163))) (node (node (lf 1543675923) (lf 3359067) (lf 7305703376888051138596) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 100065222246416) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 42336231399437) (lf 131953073193006) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 90169080578056) (lf 15638257833) (lf 15638257833))) (node (node (lf 48932092846103) (lf 1080971122617221136) (lf 1044949474571255856) (lf 48932092846103)) (node (lf 9002857885867424645268) (lf 963853888912982040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 1080981565829988428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 101164465455116) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 91269531746326) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 95662612439086) (lf 1062968267906056280) (lf 8486322024707362447522)) (node (lf 12953559213) (lf 864786797241565230) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 10067337238) (lf 794717) (lf 794717))) (node (node (lf 17043571204107) (lf 3211569) (lf 135251742343216) (lf 17043571204107)) (node (lf 6936768500368374268044) (lf 756688309945827344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430052551) (lf 8855256905078282829868) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 891820488761327684) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190675) (lf 3309929) (lf 972867688056160292) (lf 99516071190675)) (node (lf 132504104607917) (lf 6715326495137909162008) (lf 132504104607917) (lf 132504104607917)) (node (lf 13624729743) (lf 116560312827956) (lf 13624729743) (lf 13624729743)) (node (lf 1071986469458493610) (lf 7969732104954111623176) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 828746454143238280) (lf 92369916772382) (lf 8781532985775163473976) (lf 828746454143238280)) (node (lf 100617327796375) (lf 1080956280149770270) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 698140414741495816) (lf 135804116164807) (lf 135804116164807)) (node (lf 1108019665060905138) (lf 7969786150348663422988) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1204359) (lf 16443547861) (lf 90169483231246) (lf 1204359)) (node (lf 855771350710796430) (lf 100066833752118) (lf 9002902928456405270596) (lf 855771350710796430)) (node (lf 101717107974297) (lf 7822230222052832739358) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 747682759690207244) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92918464454791) (lf 3211535) (lf 936856484699471894) (lf 92918464454791)) (node (lf 101716705222793) (lf 12214362166) (lf 101716705222793) (lf 101716705222793)) (node (lf 70922862567473) (lf 900825489865244736) (lf 70922862567473) (lf 70922862567473)) (node (lf 1585320401457348696) (lf 14496784472) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745222795) (lf 3522881) (lf 134153707094086) (lf 11745222795)) (node (lf 97318524477583) (lf 864783497096069136) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125765) (lf 117659287601196) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1044953871208480856) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830836371475) (lf 3277175) (lf 8707836071577133973542) (lf 47830836371475)) (node (lf 1482805) (lf 94568200896536) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 131953610063926) (lf 5704933395) (lf 5704933395)) (node (lf 16175194347) (lf 7969876220142187741192) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4630618117) (lf 16577798361) (lf 882783600880680974) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1597608) (lf 1098986069808808004) (lf 10773348923200854310916)) (node (lf 12953526425) (lf 105563719991326) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 10403037198) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793297612932) (lf 3473693) (lf 9003074039953478221846) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 1008916278633300040) (lf 11611234443) (lf 11611234443)) (node (lf 565315) (lf 1080980470076670036) (lf 565315) (lf 565315)) (node (lf 827459) (lf 1044925283906158628) (lf 827459) (lf 827459))) (node (node (lf 97316511015049) (lf 3457357) (lf 135255500439656) (lf 97316511015049)) (node (lf 35737416622125) (lf 7084333429808762830864) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311039013001) (lf 8855301942174068244526) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 774708755769425936) (lf 936856486444302384) (lf 6715326495144419672198)) (node (lf 103916265447589) (lf 100065759117336) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 123158187999296) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695729) (lf 1062924287440945160) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1006706695) (lf 15906611389) (lf 127553281785876) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 11544059948) (lf 118761215492184) (lf 10846928735012479320070)) (node (lf 1564827) (lf 131951999451166) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 738675560972320788) (lf 1810635) (lf 1810635))) (node (node (lf 5167489029) (lf 3227943) (lf 107763280150566) (lf 5167489029)) (node (lf 90673421184014633310388236) (lf 14228676692) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125908377182341) (lf 95669054717996) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 91269868027942) (lf 1892547) (lf 1892547))) (node (node (lf 14161207443) (lf 3408225) (lf 7969822192339821985828) (lf 14161207443)) (node (lf 97318524526737) (lf 105562780467216) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124496039062568972) (lf 100067638165556) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108474212521) (lf 107761266884616) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48932092846089) (lf 13087408144) (lf 8560262124484747264048) (lf 48932092846089)) (node (lf 65424767508519) (lf 116558433779736) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 8855401042256591503444) (lf 65426915254343) (lf 65426915254343)) (node (lf 8892402629997261095088) (lf 118756651761676) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 108861718052886) (lf 13355835527)) (node (lf 97318121824421) (lf 1080959575597277230) (lf 1098997064925085784) (lf 97318121824421)) (node (lf 1548461) (lf 1080959579355742254) (lf 1548461) (lf 1548461)) (node (lf 15101305045) (lf 882790749182656534) (lf 15101305045) (lf 15101305045))) (node (node (lf 25840603766799) (lf 3359031) (lf 13960151096) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 6715299469142098378768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 7822284272944942678060) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 1071964473856475204) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 3309933) (lf 936845490656772134) (lf 117108257235077)) (node (lf 132503030800529) (lf 86871619387416) (lf 132503030800529) (lf 132503030800529)) (node (lf 999913480043151502) (lf 131953475846196) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13429734148749317144620) (lf 747672313524437000) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 972878684850667656) (lf 878300893987373086) (lf 8560181064089500958776) (lf 972878684850667656)) (node (lf 7010591510958326464662) (lf 6715389548831227346974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 828747552714588168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675403390463279156) (lf 8707745985290935238668) (lf 1675403390463279156) (lf 1675403390463279156)))))) (node (node (node (node (node (lf 286727) (lf 2007283) (lf 1044949472155336716) (lf 286727)) (node (lf 156134677839884) (lf 1008895937332641822) (lf 1098992670636671032) (lf 156134677839884)) (node (lf 9076653868811560468630) (lf 7895981169550786134046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1071941932593037320) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1122313) (lf 3547567) (lf 6493992586751244533782) (lf 1122313)) (node (lf 97318121824393) (lf 13087653934) (lf 97318121824393) (lf 97318121824393)) (node (lf 4228309039) (lf 954862088324022324) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1071941933532561430) (lf 6510338079) (lf 6510338079))) (node (node (lf 87420906365067) (lf 3277113) (lf 13960249412) (lf 87420906365067)) (node (lf 26941189316623) (lf 83572547584016) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166964805) (lf 900814488574951468) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 7969822193439333613606) (lf 7822230218758660702340)) (node (lf 8855301943827497287824) (lf 864783497632940056) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101206729) (lf 105565330604086) (lf 15101206729) (lf 15101206729)) (node (lf 15906726061) (lf 8560081958509419560968) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1597579) (lf 13798700558169410289718) (lf 13959806990) (lf 1597579)) (node (lf 303139) (lf 109964250382408) (lf 1071971073677705284) (lf 303139)) (node (lf 101717107875993) (lf 7379517371482252951582) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564384981) (lf 891797947766325260) (lf 14564384981) (lf 14564384981))) (node (node (lf 84122371432581) (lf 3522833) (lf 1044949472826425366) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 954868685058244672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11806492703664705568816) (lf 109962437689416) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 123710025179345) (lf 16510050422) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 6420178585566483398790) (lf 3260741) (lf 15839395948) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 11275468816) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 810743595539005486) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 1099005862830047336) (lf 7986798631) (lf 7986798631))) (node (node (lf 87421443301511) (lf 3219847) (lf 9003074048749571244070) (lf 87421443301511)) (node (lf 33538930286629) (lf 7895990173451506008088) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 109964048269376) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000343173) (lf 16443449529) (lf 1098956382994857998) (lf 10000343173)) (node (lf 99517145063557) (lf 810742494416699427) (lf 8707836089169320017990) (lf 99517145063557)) (node (lf 1007677) (lf 109961766567966) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 828747553117241358) (lf 778333) (lf 778333))) (node (node (lf 9597722763) (lf 3440927) (lf 96768029491236) (lf 9597722763)) (node (lf 1417261) (lf 123156241842252) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 1080987067146436704) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 90170356400164) (lf 843811) (lf 843811))) (node (node (lf 114910844559501) (lf 3539285) (lf 15972958318) (lf 114910844559501)) (node (lf 62125695688721) (lf 95667175669776) (lf 62125695688721) (lf 62125695688721)) (node (lf 8560226109437932765320) (lf 11677564974) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 936830095480487944) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026205551422750854) (lf 864780748316999696) (lf 9002893910262034235440) (lf 7896026205551422750854)) (node (lf 134702859460757) (lf 8265006119719660945432) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 116561655005256) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 81373255860236) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2617368583) (lf 134156258083004) (lf 7969876226739257507860) (lf 2617368583)) (node (lf 100617059377319) (lf 864786796906020910) (lf 1099008065410072684) (lf 100617059377319)) (node (lf 4362575925) (lf 94569274900524) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 891797948303196180) (lf 1728715) (lf 1728715))) (node (node (lf 774698310208405636) (lf 3375405) (lf 135251071254566) (lf 774698310208405636)) (node (lf 130303739125925) (lf 15033720928) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026937276495052932) (lf 7896017206044386557996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1044931880975925296) (lf 1990851) (lf 1990851))) (node (node (lf 3556974613) (lf 3162467) (lf 882795695508586532) (lf 3556974613)) (node (lf 106114751783057) (lf 9664299024) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027415695) (lf 7822320306140008218676) (lf 14027415695) (lf 14027415695)) (node (lf 8855486620552901755048) (lf 129751499767816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 101715094462601) (lf 819738698689306648) (lf 9003074054247129382960) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 131951596797976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 131955757547606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679219) (lf 135249326424076) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443662517) (lf 8707836057283482812428) (lf 77978150488493595035746308)) (node (lf 1279072875734794252) (lf 13087522846) (lf 972878683172438072) (lf 1279072875734794252)) (node (lf 35737953558553) (lf 783713201681711134) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 698136016963354636) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9739988966106397196292) (lf 3260681) (lf 7231916392896497319958) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 954862087988478004) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575599) (lf 864791195288076342) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 11141341222) (lf 15101321375) (lf 15101321375))) (node (node (lf 96216999387271) (lf 3506491) (lf 134153572876356) (lf 96216999387271)) (node (lf 34637770711055) (lf 6641539514444890226704) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933166964745) (lf 963864884029259820) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 108862054072390) (lf 16443547845) (lf 16443547845))) (node (node (lf 17044108140563) (lf 3178869) (lf 8781532975879558823974) (lf 17044108140563)) (node (lf 7717969971) (lf 1008898685709058072) (lf 7717969971) (lf 7717969971)) (node (lf 15101206673) (lf 963870381587398710) (lf 15101206673) (lf 15101206673)) (node (lf 15906676909) (lf 936849886690082824) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1089541) (lf 16577781943) (lf 130851414065166) (lf 1089541)) (node (lf 1400995) (lf 117660831776854) (lf 8781623064364780814404) (lf 1400995)) (node (lf 106115288703129) (lf 8855256897381701435422) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384969) (lf 1044912087619141644) (lf 14564384969) (lf 14564384969))) (node (node (lf 92919001391241) (lf 3162391) (lf 1107999867609726998) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 1080969474624847936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 869299194305118384) (lf 1080973873006903368) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095064) (lf 747687708499165220) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 26939175854089) (lf 3211591) (lf 1704064) (lf 26939175854089)) (node (lf 7010555477762724118670) (lf 7084324422609508073488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311039013061) (lf 7896026214343152943150) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 130852286627950) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879239) (lf 3211649) (lf 7305739412282139934768) (lf 118207768879239)) (node (lf 64324987297813) (lf 7822230218754297856024) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 1080969471202000960) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 1044949471886901256) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11074117765) (lf 135256306548920) (lf 91269397528596) (lf 11074117765)) (node (lf 125905692565637) (lf 94568939356204) (lf 1062958372301406278) (lf 125905692565637)) (node (lf 11585104751533025017898) (lf 10603823134) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778315) (lf 972862741193359374) (lf 778315) (lf 778315))) (node (node (lf 1155085) (lf 3195173) (lf 13959987236) (lf 1155085)) (node (lf 59926403964965) (lf 622659) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734412161093) (lf 7084333445201925619756) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581))) (node (node (lf 936845489248256140) (lf 3211609) (lf 7969741127546529169444) (lf 936845489248256140)) (node (lf 62126769446929) (lf 98965710602256) (lf 62126769446929) (lf 62126769446929)) (node (lf 1663051) (lf 117659421818926) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 82472499068936) (lf 16175145191) (lf 16175145191))) (node (node (lf 48929945346069) (lf 89619861962768) (lf 9002902917461288992816) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 8855337958876459368472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 963886874261880908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 90169349013516) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4765048839) (lf 3162371) (lf 972858891963138068) (lf 4765048839)) (node (lf 100617059360903) (lf 900827139535339566) (lf 8707908156658962727000) (lf 100617059360903)) (node (lf 499765) (lf 1080958479844114476) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 1071941933398343700) (lf 1810525) (lf 1810525))) (node (node (lf 94567463469188) (lf 3522861) (lf 108863462883376) (lf 94567463469188)) (node (lf 103915728511117) (lf 16107044931) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027664485213765386246) (lf 819749695282135084) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 114361558589496) (lf 7315726437) (lf 7315726437))) (node (node (lf 5704425477) (lf 3211625) (lf 8560262117887677497380) (lf 5704425477)) (node (lf 97318390276241) (lf 131951059927056) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040845521) (lf 1080962874132234292) (lf 16040845521) (lf 16040845521)) (node (lf 15906726091) (lf 9127854088) (lf 15906726091) (lf 15906726091))) (node (node (lf 119307280490633) (lf 10939990040) (lf 7969876246530466807864) (lf 119307280490633)) (node (lf 105015777091751) (lf 864783498035593246) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 698134917183275016) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 6789194529629104635916) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1335429) (lf 16443547861) (lf 936830095883141134) (lf 1335429)) (node (lf 1288081174635470870) (lf 107214062026798) (lf 936857587298123844) (lf 1288081174635470870)) (node (lf 1405158271937314840) (lf 7084360459103108497438) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287332425) (lf 10403020812) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 9740205143287027277830) (lf 3244301) (lf 936849887629606934) (lf 9740205143287027277830)) (node (lf 101716168319113) (lf 13087703092) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819226783) (lf 1008906383364194358) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297))) (node (node (lf 11745239183) (lf 3408193) (lf 118760544075846) (lf 11745239183)) (node (lf 97318524510375) (lf 86871082516496) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 8855392013067104190508) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 134154378502260) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238247673863) (lf 3211639) (lf 1062963872409681958) (lf 30238247673863)) (node (lf 12282388627) (lf 6715389545532692463640) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353681) (lf 8265105215404137693238) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143666995246) (lf 8781478916191355863048) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 4630585349) (lf 16577896681) (lf 738668412804562958) (lf 4630585349)) (node (lf 55528894341157) (lf 1376291) (lf 1062957272789778500) (lf 55528894341157)) (node (lf 12416622745) (lf 7896071241543333707806) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493337) (lf 85221547442188) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 6198790635083801870468) (lf 3375389) (lf 9002983967960930648086) (lf 6198790635083801870468)) (node (lf 7181033515) (lf 13087801408) (lf 7181033515) (lf 7181033515)) (node (lf 106115624272048) (lf 1376332) (lf 106115624272048) (lf 106115624272048)) (node (lf 843877) (lf 891802896575283236) (lf 843877) (lf 843877))) (node (node (lf 1225005488064790536) (lf 3342663) (lf 14496563288) (lf 1225005488064790536)) (node (lf 8781505959783715618958) (lf 8855211853688846254096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119310502109321) (lf 7822284274044454305838) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 7969624018563054534664) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488007) (lf 878285499884830736) (lf 8781478938181588418608) (lf 100615985488007)) (node (lf 101716973740197) (lf 819738700165857304) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 8855401031261475225664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 9002983960264349253640) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221798021) (lf 1007731) (lf 108861583835156) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 1008913530458210348) (lf 1062968273274765400) (lf 8412526037914533249156)) (node (lf 1548443) (lf 8855401012569777553438) (lf 1548443) (lf 1548443)) (node (lf 12765696389844770111562) (lf 698140415546802196) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 5167521805) (lf 3326245) (lf 135250937036836) (lf 5167521805)) (node (lf 59926403915789) (lf 1008922877850550356) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 7895990184446622285868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3391835) (lf 7969786163542802956324) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 7379562399781945344016) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 59928551661581) (lf 7084369478396991160372) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 91268592222216) (lf 16175145189) (lf 16175145189))) (node (node (lf 31337759285257) (lf 9663963152) (lf 1062963873080770608) (lf 31337759285257)) (node (lf 1499191) (lf 10201169944) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 14362001484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 107761535320076) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13355786375) (lf 3227907) (lf 96767089967126) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 107214061273134) (lf 9003083083436616695896) (lf 8486285992611741450374)) (node (lf 1581245) (lf 900815594260594734) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 738675561106538518) (lf 6241820749) (lf 6241820749))) (node (node (lf 25839664226315) (lf 3244337) (lf 11812208688) (lf 25839664226315)) (node (lf 8707709976289488486564) (lf 6346364587667236257808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503794375) (lf 100067101294636) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 114362363895876) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235091) (lf 3342697) (lf 8781713118765142343716) (lf 117108257235091)) (node (lf 132503030833297) (lf 7084261376612771282968) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966907023) (lf 8855401024664405458996) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 8707601867903835865096) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 774708756708950046) (lf 882806690624864312) (lf 972861642219094152)) (node (lf 135801968418967) (lf 11275583518) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 10402988040) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 792710508821479436) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335431) (lf 16443547829) (lf 91268994875406) (lf 1335431)) (node (lf 999886538786652302) (lf 105564391891008) (lf 891820486949388356) (lf 999886538786652302)) (node (lf 12416639157) (lf 8264952079822667284510) (lf 12416639157) (lf 12416639157)) (node (lf 12691760790363645214744) (lf 792718755963994124) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110510650499207) (lf 3244303) (lf 8707745990788493377558) (lf 110510650499207)) (node (lf 128105521225897) (lf 13087719478) (lf 128105521225897) (lf 128105521225897)) (node (lf 70922862534705) (lf 954868685393788992) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695256) (lf 15570526312) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96217938911367) (lf 3547567) (lf 135253218738246) (lf 96217938911367)) (node (lf 131403519221927) (lf 900812294115098640) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147973) (lf 8855446056262632734764) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 1071975468972752984) (lf 7986864231) (lf 7986864231))) (node (node (lf 47832447049751) (lf 3309943) (lf 8781623047872106397734) (lf 47832447049751)) (node (lf 31339638579237) (lf 6641611576436974796824) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 900825483691229248) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 8707745983091911983112) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 2483200005) (lf 16577798329) (lf 8707836058382994440206) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 783720896249823267) (lf 972891882009591878) (lf 10773348927598900822020)) (node (lf 12416524441) (lf 7822320294045380313118) (lf 12416524441) (lf 12416524441)) (node (lf 15101272265) (lf 9530466318) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379454317793767399558) (lf 3490077) (lf 1062931984022339606) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 1080973874818842696) (lf 15772000427) (lf 15772000427)) (node (lf 581699) (lf 14228455508) (lf 581699) (lf 581699)) (node (lf 827427) (lf 1071946881670430756) (lf 827427) (lf 827427))) (node (node (lf 114908697059465) (lf 3490125) (lf 15570305128) (lf 114908697059465)) (node (lf 26941189365777) (lf 7379481334988652527632) (lf 26941189365777) (lf 26941189365777)) (node (lf 128107132035209) (lf 105564793733166) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 6051198663690790535176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7895918115861830975622) (lf 774698305241579536) (lf 7969876242132420296752) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 7379562404179991855128) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 131954281152576) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084186161) (lf 9003083039456151584776) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1543577607) (lf 16376496348) (lf 134150351650836) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 11543273516) (lf 1062977069367787624) (lf 10847144912193109418018)) (node (lf 1466539) (lf 783720904437121068) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587))) (node (node (lf 5167751181) (lf 3260711) (lf 108862791794726) (lf 5167751181)) (node (lf 90673421238059478307651596) (lf 1008923977362178134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026937276696404162) (lf 7084360466799689891884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892515) (lf 882802294390292528) (lf 1892515) (lf 1892515))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7305793448880598712356) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 7896107262643771342864) (lf 132503030849709) (lf 132503030849709)) (node (lf 12249124504285601153036) (lf 7379562419573154644020) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175145161) (lf 108860778528776) (lf 16175145161) (lf 16175145161))) (node (node (lf 10330573028832560988180) (lf 734173610880778264) (lf 8707836077074692112432) (lf 10330573028832560988180)) (node (lf 65424767508503) (lf 8265105198911463276568) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 117661971955796) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 127552744914956) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 13959872534) (lf 11208417415)) (node (lf 101716168335525) (lf 1080971124630487086) (lf 1099008060041363564) (lf 101716168335525)) (node (lf 1564735) (lf 11678318638) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 891797948437413910) (lf 1843421) (lf 1843421))) (node (node (lf 25840603750411) (lf 3408183) (lf 127555697705016) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 7379382255796850196496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 7896071249239915102252) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 1098986071620747332) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 3342701) (lf 8707655927592038826022) (lf 117110136316053)) (node (lf 132504104607889) (lf 774711505085366296) (lf 132504104607889) (lf 132504104607889)) (node (lf 1071971074081079438) (lf 7379562420672666271798) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 110016382146554406048989228) (lf 7231916385199915925512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 972878684850651272) (lf 864780749256523806) (lf 8707755016679445807160) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 7084324430306089467934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 882790748243132424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675403390463148084) (lf 936857583540027404) (lf 1675403390463148084) (lf 1675403390463148084)))))))
set_option maxRecDepth 524288 in
private def p39650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d060f49022a67f115c23182f4a67b01540c1533b845a1cdc375533984c64cde94c88888bdb05742f685a8a66b0a2c39b807504ed4cce04988cf919e4cc64d3888aa65f25c447bc99b11ed4cb63a3932b84c24ca694c896c91e726944795327897e13c4992c093264724b44d28888a6430aec19749459346251298fc4c50a6e012c272531d8dd61fbc336531b801e23344d2886ea633089c95f8240a62f11ac25144d3897a134a98ac4bf09d94c4e4669303934a24b297fc22704794ba603980b8a5a301c403b857c95fb2c1457e819f15e54b3e17284648d5b1a3435647ed8fda19b295cc3a90dea00fc11f52b58de6144c3a452a1882623644d28902a2532084431511b82ae060a078c1ab0d260892076c0ed002603c283fc49525411926324869ea05f12240c98216903b207440686ea91031a84324c4a50ac725844b1891a84430804110455d8aba19242b1469b8ce2185c34d45e98d02204c43344b98bd212de44088c68317218c43287eb0e121baa0c2c185002a062a060c4b908a212da05fc0c1002202fa811c073017d406602a84e090eb222c439c00f10ea21ca064c0c901d5241e1ad92b4916b268c45a487b8e0a137a2fbc70705061d9a044c22d07e20a3413c40098f6e1c5c3a5400780be0184031805d0252022c04481310bee002488a902520fa43bc86f805b063a4c3c88c822d120e1c5443d827307e20fe41fa90fb000e162465840079d32001c00083870706126c1638475082a119448282e310ea433446790158dea08f243dc05b261e4464003800104fa0a1486690fb0dea21ea483c05b261e446411680070002405413b827b21f609f41fd90cd223e1bd438c887b8e9225bc4b9887510f6233c483823d082a0b1c16b849b22361f541c2400980be0174004907f0ada406280ac22d2571235e26392e88013018c02e800911ae409c968912891af002402e856d0ad640ba004c1310116018402e805b000e000400490f1204e438418e822d0e7a4c3c9668277224a0fc41fd827d0e2e43f486786f511ae1d24883896f10ea233c11f839d07520eac82c912b02ae01542e6818703ca214a004c0890116018402e805b260600249679015261e15b48155015845a1cf418e902b0a4a0a2480a930a80134c0c045806100ba408c9678741098e016c39e92cd07e20fec2b680090a0617cc4295023a606022c030805d259e016c116873d20464ae614283f104f1408e18e873d0e82131c02d80090a0617cc2fd8852a02b4bfc13c4009845a148c28d90292046235c95c8009203a155c80a827d205a014c176870d04a94c462f88502a61f08b4398828904ed0c9e0658327024d4c361cc8464a617131c292872f0a054c269768904a60f26944b6495190f6254430f530582ae070a97fc1b117114b8e4c289068bef04c402f806100ba016c1eb92e30bee406483a9077063a4b32971c3d70262022c030806300ba016c0038001222a409487790df063a08b413d82730d9e1b6438a873104fa446486686f50e9225bc43a88cf047a0b1c16b92ff223517de030805d0bee4384967c56d203d17de1eb813100ba016c96685f721e20c7481345f780b60f5c966822d0e7a09e4263813102520184031805d260a4b8c28d85030d2217dc96785650ada0d9471e866d0cfe1662982c3d700b608b439e8279259a022c02e9303063e0c74144827d205e40ac46b901ca60704c4031805d259d4c06262822b00ae00b297fc7d50f214bf62d5861ea5f71c2c26f52f9a5e21d22455c9a711554bde4b68981934a260297ac5650ad217dc33652f39ca619b2978d2ed12dd4bbe389805709c524a64ac8928a53f1f5c94f52ed934e233a975c3650b314ba62f985230a054b9e2d78bcaa5cb014c1e4818691af1c5c379800700024ae43a480d912ee08f443fc87f11ad033610280cc801316bc004431786360c5c23240098012000437987170e924adc26a52d7930a2542465c56d0ad60cd2443c8cb0d42221c4b248c3a5ae230a971d02321da0c7486e52e18e7609e296fc22d04f54b760ad81bca5b7055c0de52d9824a0cd296bc9ab12b54b560bb817d00594b4e771856d1dc14b462b9857922294b3e87890210ada43ba111c6950402049411152cd845a1cf413d4925924a225e4cd8896a59711dc25a52b98e2e4ae2964c6430d494b1e0b98927115b2614456497b933625ea4d8c99b13614b164d38922a5871cf413c4949935625224a6c8b912b923a64d488e8910322044a652c186c212c295fc92912b2235295ec8fb134622ea95dc43b0eca214a95cc00900021bcc2698749256f248c4d3896e93130aec19848839106262295ac475095d4ace217928ca56308bc1188464a54f0aec17d4b61a54e2d841a48d0891cb245c45cc9a911710ae643888e505714abe121847905e923e64d488f8a55b1324265866ca5570e44954c2bb08f21192953c34b069e2cc2952c42703f94a8e0bf81fea54308040d48220a53f0a7c1c3529d8e1e139294dc8cd2533269446c491d910e24724b3c87112ce1b3294bc15700594a561008222a527167c2e95291922a4a3e4d588c2a51b11cc257528b890611ac19e84a501aa246c1068885910a22fa944c0d5041a4a1e09a84a9917226a445144a78952110c25352858cea11ac10552838d0e121410b46a5816a07fa351c6a50c8e1a8a940c5510af5) (ReplayFast.packedGroup 6 0x131427144df898a137a1fdc07f07f5268639c89a0811301fc04440cb845e032a987c07b261d4b3604192cca5df1314977544f88be116c1ff44ed8e3612fc9d984eca89b068c01654378a2650da811c1e7053a408a18ec28b2585098e38e822925c2098a17fc075045a0a1c18e827685f30be422a82fea89719742c054498096131c38784e28fbb1e943ee544782c207e2a22c29d027a02da9d2c51327491ae635c8744a88704f49df544180824e92202c52b098e17c420253078cb219742be48d98e362364983937ca87f1c2c1df52ab89264aaaa1ec15b038522fe45f844f12c6243a496c39d030d238e48988e291b308a425f88d9125a098c27983d70bb6070a1f5c3eb08c94cae114800906124caa996c22906121edc996543b809614dc9cc54398e3621c2a1bc041256a4adc9d2543581324b86994874887f708b41fd92e0a86721cc49754318cce181a13cc22d04f209dc1f58316a7bb08b49ee542f92ba250e4d48942a74b12f437993a4a85b0a14961542b80c21d24a08941ea8532394250541b897e506a2e5c7ed0cda05742d445c18b96170226ac4bd09a9509e114826281971dc406554258e364d32a11c12b012509ee03f822d07f609eaa10c71b09e14b0e11692c2a83f00cc0ec8094a83b0474016541b8bbe13caa0cc7c10e954eb611493aca5870fc496154178e3a4f2aa0ac6f30e2e1edc3a354138de24df29eec73b27b94db6449936d0e8d50469b68892a81f1ef43a3540da6620252a02c1ed28094e4699b808e934f02049c845bf8b7e19b22bbc5770cd9268626380810bf6140a4b4c2a112f122ce24f841480171c7c3b58827132e26844d3891312d222cc366800b034125e63e687668b07269c4bc457f8afe198c2c1540b80961c1498f863d0179266e37d85b31001226e4d2889a9307266c4c1477f85aa1bdc2ab877ea81323cc1a954038e5201bc114830928050d561148354a80f07bca02c0470179500e3b582610f2e261e4718913130d4f3638285c9279924264d58909089d4f2e11493caa80324c416253b18bbe4ec29ffc7010eda1f143c844ef897e13ba9d8c4bf27614ff62d98c86a7631ca49d893fb87b64f42491c4bd03b6248a9e3c1ef008e02e24cfc06f278e4f424a9c22d2585253e41884028bb3078405e45d58baa196c2ec49238b5e010430f894f12a6269c4ac8923133e135435d8826a78f4f1c47153f99062180a272c4c509c94ec69d884f2a7ef13c4498c105113e24c21aac26106aa23ce47988d8a7eb01042d7815509aa068449088af934a22ba35fc6bf0d6e0f6c13143bf898a014427143b9877e0ee423253f380c64f269e48094813308a404c477f8ed61dfa9f8c3c503094fbe0aa81a0a7231cbc263852927214c3e18e930ea7db1b7436f802c87c712fc1f1939f27a24ec69d88934a7d7131c38080510a3e138a988c4c70e5a14a498842c58e4213c2065c31905ca032c16253e98cfe0f529f3c06309e14f0e03193c2a7cb1adc99353e38a3e1d9a967c9a712d21b3242dc79110b64b3a9f0c22d04f14f7e9ea86eaa6a3008c07740998e4e4d4204bc76d0f21000604b800101314f761f98278a60b078c98253cd898a4f329edc729264d4f6645c88c4a7af0b0c23253d58aa21dd2998d33112454f4e01b8604a79b01549e653d184521ca413140898e6202229e7c49f06a94f3629a84e4a67308a40e883db2672025a9e5c30704c14f2644993c7922624dc9a453c5809a446a9e1c4bf0e4a177427953c1863e4c3a9dfc1f3053a02fa9dec9750e9125de4bb88e2a7170f6c1d692a127154eee00880210e1e171c27253b58e3a0f6c9c5932927694ee62e48182a76325644704743926a4ec43a153b78dc21eaa9dac6ef0e914ece9d78748a76325644ba53afa60625b29d6c30904c1181625e86fb0b5a1352301c6030cc218129d5c6292753167c30053a78fd61c3c37553a58b5e13529d1c70f0b8e4c7a94ec4c525394e861f1938a92ef244c4bb87449fd700d40188fea979b074c2ef8bcca73f1c942f184f2a73b4df4031897527370254448c95911214e660f480730179101639c80770a05100e201845908094e5e022813926c94ae611392b8a71708a49c5539591ba227e4cd889ea7271b9c36d93918be6140a9c7c015002206f29c6c011037d4e2e38e806b04c54e261518541017d0f562c786ac87a30f5422983d0a70f1a4427a85fca587020c96153858b1a071634686b08383071400e81c0a7073cf47b583af1ea94e0624286870c914dfe0ab81808b27164c31f86b291d7262c47548ef923e23ba9bec71b0e914dee38982588b83170433653798eda1eaa08dc11b00594dde06c9008a6eb124c1fe537382ae06fa9b8c6cf0da21eaa9b7d25924aa1ebc92b536d922625da9b5c71d00de1d24438c87112d908f6113803b05ae08f29b4c0c7024d4d9e348866ca6cb031c0755363845a09ee39d827aa6c3196432e857aa6bf0db435ac43b01811ace35a86590d652446227891f122124064d189008447125c111535d887612ba9adc0c701d14d6610280e8a6af16843fa4991934e26429aac22f057a00b2993c063264d4d4e1838104a6a30f74131534f891e12ba9a6c88910e321c449684f0a697007c37553498e5213c625f84f086470c8c3d55347897e01bc279480390064d164698993930a264a9a1c39108c9)) (q (ReplayFast.packedGroup 6 0x54460299510925b1bfc49655498d264a52aa3c28304ad55160a880ecaa87127c20b5541911e4b8c209553f809a0622a5dc71300ae52eaa9ec07f07e24f82a9dc0530e220f2412b553980a21382a9bc12f264d54d601981d7251154ce37a94e8aa631c4c02b84e6a9972244a65552f90f2245c251552d8e36144401a952b8dea17baa94c031264d549e01b8094aa4b19b40ac85a8aa471bd438b87b7299a53a2a11c03100ba508aa90c27f2585547e2f9851d274d547614883c304ad4db602b84e48bdf4db404945eb8bde17ac33654a3a94608fa9dec8912779546e28d83beaa33172480c45718b8616f42b385710cd9545e3828531077d545602b94bca8cb0154a325513806e4c9aa5ec283297953de38294f68aef15d42bb53ad8e464eb2a88c2990e0e54361e082568f371c8c4b1479987565432360c7990d821e6aa87c6ff09a553f63918031025653f2a86c6fd047d542e1d48c84aa131f5c2988766aa0f1cbc3b3550587221002984d3090825528ea518172aa0716bca5f55018e460982a7fc40307b63242a7ec31301264cdc13054fb828e1f5c1c454f9818a0c4c082431785d209e4367825704aa0edc171831708ca0fbc13942e985d20ef412854f78a3e138aa7ac73d04ed53ce1718464a53f0c84255929ea9e300c409594ef80ba0b149918090a9db01d405e52e983d24ba23a1c74309e153ae03394e0a9d300ec16892fea9cf01041d4823ea9cb1504024829b2731538e03583db284d5386062812d2825537e3888256a95352a44b75483a90602eaa6ec39109261002997c353265e1d2aa6dc479254d53660bf9292a9af06940af54d5860e31daa69c07303ce02f2a68c29b009201d4a5e54cf8e0e0952a66d2ed12de1d1aa65c9750e954d9e2cf9366a993010c37f94c50752531e495887f047d53162d784d4a98751d446654c18a2652fe37f92ff257e1352a5ec7310e0e52ee9f0827704ae4aac12a4b11831e21ba57fcb5f15fe065458854b98fae1d9aa5bc71304a952d61758254a967073c4a8d41b0bbe2544499543382aa031401c84bf2866506aa58c04904a152be38e94ada5721bd497c54ab8d2217f2a54d2ed047d529e03b852d0175529634a8220a94722b446954a1809614e405d5397858e4e5aa4fc6f50e9151c638e9470925b010c26a823f0b5624b2a4ec061283d503e394806f0612503aa4dc73d022e09daa4cc6590af5525e19593fb8e6e4b7a2e2c32b27f516fe2e285bea83701b4a0d54958fca1814413890f124d524e21184ae921723ac48554918d3e24344ae548f80d20b141858930a91b0e441e547978ed21e5aa45c2c30dd5522633086670b01521e332866b0af952161858796a907190c05b54818b9a139aa3fc491096951f640d85ce924b1bdc062803d05aa038449284d2a8f719fc42f547991724a121f6c3ed038551de4b69475a6064d22a39c71b09e21bcc9d954718de61d224b0c76d12c105e60bc815e9b131bc43a44c418df61352613cc271882064c6c44c27833206546134bf1971232ac0ca8bf0a8df1bcc5e6487790ee0412a36c04b0e0a138aa09c307282551ae24a821ca8d30f6c4cf5467851e01d405d4355893e0d5243bc89f10ed1d36143807528151d2e3a686b70e9551962e6929ca8c7204c2e9546180ee4e7aa2fceb70cd9517634a821ea8b70054a2cc07327e9515ea2986f3008225bc96284d4a82f019ca0b54558e3a0982a29c6f30e8d514639a8502a89321543f58852a81f503c9a44d8b8e16138a5e7cd8b179e10346b4544582ae4fd2a20c75b107a210c3fa86eaa86b1984333857ca8331a3c94a5413820a4e54130540f926e238c130540b863e4fee39b8276a7eb06fc0e1849527631a5494a53a78e7a140a9cfc72f0a05216e384885aa73b073c9fa45cba55a172a996c521289109e61428278a51314449ce501588e24a225e6c71d265926ae377940e93531c74a0c49a58e3a50d24d1c535281526762878bcc931b01bc9d8498b80e251124c2c50d282525ae02e941692d31cac4b4477f8f661dfa4b1c06127951afe03586be92c313149d343e380de0f8a4acc4bf273d255e03793fa92ab089c80a423b844e08ea120c227048108e61138238847f089c11f44d7897a135a132c22904c90976114825c89e712fc27942618452098212fc22904bd247e28994409183247c46048a7923e229a49fc96312c1244e4b1893e9127244c449487d92b221f249ac959126922664ac8898927b262c49e48a59316229247dc9a311f524364d4890c90f326a443c4939935224e232bc9ab0cad23f64d588fc921f26144ce486f934a21ba3f4c98d0fd11b364b586cc8caf255432b490d92ae195a227c90f089d242e486844e90f3242c227400f90f2003a43bc877001d21be437800e90fb21f400742c580d20b129c9c08127254e260f99388a7a301bc9e853c38a1e4f0a9bdc22b26f54cd61169334847b1be411e45ed899617b29a4c06f269103c610080f0a033131480c4907891e241a97dc4c525f521ee262887a91af020446b45f78e6217da193c07b064d057e101815e84ef08b413b4275845a09d212cc22b04b1095e115825684a708ac129425584560952139c22d04e5138626284e089cf13142734503898e140a1cdc231073516a626585a884a308ac128421f8402087a112c20104490876100821c89c7) (q (ReplayFast.packedGroup 6 0x80c3a4943712de37cc96292ed09aa1814abc85ab1c1237e41e2805303110f2637982031e5e1d24a1b896f12ea4b1497688912aca37bc6f9803d2af213543028df90b56382402983c903113cbe38b871b2d8e222c79795651e555b1e38e871b0406081496292ed123e3c3c3a58975112255946f78e011bf637ccabc822d1bf2014cb3ac4c70059559601b81dd000e3cceb3a8e289e5f381c71880372ac93c3e38e871b0e321c5c3e096c71e1e381c795ce010ad6380a787d3d31e1e3cbc795856b1e2d3cbe79987090fd63cbc76e96c98eda4ceab63c4c71e1d5b1626284c70a915b0e21f93dcad83080c10085f3037d5afe37986f51dbe015c75856bd8e321d22b5dc70b0a5e138ab5cc0632d6f077404a53ed840608149f65441802e006438084610cd21f143b694410ecd5ad622b865f1086218ab59c7af0e895ac6467808ead535aa411e56af80be072c04740e1818a04b407056ad9d32142474f45ef80c61ef437785110e3617bab55c3f11dd95aa646a8891000d5a9e781850f1e215a9624f8d02924b155c49256a392fa24a426956a180923a32b4fd2ed11e95a761f8938ead3715b478a5699840608040e481d703963acc73b969787e206f2b4ac68708895a4ea088092ad2301849d653ef8bb60f5c02f81cb27dd59ee10282012cf55a3e185812d06a55a363988276ad17117423085050a22146477a8ef71df24b349d3873d11ae5a262f88400ad0f115c32f8864ad0b5a1418583071dad5a1633586650cbe19a4721830925e559fe10182052cfd5a0e2b98e28ad034cdc049567f84aa08ac36a802cacfb1214251567b827e049ab3cc71b264d5336a668954acef4bb44b78744948b080c1028a45148200b2b3ac0952ae6018c707856d1c4d59ce0ca8214a2531a0423d9128a9771cf404194baace30f0c129566f81be0832b36c267084e0ab2b35c17f086607eab34c70b0e12173a3b9c7730cd9599e117822d065d599633a95b6acc706d40dc802cacc30f24b19565f85820cd2b2ec7890f061baab2dc80f103e1baab2cc4950d2606ec11056578d0a36e2b2ac4952ca706a410e56518d2606ac10f564f8d2606ac110564d8cea5902b25c6752c8259264a6869eac8f19d4b209645929a1a82453c8a712c9198e33386630c01111610c82e191861a7a16ec2e1088a0b72b1dc3652c75590e0798584a8631a44a188584ac8311c406a820cac7f1a1c61e563da4463ebc2859240812f1f1c04b563b84ce0ccab1cc11109fe15fab1bc59b0c1e16e2af9c0af06fa57cab1ac6590cba57d2b16c469067a58b2aeec45508a209a4aee56338e220962b18c26905490cde3fb85b886670cdc22d8332ac5f045c3d2836b066958b615982deac57099c20153858cfe4e12b14c73b04e9057e2d3815eac4f123c1c15625887a12cab11c6410d5d588623b9582ac3f19fcb0ec47710c9586e33f86aeac3311cc21784b2ac2f01ec139561586820acc3bd80df05bd584e4a9857eac2326849d383feac1f154c066560d891e0d9c257560b8e1a0952afcc48f2bf14ede36d93b691cf0acc47356098fde16a2b03c2c9076158161f8807f25b5580e40a83ccac0310c4259559988765662affc70d04a557f61b084b4abf7204c43155f986ce4acaafbc2b306820b7aafac5910f4a045c2c055f3887e1d8415755e9902a218a43ec5532bd11e2e13793748d9b21f436647858f161e1437555f18b1a1acaaf7c3732ba1524e2469492abdb045c1975447831a511aaf5c0e52bd54fa632093e8abd7038c01655e982160332af3c70b09c9579623e95e38cfe218aaf0c17f0ba5240648088c6abbf1cdc13a55dd821e0cbaaedc8c1128d57663868256abaf090c1e655ab88ea0d6cad555d58b3e17faae9c4fd0dd5574621e80c0ab9f163c0e255cd8c82572e33f95c4ab9319fcad7462d8d1618b435755c782fe0f3aae2c68d0d5d570e346858f0d6319fc35855c18f1a2192ac9c2972b2556fe21880c0ab771234add55bd891a11dcaddc425096556e623b95acab3f125cacf55b782ce082aadac45f05ed56ce22d82f6ab63193c2af55a781be569aad7c68b0c561abaad6c3672b57123c25a55a9871a2422ad3c4cf2b4656542ae55a5ab2a156aad1c46d0cee037cad0c171041d567631a959cab3f044ca0c559d8cfa1abaacdc4392b330de406055978abe565649e88bcab27012405e55918e22094aac7c4cd0ab156362e9958b8b9e562602a8d8aa51b123420c928cab0f099c19755858e0e094aac1c48d084612caac0c0d901fa0cfc10c957f826a55f645288c8aaf701842878729012a4c8c27955798dfe53a29b9c1e126e555de383804904a951862969460a7c71c149f155758f320eac984557380ba04bc047557183ae539c4678000aadf010c3cc92bf0c094a5e03c9296aadb1ca4130556ba9d204c4999556980f6525aab3c03502624ccca99556583ba001e04a80070001558e24f80c11939558639587072abf1f2c3b3540da81a1812aaec033283e4cc49d24c418b663102aadc7130a5e0efa2e2c07b0b89556644889752aaf1c743a455558e3a4ad2aa9c0c504ba040c0cd8872861b1bd401a871d00ba222c44492ed2532255411f896b28aa509c1c6846d061a0c3c473c90911ce0b7aaa8c0330a2a5312aa7c04f04a955361d48238a6db1c4c9b6554b8dfa0ebc04788cf047d) (ReplayFast.packedGroup 6 0x1bd4b3b953282cb001c748846304061174102930102ca37bc7038dff0f6e1424700856d1be20cd4096830b040a080c11584c7005a0f1463e824519b6037c6a243c5840a080c11584c7005a164458d8b41048a037c5944165840a080c980822b1d22118c22e85170a22389477e8ef502621edc38b84c7005a15b419a8e4902ca031402e830b0b22504c58d8ecd04fe5a2a0b2c0531cca04c40188efd08c6117419a8e49018a01741858a7d18fa29ec1238d2902c6059c43980099116023a003ce91078a37dc74d87430be200c40988165000e59e44da400782ca37dc74883c51d361d0c2f8820504064c041158009098e00b4029813108c611742b688cb000e22244489299115e25d499785232996394c02e896b1dae1cf49d388d70bb64fc2a65c7b7282a35041858e48a7e3394c7378e8712d605540e58ed703420f5c96f532f9e3e505477c4dc380ba017c72788d71c75001e01880072846024c0e48e4f00be5b0471d49b5826200c41028203260208047848ef5282a1bcc4b78975258a224426a8007012616ac0e4806100be4cbc7678e7f1cce06f40eb96aa82cb37dc74883c51d361d0c2f881310062081410193012d0e1c3411580090eda370c74484bd0de615cc2b58e4b018a0174a11888b11124b1494c889b09aa25ac08285ab1d9e0c043c8873704ee0914121802d0312399c0b28171136a21ca6e1cdf71d220f1474d87430be204c4ab445f1840a080c9808e911c5638942f88dc31c6117c610282032602389401b86f31d221edc38b94150be225b4713930327cd370e01b93f08e873a6c7488df70e861edc6e18e1b1c6200d49f8c56b1c4e4fc4b3c54979c4a514e3858096a7e35a0c7974dc39d221d0c3db8e9b1bee00c409896cb0ad63a8a3a1ce9b00123a446fb83c50e8600c409893f1292e370ca658eb89b87115c23182f50a46342406f8dc2a7e31c6c031952d01263ae444889750e8e514c37686f11d6a3b04799c52f0b8e137a3a1ce2b1c361bd401a85f11c4e1c6c03187428be33a442b58e310be21c5c094874728223cca38cd6c11cf900267488df7078a5a1c3d693f127ee1c6401880092aca5b2eb3c94978e8219ac332865f0cd2517cab3952300c2017402f8f091d9e392c73f85c5292e0fc415756c79dea54b475a556580624fdc101820526025594b3c8ef4aacb00c4781871b00c65a4a004c3c527e2002478854cbaace548c02e8f1f0af2393a004d6871d220f146fb93f10e325b1c74693f12d0e3a446fb83c50e32532c9fb84c7040608141159301005a014cab28efd1cca0024018897511225b32ab2c4c7006255944ba88912d965b3600396af03925b047405565a82a3c52a65c7ad27ee532cab256cb84060814115802d00a639a2ab2c031000e508c04981c900be5b04ab256c7806254ccab3952311aa017402f8891000e0724b608e872acb15e471d4719a7ee1eb471595650e32386c01a8f33112225d43d6874a9e673ccc04981c900be5a5a38cd565098e080c102822b0e1a4c040168e25005e014c70887191e665abc0e49697ad82385238cc88b11224b144ba8c41282a514c7198e310e321c743b68e351c3a1fac99d55658406081471395650e36018c9808e25006e5a4eb499452a7ef04c471453f19bee3a449f893f72ceb04c470b53f7ad0e1f1c3d68e910cd6199432f866927ee5594ab4945f2a463c22ab4c0312cf1559670d8e272a5b018ca9653f7ad0e1f1c7488203040a4c049fb8e251c62389c01b941500c65a4a9fbc20504064c043d695651dfa3c2438d93f6aacb00c4102820326021eb438b93f7264e3bd29fbc03128a625d4448809300c63a629f8cdf7078a3a74b4387c70b2217c62b685231d22118c22b845d08c20cd47978b1f167e5a1439e92df274e235c2f8840104fe108417a8b57067a2cc2797c12f0262383a795c66b0cca15ea787c06f17993c36062812d291d397e03493f6878b3a441018205078a397c6f78dff260237e4a99952325da381c4b7820504064c046fc86f526fa3caa72fce5f1d2d3a262b58ef49cbf3a44b4384630406115c102930105ea397c70d86f5006a3a244b7897525da224411f8f33073a07240e981d91c2a384476cc05526fd3a2610282032602386c37a800926fa38c4713856b1c51397e3858e5f0262081410193010e163a24448897500123afc04b90ce9d1300c41018201000e024c0e481dd03a601847598e772d2e3aba72fd5332ace548c46a92ed00c622444b7874b0f5a1e44744876d1e110fce0038e28878b3a441e296868793018c27943c5878a222c44892c512ea1d2c78792b4878b3cbc1e486f3078a4b144b79415256a5af49be871d1cbe3a247138f091e1a3b3ca1183f32ad2392a744ce891c523c54a1185791c993a262b5856d1c62508c7294e5f9de63bb42b58eee878b00dc37984cd123e135430285ab1d2a0f1409880070126072474480611db24fc472f4e89878a04c40498063000e074c0e48203040a08b4ab2827f1d12399c02c96749d13080474443c59c2238cc1e281850392078c04a805f1c2955961008131000e024c0e481d300c65594744d605030a0f1474455659cce4b0c72b532f8406014c0c14f2f879237bc6fe8f2f0e2a1c5c38c871d1c0e382c6fd83f327ba4b7cab4827f060237c46fc812d05a254cc99788d512523c3a797c03d0de6)))) (q (q (ReplayFast.packedGroup 6 0x2241e58eef07522cac5ca811703624b325a0cb111e22076433286691d02180402f954b106e3c5a588c9a71d02017c0e5954b10863c5a4dfc45d08c24c444d3840082a701640a98e0292470bd43c847278e021184334876d0dd6211441f87f486a3024c99b93ac82a7054c02c8e2882a70d4426389bf0e5e141402c866b08c6199422e820504021c9c19881530b0123d6030939127591c9eb43870108c6080c22b82050eda1f143c8876705ea0914115802c86a33a4402c93f7137e1cbcb438701098e118c22b865f06a21db43e2879105ea08ac375838f900e218a1a8c0311da20184049888925324eb478a42b985a2342a0f8c14b163505961018053078207c40c04059800e3a7c0b28e912d0e118c22b845d0e021f4402c82f5071e37bc70382b911ea38043938283053237ec19883508e4f381c390820504064c046ff803d08c6115c22e87670a0a14ec7868e051be21c9c19893e107ae248c70583fb107e20c46fa8e0d096237f42ef87b9093e36da491c7670a0a1774a4a8e09108a54ec6fe89231be50ae6703820504064c04231845d0e621cbc39693ed1bf60cc402983091622212415c4b119be6382c7008dff0cca197c3348e050bfa17442d785dd1a910e3e1c781650cd61994588872f0b092c461c7846302ca115c02c82f52d0e1f4438088f506a9267670e8ed71d9e3c3472148f58456080c10284c70a4a00b41228766871f0814101845708c6016417a93010ada29d41c74769806200dc712438f8ada0814101845708c6016417a930102ca3a4474b8e991c2e00dc0318131264a3a8c2b68e990e424f9a1aac66b0cca1612069c0d304be2cbc1a08b5a84bf0cf41a28b3681a72ca40698b4480b3115c32f805910c5034e1a58b3c80b3081410196870fa21c043c886e30dca00b4017838f01a60594748846308ba0164282853b0a4a0d5439383010662097c4228769162259d447a899c9623386c75f8eb7026229ee3909326933b024c000806303ba3c1247ac88d11ee23d47188e370f724f3a47ac88d11ee222c97682d12af20d4c77e87b91e011da67118eed1dd63acc03186ff2ad51c9e10282010b16049a1aac0590a4a19940b2866b0b090166b4387d1040a080c38087910dc61b94016802f0db20e3c06981651d2219ac23184570cca11742308843106e2054409884509620d5412f8059030a1c9c19a92df080206c49cf85848e4f15b4538872716c233e46d2834d16ad1c9e0948ea71d3223d474e4355ad0e0e3c06987d102ca3a4423182030cca1174230866904020cc41ff83550ada17f40e381fd1ce63a644ce8e9c86ab3cbcb4283551e5a3b5c72987270ed10d567978a7b0e461da40308e471caa1ee41aa476980ba258c3b488e1018a22447158e250a2a024a53dced31d9a3b7428a87b91a811da602e9412871f1c0432f86690a62562426f96b528c5034e0b28def2d0e3a446ff8e070e02118c22e865f0cd2034c12f8dfb06620c241c782992ce254447048df30bae16cc63c438f8fa2097c6fd835186120ae66fe845708ba383425887b9093e34f212fc45708c21cc414195852cfe4f8440a8053083e0f3a069ce070fa21c046fc8a7b0f221da406987d11bf22c44168825f1bfa115c22e8e0d09621ee4b52425f8cca19a414693dd2a7a21247058df50c0238142f08c6a81a737e437f82d1044e12f47038deb08c611741008dfb06620c24391957917f2317c66d88cd11a20a9406b80d30f724a644b388f708120d4415c825f071e1214235952e962337e438a87310e5e37ec700830900de55e494d826094f71bfc53d94e894fb21144314a7b8dfe0b4401e88d111aa225c49480e109a637c42b68e012d6a141c7024165ad0e05944df8701012d29d6b5a8a7194e2143c2858ef894e33bd428a8f04948700d40188e1a80131cac00449bf800e3a7a4dac0532cc1059600381651d3d23d6031932527850f262ed83c882cb1cacb43876d0f8e115c23182f50e1a08ac32f800910c6201c40a86eb0032551a004c46308ba1eac2b9832e800f5a1c231820308ae0814003800902ca1d0c98082f528a51d0e2b587430a2e144474447439c0214246ff41659c06115c23182050406001c2f8930105ea00242828e910402146428893f71e2238a47f590cf1e06089c16895330af2514446688d5029a39342f98891137e2c2c062805d1d022c44ab94009800e080c102800902ca4c042f8ce030a2e3bda0b2c009000e3a440b28e0282a7054c09341658406081428c85170a224fdc77b8f111c523fac78a90cf1e0613143db82d12a66234446a88f711220d4c1848ed1045a547c0168e8100aa5abc7344009800e1414748968708c6115c0b282f50be2146428b8511001238ac70d8e251c4e00d4385958909be15b470885c71e5e383c719805d2a9607240e5969680130f14751856d0f6e23d40048eb90e86393a47ac7b71d6a1d0c72440098f6e15b422b84610e165aec02a84df0b8e0f4c0048e5d1c721d0e16895332d3e5a3a004c46308ba15b419a813100621d0c1688e41018a017418580df1a4e23d40b3800891eb037c0b18a7114ea21ca3a1c7b700621d0c97695331c82031402e830b147e290c666816310e51d0e0988031111623d4b57968f06a638eca8f9684878b19ac332865f0cd2517c1e28f088be305947488def1c0e37e41e2c7b70e2e) (q (ReplayFast.packedGroup 6 0x541a796c81507a5248e101820512453c6e03894869e2f19ac33292d1000d3c06176960a9d674cc4a0f4e638e22547272ac1d9251138de37e83af294538ae0cd88889c4b0f6caba4e11860e07441ed9573266e0972706c7070fae0a543b34e0b919e4ae2704c05126b1381e2318457040a03a4076804f05ed381628584f09c0708140774e01809a039a6fec1451bf3011405d4df5840608141168083005937ce37f804326664bfa0cdc22911364a64130825d02061b140cd886e98f31bbc3a34b218be25a4c77b4abf9dc63c549d68ed095434a442514a779dce14447704a6f8a2e146477c4a4b810653d248cc8eb1231185630a81951d05272606f8b209383080c9dc49b7aa660d4eb4f8352935750444d548f3861250249d645558aaa195a257c55701c1054e3808766815b074c2ef957a8153001c7488e17025a04c471e80711bed001eb438e91000e3a6c15c81530152141429f8527015a12bc1408e171d2e3a7c74c8e8f025a1bcc7878e3d0ae63a8a257c0ad000e3a6c054853f0a0a3a4470b8a4b025a15cc71e40adad0e001c74d82b902a602a405980ad1d22118c1018457040a12bc016822b05ea31e44de44af9d36001c05485272d0e0ae40a980b5016614fc2828e9108c6115c4db8e171d2e3a7c74c86f3095e0bd447980df138112be22b845d05020a5c74784af1d2a01bc4e4840f04c529163db8abe91e73a3474b80430dfe37ccabc40a99d365a1c22b8463000e23cc02482f5148a025c15c81531d22117470b8ea301520cd4198856d051e37fc52540a980923a34168967b1c7a04b418580a894973a7c70b8e8d2a463a8a522d6870e12115c32f88629457291451585090a263c12522cef51df6143477c4a2b9bfa3c1a479c203040a23cc491c6d50dae00b2479d687000e3a6c15c815308c6080c22b8205145600b437188f30fa20a6c49148f39c2e08141018a2b005a131cb4380071d360ae40a98e9108ae11744798097148a0a2c14084b114962d846d782d11d7a3acc7638509093e2a82525cdb714952916231845d066259ecb428a4501be29da479ce17040a080c515802d098e5a1c0038e9b0572054c748866b08c6115c332845d058e0bd4140829714de23cc77a8ecd0e3601bc6fa82b91d9a15cca708e4894df131c76a8f070e5201bc537857329c23942537c4c70cd6118c332845d1be923ce263846308ba37e4198967b2d0a29bc2848ecf1c963c24a0b87b711e65a3a6fcc4c708c611743e38573065e37e42848ecf1c961c74a754dfb80ce504a6fcc45708ba2afc5378345095e2a82515d687000e3a6c748846308ae1174115822d05ea025c198967b2d0a2a0a15cc70b009614cc27141539d36001c748846308ae11740a9822b045a0bd450882b905a228acb3d8573066128ae1168e1d08ba599c707830714290ae61158e1b01be28a20a9c45708c6001c0a9804905ea011c0178dfb1bf23a6c74896a11c2e3a5c72c82d12a66234446a88f712524e9474e853d18ca5ab42b5856d1d4638f43db968e82a7080c102802d0daa131c6fd8df91d363a440a98257057226ec5158a271bff5ab474b4a2b8b2a28d43e08eaa85733a6c0038e9108ba04a405d80b70b1228d41a782b882a7118c22b82f502a6385c06f8a2a9bfb141c78e4dfb9d3e37e674d80072d0e19ac231866508ba1c043e8853f0ece1cac398872f1beb0cc4b3d85849be74afc2694df1805a131c2be4def898e15ea6f5ce2d05a23af25b0cb611c4936de755849f1d2931e663c8e169b5f19ac332865f0cd2389c168945e9a9339441838ed49a8b3abc1838e409a531db43e28d278e561eaa594ceaf282e3af2054cb290152317a666c7c50f5531e61688e8c96c30b4475a4b0588c611741028201024e15e419842b9a56628820a9c203040a2844509802c80b35ac4aa6400780b2380c0a98f0300c631e474893f71c52001c789866b0cca15ec2be8b0527b63b445b082b9219d2c1602c81531c06001c5828f1298f3080c1028a4326021da25b0c2830b892d0622b865f0ece29f41524b05ad6a5a9a393cebf1de6544473742b9a7ca55aa0a9c0071d3e054cb43846308ae1c0415c876d0f8a1c9c14189228e4f1c04263876d2676118433489531056147e40387f487e708b439342b982a6016474884630cca117433482b9051a4b0ca7a895310924f7419a86012936380c9fb8f111d023c642f081d308562c1215cc1530a3e0ae402c8e9108ae11742588e030cca19ac2c0873d27ee0d5c4df92df022e3bbc78d849f16b90d5e78885151ded0ae615c875f1d2201641f993f7057214a422b845d096238a477783570002077474e4357911a23dc78a8f1b0f72127c6d780df06ad0fce02c8e028573016470180590cca19ac2c081531d224fdc15c828316810ae6748805902a64e9c28f82050406131c116802d005e118c22b82f516c2269c70b83f3057231e263eceeb03ba3be263cceb303ba3ae21f9c3f311164bb474b95791d192d869fb86650cd6160463c8b611c2d31e622e84611662045c966883108012d8616890ce96b739ac0ee8e62968b0ea45d64b41a9ea045c58f4b118cca19a414692c3107e180228fce9100b2054c22b8463040a080c98082f51c064fdc71486650cd6147c2c093a7040a080c263822d005a0154980802f08ae11848678e6905a22c4478881d91682) (ReplayFast.packedGroup 6 0x1bd411f8791075e1c2477f426da58a1bccb3c8e671d6e55c4620891f1dda3c2c4238f0483e33a841028ee100c609b40f88093111622449768975078a03bcb5f937c878b3a8416382f312aa3ac20f8c20503e109b60318205025209b401780e884db04a410280e902520f120b2c10302ca04a41368ee100c64d6401783c58e36013c75880ed058e13c2136c12904da018c38d83c526b203b4017804f058e3afc278c955262613c21e2c71b0f6e0f149ac80ed005e014402782c71d6a1bd4a6643c58e36018c438941484db3c249ac8e0901da00bc0278ef5058e3adca0a92f112a90596081820304020594116826d078a59e478487170f6e286ca0a86f312de25d4962889109aa024c00085ab00b6017c0e48e7f037a0fc477681d7278a399a50dcea10406081477a84c500a200b41f1805b2a55258616380ee86ab08141aa80e901de04ec4acc2f3219d0f161168ea1040608140178003006e00d41e287b707c6523c1aa807b005a13141a896c687c719ac332865f0cd208141a8945e878b08141a88ebe86ab08141a88e4084db040c7508205164a07c6017835482cb040c750820502ca1c740f88ee104da4c9c1aac0351d620d4617980ee83e307c40b2426d805e4c9a0f8cea30e3a0184995416582063a841028ec91d9e3b5c3db952d1d5e0bcc02780ee82073a8400380a90022016c0b2810300f601e4136835506a207c47648e1d1d9e39e4018871b01263b444448891260625d4a0d8e6d2d763b4a0f8c007020601ec1368ea102ca0d541a8807900b602a438e83c50062387c7138e1503e238c478793390de2388c41d8e32878b1c74003805b0152024c444929928aa0f1418493271dc10f1638e80a9264e3c221a8c00700b602a47738e2d1daa3c94018835086ab001c00883c507c60d5478343e38a222562136c1030ae6001c081807b02ca02a413683e31e0e38b476a803127b50f8e0b2810304da3a843b6800700f201ec00f80210152115c32f83e30e364c9c01881f10e66062a1f1c1651e0509b678985111e0507c67168e151c3a38d428883e282070594003805b004202a4750866b0cca040c386826d1e0e3b847258e27018a2564a1188892532226ca0b8ecf020a0c041858f090eda4cec0f893b692b3141428b92ef1de909b6003805b015209b4288871b2a521c6c2888e0f269a4f72136c00700b600440548ea11dce38b4728803106aa024c444929904da3a1403f8ed50e52258a136cea11dce3944716800700220d547868f250eda02a402d8031012622249818165003e008404384570cbe06344ac80851e521cdc0c541f18f8e15f2081c165000e016c0548ea108c61174100933f14860f14049888b11124bb4981826d097e07c4180832f04de0cd403f826902063b9c75e8e2d1ca23a14113956b05a2031443986b717d206742794103897e02a4003805b1486024c444889b26064cfc38d84f312c2390470d8e77018a040c0ce819f143621ba4b0c0a9000e016c049888926061c6c27984bf1136222c11389611c8a387c73d80c510e6067408149618e363a84ab39513292e38a2136cf071dc236bc4aa8eb683e307c40548a431d4205941e29679000e021c154826d00fe02a402d8a431d4205941e2809311124c0c44592ed003e3b9c75e8e2d1ca23a14abc956b1e1a256477d86fd1e4a3ca44b08f26878b4cfc003801114ee0f14288835586aa3c4a1e2cf071c4e145c7818ef528a60f121aac5110a1e142c78e96bb1df507c60b281f106a92d8672082c51d7d2c9653b8ee11dce3ba438b932683e3059452180a903e229dc77096791dcd07c60438165290e3a843e380a903e24cfc054808702962c920b2c1651d352c9658c834116490596043800701060594154845d00fa118c197805b00223a842b593e516c23b547578ec91c3a37ac76653e58a36362a5b0c00700b62d847748f251d7e38c477e8deb8a2e559a5b0ca43267e001c02d80a90f362384448809327ca0c4c62f93c316c2145c6f553c39dce145c76f479b8e464eb4130819b862639120b2c00700fa020c040805b0152021c9e182ad033615ac6a481651dd23b7c7648e451dce387c28b94fc82cb05943cd8e531ca2390ca378e488f374f744448891253225d4736896b0f363c92736ced51dae50547664d498a364bba0b2c50525de1da49f28d490a2e29bc7668e7d02ca25ac73288e111225aba6a4d3e50ed238b47428ed51a923bec06285151cd94f9672885171c91066e003808300fa020402d801101523b8c9f28e4d0a0a021c7508f130be214647408e291da2579c7888031018a0c1c2e4819b1cd22224b574e6d83363c7444481652d5e39b29f2c05b010638ae040807d1c9a3a047148ed127ba00c406283071c554f76a118e16a7874f0c7738ee31c3e001c03e8e4501063b2402d93dd29fa15ac77453dd8a0a145c9778edea787001c03e808327865a142b593cf9da20c1c72653c388ba001c03e846301060cbc054808703e126764ce8ec8a77313e42a252c3809e4b0a9d2c5250b014e462d883ad175d4cce0298f00a6630bc407652fd8e16131475c8519045a19ac10186650cbe19a410280551bea00b4a2f807f0e3639dc0e985df283624cc96b92fd09cd270602a89c0a64b06c40fc52d183c202da961c70d05e60952959c139027a001a7f5c7d30e021e42797c7d30e02))) (q (ReplayFast.packedGroup 6 0x1c84a9b8e4287c7022c008800700a2040c750825b00c21c6453883e300120594b42874311124a649d682610e523c223a1c011000e01340178093012a04bc52181d91c9d00263e8876d00110f8e008800700a2022c38c8a7104b6013c75081030e02021c1f185450f8a1cac5a04719ad6a040a1f1c25b005e00440b283e31c96503c72943e380c204bc049888925324c0c9d693491e110596231845d0662001c10282011e5604ec093408b8206021c750808b04b6059474d41f18eda3332045c1030e5e0044003804f009a0144750846308ae199422e865f08c219a40458e8f03e21f44292930b0ada232c0a992cd051a20c41e589bf0c0217440d883e30e323ad47758c7d16891c661e08719025e393a1e0c1d925cd07c6747808b02060044003804f009a014432f866903e2174477b8e691e220f042d7828d197d1c6677c8eb91de217c637f95708b9b1bfca7344f182e205a457d43e38022001c0268e5887833bdc73490cf1dde532478841f18022115c2309311134e14a442483cb137e39a48678f191d023bbc1d483df1ab105963978011000e013c10186650cd208043e885252616054c152843f107e10a442481bd0c01022e081872f0022001c027804d00a2021c750850502ca145404581f11da23b4c3e88153061b212415241f18a2a040c0088505273e1cbc003804f009a01440178ea108c6115c22e846103e21f442b5856d1196054c966828d10620f2c4df84011c9e3ae47358f1f1de206c418583a903ae2e7a0f8c3571cd2433c4d388490dfe3a0477796af119e539a045c5150a0a4e7c7508129025e07c40458e6883e31f442b685990c56393a045c08b011a14149cf85db06ae433c98889a70dfe3c64740815510923bbca7383df0337233445781a082cb0044003804d00a23994766819b02ca04bc1e08ef6833707640f88ef882cb0044003804f00a23ad40268e65020614149cf802f08c611740b28357162215b44658eeb1c924b341d4957307ae55020b2c9a71cfa017caa588431dfd040e0438ea108c6117408181650a0a50fc9e18e9f0a22145c2f88a6f1dea066c008802f009a013c3a18e651d6a3bf42b683350dea392402e812f03e2023c47a888b11123b3497688af0e7a4e9c966823f11ae176c1eb8163034239f20f8c1c903961c620cdc4c71d4208146fa935901de3b3409d82c705e61c747248eb512c600d494d895482cb3a7c08180871d4208140b284c7033600bc01b8035006637d40f880ef0b9a25620cdc1650206066c186896b098e13a46fa80511d123bda186c10302ca066c263830d1bea0144026804f1dee3b7c77e87b707c604bc1e0c56d1c910c36081816503360c347508203040a0f0498085cd219e3c547718ed10dea21c21e0cedf1d9a13c40308edf1c9204bc1e080928b9b1c2ca8d43c19dbe5a1450d430d9d42033c102801100b6020c03e80ef26b21734179812927ca3ad40498ded1d9a0c34724419b82ca040c7508205099a0f040cd801100b601f42e6856b26b203bc09482c705e6024c6f98eb11a8a286a2e6cee30b9a3b420cdc3c102ca066c4b5c56b1da20184592856b0af21736726812f2d0225aa0cdc3c10de613340b284c70206021c231845d066217347648ee31dd201845ad804d009e3984154955d1dca148c2b6819b18ed2d6e101820526b200b4077812904560b1c6f98eb08b9b13c4b4285cd00ba286c590c12f0125286e4448891253225d4a2a8e6c8b9b390c2e6887180c22f32278c08701e62c142e6812902761c5c3db8ed100c22c821e0c165098e040c6fa804d09e23a4409783c11cd215b471c43c196b604a42638df5009e1cf404186f3025e173450d87170f6e25bc4ba945725da22442d783c1012a03b443882c70ada25548674b5b8af215ac7718b29825e393253bce412a06393a521ce61025e38e2278c10302ca131c6fa804f009a1bcc2788a431cc239a4a0a856b1cdd290e0b284c71bea040c026804f0de613c40438a431116222496292ed253222bc26a891f14ee15e42b590cf12aa0b1caa24b258ad63b8a53bc4c71bea013c379804d010e118c22e8a77066a292c96682af07e22c947588171047d2c9639e887101061334a0a932f1e2a4fc429185db274d29de27480f30b9a50549694a43898e37d4026804f0de613c439e8093000201740ec88710af2286e2e694151d2121c602e8dc31c99173633586650cbe19a4b4d92f289e30044100896f12ea4b14976889109aa024c000805f03920f0472b969d2d822d6a1e0c3c12d310f8e1008eb51cca1bd477e87170e8e25bc4ba92ed11224ae400096af1dd60724b4e8e7c86ab31041aa43c182d608fa1aacebf1d8a3b043b687eb0e124cea136c0611d1d07c675a8e650e1a4b0c179825907820ab20b2c1031d4205940f8826d005e00dc01a803307c63a84102835501de0bcc8678eb51cba1c2c27396bb0b9a3ae497e8ec116524ca44c2426d840a09b4278812901d113c613696791d4208147819359027603bc72582c705e6017475b8093119e2552136cea10eda09b40278011058e039427892ed12aa3a32278c3c5125e508474c43c5840a0804031806100ba3b3c725832b024d09b6027804d00a20804076812904da222c049800100c6018402f81c91dea399c75b8ecf1cfe1bccab8969d1dd909b675092ed04da3994b638eb50f5a) (q (ReplayFast.packedGroup 6 0xcbc1008b1b15ea2c24591819502cb1c9c73d40a984da3a84231866508ba19a41ab8007015201dc03a807100e60cbc2ff81650c2a1d0c7708e7b1dca1c642ef8b5e8e8709b41ab80070152117403a846300e20cbc30a816500ee199433480730bfe3a8410087190e4e2c7c0508afe8e4f39e41838e3a8e3328ac15c83508c2b01dc332866900e617fc1008b3f16362d0c58680a10c2a2be20b2c357000e01dc750808b82ca01dc045432b8dfe0caa1abc40726b10c3637f804306ad09b6136830d00ee134e203800703e23a6a1aac0b9017607cc153430d801237dc203830d06aa134c003866b0cca15f408b935889a708043358665040a15f4959812686ab3c6c186c40706aa5ad4750846308ba0ae40f8830d000e01d4038832f0e32134c748471980e238f2269c0751bfe3a3ca6a8307013a2cfa1aac26d0a7a0d54203c011008a001a1aacf1706aa4d62195c04306550d56335866506a90d5e62083af298d0d5609c857c86a34f3c771426d801237da0f8c14526b1040e02186ff25fd022e335866500e21612004cea10206002413681f12d6a29c404596a6861b04a414cd359015107c600481031d4219ac231866508ba131c6fa81f1000e01f419788710b02131c0048df503e2001c03e8e911d42040c22e8463065e21c4b42808104da118404582991d9a39e428a8ed3107a21242038edb1d960f7c699429982063a4413684c7001237d40f880a9000e020403e8ea108ba118c197887101161c64380872f0a0a1f4418687672d0a016c043835106aa0a645a0435586aa145477e8c7d11e90d567418e111de10d46054808708ae117442484b1029636dc59e430d9c92390c7298e3b0a2a23d40e88e4f1092391a0f8c4c7001237d418681f100c20174768856d1c850c36094935883e309b42828ea1287e131c0048df502063a4404384630406117410281f10ada01f42bc8ed106ae3c540168331061208ac1868a1483e33a8426380091bea040c397846308ba0cbc0f8866b0cca160413685051d4250fc26380091bea040c3978e910e02021c10287d10ece03bc16382f3054a212474b85151da63c7c4798f1f0f723c82136ce9100123a84081846304061174102826d0fa2022c38c8351098e37d4292856d065e15acb428a6b1a8200b402d808106aa4d640778129058e0bcc269435588ba118c197968514d229b405480931116222494c889b06aa1e6c3dc8edc86ab19ac332865f0cd238c476b92f32aa63a1a136c26d06a30d4474c426d86aa3a4400481031d42131c6fa93eb11961da4582812904da3a5c2638df5040a080c016822b0e4e00dc049888925324eb42bc87428e4f1c9c7664769898e00246fa876900c20174721476988ba131c0048df508c60cbc7488b29040a080c465802d06aa040c75093eb0ed21f144ac8e491d9a0c1c46b8a6a92b300242638df502063a84115845d08c60cbc3978e910e02021c10280ef058e2d046f98d4511af1d9450a4727840a1c9c75748cb86aa040c75093eb098e00246fa8e9108c6117402d807d065e1da4438c72f03e11da65948ef7157e00dcb404743840a3afc77e872792c237ca1aac0091d220d4400380a900b600847818df51c550d46081835106aa00c475080090e3238a21a8c355006a3a347508009040a0d4238cc035006e0814045876906a23ad2363c2832585134e74b8df31d190d56004835526b2018c094809311164bb475093270d6e380c16382f325fe3a321e2c02126950d56750810306aa001c00f87010e5600843b686eb08c219a428f801f0e5600843b684570cbe062a1aac0630152024c44792e311124c0c94c888b000e12fc74880091d42040c380866b08c6199422e865f0cd20d5419a83c50e6201fc99386b70d8e1c8471892f31d0e55ac0628b6110e60a0caa3815504ea0e7439383d703a2104a1aac0a9000e01ec1aa43c589d22674b42956c86ab4f6c99387211dad0596380846308ba1db43e2872b0ece1eac0b2857304d20cba0b2c66b0cca05943d5432b89a64afc97f4165824615f2045c5311b1500267488011000e013c0268051005e040c231845d01160024398816506560d5419a8277051a0f1403187190e86075c438809507c622249818b6090e33bf4724812f29dd1d0e0088007009a00bc7378a4314f51c667798e4707e71c84a9b43e38b9a075c9cd88d4878b3bd47338eb71c963bb437f812f2ae10d56008800700a20134045816502060cac1aa83c501da0b1c027802f1d3a396474695031d2d0f163358665027615ea1aacea10206022c004816506560044003804f009a19ac332857b0e62115c230820504021f4409d853b02a6210c2cc812710920f4c32082671d563a5475187b9179d0cae008800700a229d20b2c10300121cc40458011000e0144750866b0cca07c4195857d06aa29c4750810300121cc4332866b0022001c0f8832b01160064380857d06aa025c07283c5058e0fcc027804d00a200bc3a1888b25da05947328eb52a9a3baa0b2cea10206002439886650cd6004400381f10656022c00c87010afa0d5404b80e5078a0b1c3c9804f009a01440178165025e29dc521416582ca37cc75b43558a7651020b2cea101264c9c44586b70e4a4b1497692ff1d6a0d5472e400987c6022c750810302ca002476841658022001c0288ecd1d9e142c0178ed702ca) (ReplayFast.packedGroup 6 0xeec17b52d9a5b23bae7758dbca60356cc25852d988624b6297ec4e72a62014417a52f3803200ac0c152e7892212ca40fc479103e1e3c43052d9818211e4259845908f220544b182ed07994b4e06b8208a57f4e942c252b38f4a0cca405c5a51052202c3fa52a98f0a4f7a948d0e907ba440a81cc6330c053e962848fa49e670e441fe4f2b899e4882794c22100f24a52793c11b04393c9632c865d0b093c7e27a8f1d8d2215ea78dc04501713c660098126816f4e3c03980b69e2f23f445b4f158c6607f2789c07303853c4603f940a9e1b01d49f04f0b80ea4fea77dc35f0576125c77d4f0980fe50c2783d4350bfd3c16b1492cd04e601fc3014f038902103c2514eff971e103c64b4efd88f657a2779c39108f6205477c8ef3079d3bee3d292d89df311ec40a89630f12295a77bc78d12c53bd67fb812b20713bce1338a7706ca1d840f082ac9de31a4458f4eef903605fc1e84eed8e6620d2775c8151bb211ac47988bd127a035c21b912912c637843bb855d099e33246e58ed38c863b4a774c34f1bd13b9e3af854a9dcb0b0c9ea4ee39d2e23ca770c24707953b7e12383d09daf1a0476b4edd81ae4a1a76dc46b09413b5e2358e6d11e629c46884ed588d623ca0f5c1eb04413b4e3b288549da30b042324ecf89ea15fa766c4cf0ab93b2e32181fa9d9322e41a4891709493a3e1188e8e9d8b06ac5374ec18eee536a75fc0f304393af615f8464849b11e4126881907993ae60d3944c824301c405d411b8242046a75bc48b04313ad6091941c9d63080c1c992a89d5f18c40fe4d97823e365a751c24b02f60f42750d19b21620f6c9044e9f81fa122c7294e9dac5a3a6e47588bc9d3301fc13b4e9791ca129272bc1a914dd30463b183651cad2f7e241848518211e8e31787a296f32f7c0cf8b789d23117c22a83cc9b2f04640164cf3849202d41574bb99772365c0ca8c2c8feb0e543fa4a57879a0f3c029825494ab295452b86ea973733cc2078b9a9d1f0e4c0164e89a51e0862743c34918d93a161988e7b06690e0621a83809d070b0419c4e81a562522c2324e7f890a12046164cd986860d2466c4e7d809e533a73dc07b27c139e647284a69cef0e542324e6f898a131c2a14e6d91e63742417c82f07a537be2648dee9cd74a4425043b788f20edca794e6980a2139a733c38521ed399694d823a9cc30d3c1a48d1e9cbb0edc2324e5784ce02d41564e538d120862728c49508c9393e0c681f89c9b013ca5a4e4b833e392634482169c8f05fc2ea492d86e224b2722c94f1bc9390e1b2879f0fb5390637587a104e20ffa71ec3911bd920be22f82fc8f4320ac41786ea8f3b1e743d086ea9c7716243f04e398d22160271ac2bb05ed38ce2c487d88f4713d4301479f8f3e1e8c3754e3189165602716c03f2a950c5e13f83168e4f00fc39343c18a2a0f02708c0611c2131e638e8c789c570184b5b4e298a1e5ae2713c03b2d51388e289955c9c3f010ca604e1d80d2500270dc06729f938562849472944712445114e0f8de25af2052c6fd0149097e1a1825e9c0b018c7024e0988ee5892701c6892ce537d601996ae924b04b44924df188de56da6f6c4792bad37ae28c949c9b8700fcaa64db78e0a54226d7c043297d356602094c487db056c1f64d4580ce4f2a3f4c8570fd133360e6938a98fb11c457f496388f6258a30ac0770c2931de0a393309883010ca874bf180de55b25e7c0812d812f361b195dc96c31cbc9f14b5f8a2a4f4a5adc04118812d160f19604968701cc9b942e985220ba25a0c0812a3d2cfe248941894df1a54537479b8e1a1e6a1abc70f06ad2cf62638df49653015ca5b4b25853655da591c53928d92c7e04193a69623015c9bd4b0d8922593a582c6730d412bfe33d966e95f719eca14966e957f19ec25188e52cdd29ee977943f05e929de133937494eb11a41a484a094e319e4b2048f38cf623ca537c497024a0892536c6850cea1a7a535c1bb28d512e625c821694d31a240ca82169487184c3514a2b869a4052511c3730969286e0798218937f1a544d1c11525292676249958692d7206caf04963902a21824b0c477092258924acc4792b6a0f32496c479086a090cada95d691e7035c10648d78ec21f6a465c075050e02ea438c04905263c023cdc04f05e609623b4c7092d911d0e01a86f525111c9e2d883af02e51c6602693512a7d19ae03094548c2b149c6fe44d3a58a4bb4496435780aa52021a8c075051e268a136c52d28d907c602186ff09a90596039815703c2070a052c3af047d027e3858f32813b0f6c131408b8de6144c5e64009801237dc052808b00e24aca045c26d1d42027c28284d300ee0274266808b14550276750826d09a601dc3358665013a3be415c857c813b3a8413680a5013e134c03a809d00e601dc0f882b902c907c6332866904da17fc22e8463065e3c0c1a88e810bbe31ea0b2ce971d3a141c74c409f814a101c136866b04061994102809f000e07c40b28df11d2238f422e822d2cce29ac1838e8e8533080c1028a27144600b20b2c4070cd6080c3328205016637c422e822d2cce28547478e3d060e3a4204fc4630cca1174334820100ee027c03a8073013a026c19785ff18ee2fc40b240a5880e0294054d359000d0296054840704da1994334807700ea0294051807100e617fc14c845d08c6))))) (q (q (q (ReplayFast.packedGroup 6 0x526c23582491af6125406b88f3117a22e44528917026a1284079965317e53806208933f1be13546115822d054d347e319883110a52bfe57f8cc89a2310942584d018d0257ea66cc1711a012bfe11b836d092211d49ae4237846e348242bc81327850c562408d9a85bb18f40fd42379992215c18a812901aa08dc07682dd044611c4124833b1af636f473f8d9b08162bec6ec423781aa215c09480ed046e0b767e983491b7908de1248d7b02520c5406a80ed06ca099c7e8833b07ae11c46f48dd915fe19ec3bd88bd1fb628ac475859900ce0b742828765046e098c7ef4c39854e4d2c1564bf39b7a10445f24bdf9026380253ac0ed1fa5215e18a847719920e8e24795fc862b34846a9885717e60e8c66c8249062a35ea1d1c129070a33640948e930566092406a8fd326d2408407e8c1f18722f7c1d1891714ea11347f74bf38252347c0768d1110ae354c1248d7b05660cfc9ba94a311462fcc07e813497e72fcc1bd8fd29a3f38841a68d1f1aa138861248d7b1aa60acc42b93752946228c62d80fd27be376242bcd2110ae354a478c81327d521ae2cd85b690af092442b8d7a90b3204c42f48579c42525466c8315a93636f415994a3122e23c406a84710f5a04a425084a51fde22f422688eb10ae216416c8cc915ca2ba443582370ec226bc96780ed1c5e1c5c38e8314a947035445c83a30c9659027f7c0d508e25904103864b121538861248d7b292a33647108d5329360acc06a840908da3fbcb2082070c96059c1d18be5122e29d421f8ca29fdf526c20488b9122e3fba710cd5302520e1466c8e2092170ea41d0890b05b13fbe53a8dbc9c43526c15980d508da04a40768e211fde1134a4ec8f31bb11136236844ca937120c6de5497abee3a6c57f5495a92a33229cdd39b1aa5525621d847725cd0e8e23888b911d221e410383a305b1523e1bd86b4a9171d9415654818c7a173aa39c99d08be29daa37c7a52c754f8e9f188baa7d718f442a534d890229d2210c4210181113645b88bd121223ac226534b809258ca226c44d073e0b62227c2c9089d4b66137832ea1d70fd41974eff872e119277cc2bb254e0bdc0278ef38e0e095a404c80926ad3b8641881b1129e292c81c4edb83621a449d54ed7902e2152743c46f0cf205c41054e6d8902128a725c4891c95380631e884e9b7722e41054dad917623ec1d84901833e1a241f48901042d36161b4934e9a034af41da4b9b85f60bdc02794de900b009400b80e88493201420f8e6d100a361409492d908f60e442498d011736344470b8815049221826c2c12925b239b423d88050722124c6808b9b27d651bc1c48d111fa534065e380e71dc208147004bc7809e01341e54b9b973639b440292d922520e4423d8815083e3be41e783cd14ee091c88d4b9b9cda4b64402841d1de52016736822325b251bc7438d0128e620140948d111fa60e2421a8fd517364d2c96c8d1128de20147368bc71b0a36ec6d6867b0ef64d3463e4e87902a51cca37880508f639b496c88631a223a1c7e983651dfe328c73f8edb122e22e476b4e87a8e64b64688946f100a0cec74384351faa43ac5cd547382524b64076546f9cda51b62478eeaa8d705a479e545f891e0da49654eeb88f65802402d45f1dd51ffe40286bb0ffd518e2678fd6a8bf39b4768c48f1c1138067688e00a8af11a416d54558d2a4ab2a26c58509ea16623b7c76f0b0951060088182a7970f3c02983cc9c0338049e554318036004407553d7a7aa2182124d3d7079a09243c84ee19dc2039c1028464a83b11ec41094198d02219aa09c045119543ae8758d9aa81f190c2a6540981e64caa875cdbd17ca0d24875532ba6560ce2959c48109413c1e383870307a1398627a86911e0d049609292b29a033984680834d1b753a1e7438ca298ab06640c98c54a803584c19953518e9e4d429fdc2c12c1d4fde117822d06614fb675a93ec836f1e9c3d486ea836706dc0d9802ca7e31e2c03f832ea7db0cccb2f826f00593b8622f82c101ce013477053eb98da0d34663478b8f160cd2688c0d501ae344271dc7631c752e6e5cd8d00a7cf11a425248c7918e4f8e45a81dea7bf036409a53dd8b0215fc2a895d2a7974f2caa783caa7970f2c38883ce9ca324e44a1855b0ca616d269dc3911ca1336666c93cb1a754f561e6870d14ad4f4e15382af00ea4b7a489c9130abd4f2e1a1833f1a0139b623d8815225221843bb8d53279611c406a833f056639b49e7ce9b05bd4f2e96c8d209dbf05ec76f53c580f206f29e1c62725254e9e3498224a74b190c3af8854a6d34da40089364a737121c6cd4e6d88e229c4736487590ea025268fc347067e347a9c5c7610fc54dee74d82d8a6eb122c62d4ee78b123b9a9b9c8bd11d60b729acc1ff03ea18cc0e3534b97ca103c6cd50eb881e43aa96cd12926961e1c3c7881525b2332421a82431bda0f44118839507264bcc0c186eb008e1d5415593518e7621329a6c8b7117a4a3c49e855f0c9e088c8178c38a697205496c8cc908f2219c3408435048611e46f683d11d220e4c17e804d03054cfe47284a2a673166489744b98b361a2425c533185760d6417b44a9895204da985c67926154cbe9b4801126b54cae4a98584a653069ca2e4eff9dfe328a988c67908d64c2e0b4820a8f171ea49f0832e835b06b43c543bb88be) (ReplayFast.packedGroup 6 0xb82949c67d0c464a4ab52c43d27495a869ec8216ad3f37c49ec8a688d5b161c356569d86964f9aae3c391083a571ab37c8152cdd59962b186a2a38311bc1054e399c7215fa8ddd1c10a2e14448dd52d38cf64b4a769c43f1da530462138c109c5300d4714550f88fa543aa09c14328253b7e2198ede814b00fc0524a2388ea288a9fdc46f2cc93b9608e93fa8f4f1e9c772569b88c600243bb845705f5584601a90ce91b301bc46c543380d250ca9cec4bd27392bee2388afa940b0204b0849df940a184c4ef568588d65a12650cc9d0c223282b4cc483090234cab4bd6970c3a186465456979716185c5c4569588e208329fcc1b127f15a4e3438bf6ad17190c31985029ddf10dc7774ad58c22185c56a568798fa33b2b42d33f0419049e0ba8126ad071a1c3428c58ad031c3c273555381fa554ab3fc687162d59ee2428a68a62f121498b5679963e15fa75bc0fd1d6d59d634885feaa8b1984aa252f79cba1a82810c6872c893ce64ae86a09e6b408479a8f3902623f1271cce390a050fee1fd85fca3fb4bdc3a251cd9f1614247c651c1a382142c8e651f1a3e2142c8fe52a9a55232a43058caaa553185c3088cb8905f20bc2704f878dd60afc9544f8188d622027bfcf871efe14247c056738cce19742e9567188e2082ab37c47b10cd598619f8d04acbf0d0c1a48cdcaca7369c30b8db4ac9f116422883cc894f1a8c2b184a697df08ac5f756278c86152a9a7c473269d589622f83911d09584e96682ac82f3168c0bc44f789ee1cfa69dc2011a752afe2388abe9377288450b83431375582e067960588d608325f7c22f05ed2fa633986711b512c265f78be9161158060318e14abff1ddc00441278b4e049aafec6730ce22d92afdd2ef09be406438783d0abef1bcc7874247848e01541e855ed9b62035c5ae55e7abce2f0c3098db2abcf18643058bc4abc318646da55dd96722d1c19e8b5c905f015c4175577891634ca1ddc479077543c6abb90f0abaf1e2427355d386fa0542adbc27b0bf956d6115822d055556261159588ab671a1c4438214938756cc4e1833d137956ce1a483431481535e63e8bfe82f30e4c0bc41278726535a009c0130022049aad0c8b90419562611682a4ab0f22e463e4e698e1639a279ac12f025a3cd2ac2ce07000d409e8138fdb02563d82ac0c077009202ea72ec8c3042d0b8634382e1042d2c4e06f8b12877b0ef472e557b99da592c5a8409d80d60272417c47900a2015441755779fb604c47b055718a061b6c2d4554b80fa1ce400385030bea15daaa3c1ab0c6217fa799c07900f63cca5f4c34917d134e619f8d3896372c6c63a954b18c52c6eaa38b1aaadb2c245f7834317d555a68ef8ff505ae455aab2c687090a557635088c304310f9e24083e6aaa7122cb4a554f826223d2aa6d1b3230e0c24906554b867e2c72222c687090a1112aa2c6670b092c6eaa28b1aaa8f0d241a18c5e8bcb1a142f25545867a2c62aa0ce872a6f4f64725552f822a5942a95c01d00220622a94c1152ca9239663e88e527cd21663408858a6e7037c3bd937318f9547e24a89beaa3b121462d549781be1deca4b4bb997723322a84c2710f520cca6d6c1711b5a3a1a5dcc43b1771268e34a849113452ee65dc80c0a78b099caf64bb9846e0de45b64b7996f22ee21f1c03707c50f1695e83c50dd53c660388f190171328e2148267289e267264bc70d04b13156a8993c496f331545bc4c89992e32242058ca287ef0fdca8450219fa63d640959020aa37537c12b870d10c1544e011801d024d0f161e28027024d543e3c7881110c154260ad95078fe20e6a480c38d09122402a81c123066553d623794f4a9fb10fc0fe54f58cf25682a79c6810b9d242e0799654889b1134485820e8953035c25488f2a94b1244a5254e788ea56eaa70d6270965536eac895ff10c1535623b94cd891a3442a65c38d19b1531e23b8d00a98b03cca0c54c1887e213aa5fc39714ed021627f8084a96f20a42d285fca96b20a44168784a653046c994802ca63b1ce498e54a382d658daa4ec4891b35526e159846d10f1525629e93c6a89b1b3c38693d294ef10a453b544b8aa21e42a0cc691289a38e29f5c40d07694f7e31792baa78718bc2cc43a591d221e41d282daa737104473c8df0871f11f41c75375881639aa9b4c47d08c94cc621f8761055933662378cd91d0d4af6012801f024d3ba69ec8df087d310341f44e93890e56a2722c64b1be12bfe95e8df0876711bc0b38dad1be108de11b8aff19923a4c6de82491af63ba445b928f1c8a366c18a840b071a0eca722cdbd06b20aec133899d0852088c0798c5b090a3912774c2491af611bca4e43b388fa09246bd846f117622e447d8917076612843c68ee89c8b08641098689031a3912749caff046e3a4c66447f38fe6169c1cd43b388de4cc411983b1076605c43fb94191bc14d2e3c68b9b10c14cbe1cc83fea59f1964a2551db8a4e02e2771d1db201a04c47d94e93891e11d41ac935c95ff332457f82370492354c6bd8c5b08de03f47718dbd0686376474980d711e60dc445e8de9114a3fbe1a381349dc74d7c11b4e939aa6316c07e90210252376406b932f1fa52fce2358ee295ff354c5f9939b15fe09246cd8d7b1b7a11ac20583430942245c45c949c9c4322e47434bf395fe354c6ec8dbd0686)) (q (ReplayFast.packedGroup 6 0x20fc41b883d2532225c6478f718f621efc6548c9b1bf20f6c79bd0931f16421a6fcd1810ad645f2647c72d0eb632b4a3088311e1a1d644d084af18ca1c647c687050e021c1c41f8837107a323c8c190951952456c8f48cb583aa0f6c1d58412991f26843d98cb5191e43042b590b0996b466c2b591aa991f26840358c8f07b63a842b59214991f323c1a2825c912f226c94c8c65095e1cb43ad8cad28c220c4786875913421c6438287010e0e1bb441f8837107a256444b921322f25ae48d4927f217e0eac4bdc8010d86538a4accca922b2479c848917f0086075471248978e5a1d6c656946110623c343ac89a1095e1c643808707107e20dc3dc87810c2a15ac2b691a52176404c822806b018a04b49a94781a19e481493390a90756127cb5e44af995a319438c8f8d0eb61c1438087570e0e1d64376883f106e20f465a84af0f023dc446992e312b2225c2b5897b23ca1ecc93d497b8f621efc8f04897adaa474a3c0c83d195a37e4396875b195a12bca3088311e1a1d644d08f8d0eae1c1c41f8837107a02fc1c38389294e0724653802f2406433c92d90a51c4a4652257c4af107a1d5c380875b1f1a1c64656924724961efc8e58df91cc912be41e872d106e20fc37687590e0e1c04382875b1f1a1c646328cad0eae32d479b88cd253223444bd889711a64b8c4c984af0f0237e60a491228f0320f438387570e021d6c7c68719195a31943968837107e1bb43ac8705196a3cdc466929911a225ec44b88d325c6264c73284af92b21e046fc84af1ee537e690787bf19511e0693e87bf23c512be1d584af23a61ffc3fe84cf0d921e0416382d71fea318e0a28df8895f0eac02182d30f7e497425780bf039255d420b83d7068a3c345f891a2895f051409f9011095e410a4acd17124ea482c939925723be0eac24f8c83082e25640e48c63017e0b440a2900e9e6f20f441b883f0dda1c1c3ab87010e0a1d6c7c68719195a32d46328f371ee33dc48b8920b24e63dd602187989ee33dc47b9d1570f7e45d27b8c04302060b4c654879923c53cde65687010e0e20f479b81490286433c92b823d20093cde3ab875b1f1a3996a878388996b47bc9199161245a48c43d887bf075648bc8df92210ad6052490c838707123cdc1638e64995b319438c87050e021d5c38386d1107e20dc396883d195a3dc465a8f9d2466458491692310f621efc01a922f237e48843cc856b119a486494c87ab1e6f0c0418f8bf1231532d641e883f0eb21c04382871918ca32b47b8875b0e0e1bb441b8f37196a496c7d690cf2c220eac2858799247e233446989a12532264c85287fd03a21b0caba94e307ae254c8ca4f37a2e23ed493980350a16491c4d090b303a255d41eb83db12a6467265ac83d107e1c04382871918ca32b47b88f8d0eb61c1c3768837196a3edc7ba8fb90756010c3df823f1f0a2344469897b13261ffc3fe84cf0d921e0416382d729f63cda65ac83d107e1d6438087050e3231946568f711f1a1d6c38386ed106e142c01b8cb5249645a492487bf07561e648e588d111a625ec4c987ff0ffa133c3648781058e0b5ca7d9000996b00dc28589a10ad65b5c7b987b12d8249f4aba83d719693dce85a927703a255d41eb83db12a6467a7b8d20b23de483c7c887b10a164834901856b23f532b663287191f1a1d6c38287010eae1c1c3ac86ed107e20dc6568f771ee2141c7cb8f731f163de27b9d0cf1ee63dea7cbcfc31f623ea43d8856b1f7d3e2e02185ad07565ac43cc4f71906e20fc37687590e0e1d5c382875b1f1a1c646328701195a3ddc7c58f711f423e561d5896319193dde28785151f2a3e5c7bb91ed23ee1ec48f5856b23e93dde0ee8f769f2f48f490e92290f6215ac91c4f95a19e459c8af87b10ad645927bbc035075608fcaba88cd11a623541eb9299132622443fe86c3220a26844a98f7729c60184850808f04c21efc0948301070e423a7bbd19123121ec42b5918e995b32b42878515243647cc8b192351342077401a909f2aea0f5c1ed8953231932b67ca8fbb1eee3e7c2d683ab00861ffc9a2823e995346e48d691b3236a46c43d88507236e15ac8d74ca785761d6c38087070c2a15acb5482fc993b481c2d691ec98cb3e343ad8759193a1c643ad87050e021d6441b883d10b2543c42f8ca918ca329c33f877b195a21a4b5c4e979d2e4a12663c60b14d91c663ad87050e021d5c3ac8837107a1c6265ad24b1342254c85c83db23451c664b188592a1e217c33f8caf191632f46378cb5198e185c0b880df099e419c38c8ffa9f1b1c0441b96369ef33e647c78f951f1a1ec42b58f969ee73dcc3d8856b1ef13e367c585071f195b5e8b891750f6245cab6ac7bf24b93dce7b885071ee55ae6b5c927e9bf350c46fc56d388e6593c25856d19252135a98cd31909ad4826867926b07564822b67c14901815b3658f96cb9062254aa20c01d28814c0623a9300ad8f5b1c0ee851523ed5b1e7d18f990a0e07547d589a11ea55b0628581d12496268485c56bfa4fe484c8bc92370756010cab785070f32493c46989a125c642fcb5ec1d5082d5ae693a85ad246d5ade239964f09655ac69a287fead5f0824b56c94d0d395aae8b6850722cd5aa622a84510eb61d642b2856d0ad24cac19c8831163d58de23b8860a85f19c43429637285e1a72b53c1930912) (q (ReplayFast.packedGroup 6 0x15a43968c810022140c2fa85650cda1a0443d4c8187c2138a58dcb2316352dfe82181d520352c6e7b7883d226e143c8904987a0861e062b9927a805f4a849e840078a0a0f8441b872d107a1d9c00380190022005c3c08055009600bcb66827727c232043d087d10f960b0c3ba967310f500be41e8897000e1e0402a804b163620dc41f805707a2014401783e10e5a14143b38ca91b6e1f443e582f916fe261c65a8fc31f7a3e241d582d318c132d665a850f00c649f48f2906f202204c47164cb5a3a2464c801954f24a12dfe1f0872d0ece1f2c3e8883d112e2c6c41f84e9134215b473281fb066616445bf8b8115ea0cfc77a4ca996360f442828c81134207ec9048b8299033ecc92e850f24892c6e58d8fb903b63d3258dc1dd03ae41ba4c3cf7b22ea143c8b64781800e141441f8837107a261c6fc804700921e04a3096cd106214143c089a107a248247508c808f031e049224987800e0f8439685050ece225c41f8837107a1f443eb8987008e011402485d507a20be458d96cd19512c6e0038987008a0f8439685050ece1f5c3e8804905f220dc41f804707a220f42ea802f002e006444b8b1b195321746548cb507520eac8384cb5990e318416996b8995347948e8850723912c6e1f0872d0ece1f2c3eb87d1112e20fc41b9461134215b441483330b22159437580bf0eea072422d845509622c6c8f4918322b6389484a498787c21cb428287670f961f5c3e887ad112e20f46568986800f0f8439685050ece20f40038ca91bf21f441f0872d0a0a1d9c41e8007195237e43e587d7112e32d43d689879cca3cbc2b68e7d2d9a268402e89871e6f145401b91a323ca384485c4987a46e48ec8c891c90ed6261a797d21f0a2a492a73ed0430a2a40f2732c3e10e5a1d9c3e587d70f5a3eac7de8f891f8226842b6876b1ea63cec03289872d9a3df24c3c30b0e4609844c394849bf33ecc92e8515245532d628284e3195b32b47dc850b246532b6283850f1f45001e41e8ca9000e44dc4b4c50722251e0692e84e90f012176b559174800f001c8908615225d001e65483e10e5a14143b38837107a001c90f924b24a6400c37d85ad007a1e0425787d10f96474492792510efe155cb68897c800f529c1f0872d0a0a1d9c03b8591017a5184a9788311052131c41f883712d2001c65681170af2030424c87df2cba552c42e92b0995b25a439685050ece16440a749698e5a14143b385911e5e25a409e92cf10bd32a61f08ca78a0a138a64eca1d143e102c50c42eb852a0baa647c035012531960e985df0c3d318e030809285d70bac73e4b1d8bb62562257c53f095d25663949346912f20fc881475b85364b0a38cc557007a5a8c3bf44af854252e21f0c95907c21c642578cad18ca3e343ad87050eae20fc44b91f90a0e47b24acc8370e0e1d5c382875b1f1a32b438c83e118ca12bc4ac950f0712052488349598a0e44747c590cf112f05247324781a456141c92243e1895e32b43ad87050e0e1d6441f88370e5a2684a30878110623c3444b90cf07c2326c7c590ad07b646621f0c4af107e1c04382875b1f1a1d644d08781195a5184418872d1e1a1c6419d8837212e461464e8c9b07c22164a878cb3193e2bec6344897a13a462464d83db23d91ece1eb8f0c8f031c646568f8d0eb61d5c0a48387194e0e2238cc7050e021c1c41f88370f02241497687b30e32484c8bc92371eea49fa38cc7b30e5a1d6c656883d106e20fc37687590e0e1c043828f8d0e3231942578781120a4bb444b946110623c344d08c9b1e6e1d6c7c68719195a20f441b883f0dda1d6438387010e0a31942578781120a4bb444b94611062326c3d9872d1e1a268464789590f722c74902856b24212c761ed91511eea469a3d9c72d0eb632b441e8837107e1bb43ac87070e021c147c6871918ca12bc3c0890525da225ca3088311e1a26843d98f711bf11ece3d98c6322cd225e58e88972d56318c283804324021e649294c63a3ee48f48e483ab05a608ea44bc7bf1952225c8e39153237a0eac6314b1d9ee62c7428391ff22d63dd49264b1da3e6470c8b19235093e53a41d592251ffa08ec0a2834d16391e062578c650e0a1c04383883f106e1e0465a910d0a0e47fc8b58f8b24993dce91b8507249d32d63c084af18ca1c14383883f106e32d4b5591130a0e48047c59252996b1e042578c650e321d6c38287010e0e20fc41b883d0f7e32a444b91531f2a471a631d153047a08ec7f882c718c5225e28391551f16473a3c0c4af195a319438c875b0e0a1c0438387590dda20fc41b872d107a2684a3088311e1a32d444b899510fe1e0265ac9a1196a326c6fc8f37a3e6427c1ed918c996b47dc91e9167214232d48c84df98f621efc8de856b2389225e396875b195a51844188f0d0eb226842578c650e321c1438087070dda20fc41b883d112e23343c0cc8f0f021ecc64d87b10f7e32a41ed8df88f673cdc867915b0ad61ecc8bd4f378086040c11e823f05a63fdc30a92088f033194257872d0eb632b4a3088311e1a1d644d087190e0a1c0438386ed107e20dc41e89590f0245e4b5f834b02051e064d087b90f0218542b5901329d245da647cf37191e426485e8f7521113cde861909b1eea422a647c7bf1e6e32a244bcc65095e1cb43ad8cad28c220c4786875913421c6438287010e0e) (ReplayFast.packedGroup 6 0x13147fa8ca90fa23fea7fac505142e1f447fa4ca98f9a04e456f84c5195244248688509053644c2654cadf029243cc3e684c519522b7c37186d50f2204fc09c82c70f9a1314898910920520a3c69690e29feb572c2cc4a218e2e37e209cc5050dba1b5400c813904ae095450b8ef70ecd285e26291090f9a142489847cd898e445a09cc4c7222e0064010850515be02ec26281390f9a28840a491dd0a1246fa3e6c139003200842828adf01761b7436a84c90ece285c3e685050daa1b7400c802115be02ec2628dfd02923cdc17c8ff5237e3fe48ef4a178a0a1b5436e8767027200640108adf0176285c6fe81491e6e55a250bcadf0a0a1b7401084c90f9b474c09e87cd1c7104e600c802115be141405d86dd0daa132450b8ffd0ece3cdc3e2878d1426433c1689005027238e27fec4c51ff744c4654c5092211285e19d802115be14142628a17144237f417c8a13098e13147fd850919520b549164ffba2de0b4c9374a17942e141436a8f3b22453fe62ab8a50944348842849254942f2b7c28286dd0daa3fe43b38a3526de0cec00c8021017a02ec36e8dfd027e0be4509834b0682288450b848f06660cd49f0845529253fe619d87df0032008456f85050b2202ea7f8ca9702e247027e1caf11f4f21a455b4adf9f862b7c2878ff0995b131c262910492ff1bdc02182d30efa25fc43f8cac95af204c56b45d98086176256fcfc315be3fe4ae584c70a0e144c7d3883710263fec56a4adf9ff22b5c56e84cf15a12b5e26284cb29e52b5656a8adf0c1a2b5a7fdc4c7099652aa7fcc4c51eb93fde06b8ad09fe31314263851522093f0e26384c51f83442488b850b1ec537be343848925ed135ea3491008977125c94a43df8d1a37ba005c4c72242135c28286dd0daa12ec01080190a16141c89791371ede001c4218849229a452c88186fb0fca3f0479d8f37017602f49cc9147228604fc0e49085206601941ef85e300153f06881829b051e4364874929100864f4494d87989f4b145c7d24b7f88e62dfa7dac58b1f693efe06b95a49f7b131c2628fbb8eca02d42a44fb9898a441a7dac4c709921a547da4fb7917625142db4fb5822a15f27d8c47309693eb63428ae289af131488943ef8b66135a1f5c3ef07d53eae36786d90f21321e643816917053ea603a94049f4704ac0474f9f80be3e7a7d0c6f50e8d3e7e01a81d101293e76062812b1c393e662d98b5b075a4b1a7bfc68f0d5d17868dd8f7e8bbf2084ae345dd8bba41f42f0911e8bbb177c2ee90828b6316c482a85ad20bd16c62d885af221d3e5e0aa931a8df31be46564f958c7a1752752c8131d493e4602184d4996b19fc65a4f8d83e602f27c5c07325a1181630292b725693e2629381492b013e1603494209cdf1d7c737495183aa25427bec3d70bb605927bdc96d2606381638d8e049ef3018c01981d701293dde42384b29ee7014ca864f718a7a07bc7a9c149017d3d363d88af09e771cacaaf4f378fa21d9a798c977282d099647182649e5f254cb448b1e9e43017c0e88e709deb25bc3a54ec7a8722612750c061025653e2745c4c7263939f637792889ce3145ca934e65a75e2cea712d303284137e637796b29a6320b42fe4d2d8e52351494d8102996b11dc4314cad85a64bfa654cca90a1214347fd4ca99ff2144c8004c8180ea012414080ba97431aa42f54b7f8862361259dc6f30a124df2413c5dd0e4a209a58dc2951e01094e383829505da094a4d0c45f21d5261e0b493e3261525ee23a83750969240e05795d2912f1214343888090bb11ec33f95e88d871a3c24882208beb064c817840d118d176637f9318848300fc37e8240848f01cc02385d8800f001c2fa8247051e43a2123c2470a0a225c41f883d0d865b1c91996c11f711b0e41e8247120637e465685f5000e1d842828897106e1b0c42e8289234614547be4903995a3cbc7d5485d800e20dc44b85050ec2091c2fa883d195a37e4361856d1ede141401b85151cfa49f48d191e52ae617dc445917510034bb43cc46c3a47a46447d1921f0bee0a242b69167239240f401a95730d7f233c3cc45f5848e444c41e8837112e001c12389030a0a141c2fa89a1224117d641e8837112e001c12389030a2a1afc2fa829b1edd1afe41e8837112e001c3b082471206141c28a825b24a649ac8618fc30ada0f6c03581d50542518482391e90ad620c4183833304ba34c45d088df015e4b8c59d834f082917d641e8837112e001c12389030a0e16b42fa885d21460eac35f45f5907a20dc44b8007048e240c2d686fb0a2a17d402183ab0f321afc46688d321623d4c94c89930ada0a84400901b212a1b0c6a245f5907a20dc44b80070ec2091c481825b21163b1c8678f7b07b607542b685690542518481b915b0ad620c42fa83070aca0ccc696866d174219f405794189207096c282872d246649f492e8903195a3ee492580372d8226842b690b91cfa0f6c79b95751c1a45d2481c29b054245d48f280430f32233494c89031342492c394806f1a8a4eb44c349038f32233494c90b912ae0f6c035924b2aea09742b6830716fd091e123912e8d7f07541ed8413120625ec94c86be92f724144818991253225ea123cb1b0a0a26840038897107e20dc41e8c8129ee3c8474581d51e62197c334824700aa012c0fd8e710ba64e42640c5051636)))) (q (q (ReplayFast.packedGroup 6 0x27cc0b492d28f7f08ec37186dd0f561efc24786d52b5611dc04b84b3108e58da14ccdff05311efe5758fc30eb61e2e2c78aeb0b161e2c7e1800b80162b123c5c6e30dba1eac3c584572b591e2e36e86e30f560d9c247823b0ade088c2c5858f1c12131c0158021099611dc95686810c8a3444258884120250f4e238949684771b8c36e87ab0b062bac33283d30eb6009c00c80e90dc61b545788ad113ba3e9c06b95ab0f2208ec530475b804e00640748ad113ba035c7f44665800e2b121e9c6dd0dc61eac08b8223098e008400c84c9098a132c013858b211e15142be9307016202cc3328691212a174484c814f01de0aec1e9848f0f7e241c23a83eb0f150f4e00c802701de008477c875b082e11f415d881525560f4c22c878a9df311f4b378ef8a133132c26286dd0dc61eac08b84c70b164c1c2a280b10daa42542e88223099215f4348836706ba1e44b378416a12b00ac00c84c509964bcca3e8180827304e44ea50938cea4112848c4292c55423e26384c50b16150a845c67508d6225a7d2d6ad1d0d12e60cf84b88017131400591129f37131c2628fa52c7a14242888f9a9f4b131c26292171f4a49022ebc02b0032131426586811026175a844c93d12bd421e30988c32cf541c607995648ac7158c251506fab0e2572836c46b20cf186434e894d2615417e33a9014a08f05ac2fa50458d3a25349fd501b800e406c4e648c391861a72821c48b2d3d41060cc898683bf059c0ef503f907218bc0df84029c8f206c31e8e46907f131c26586330d2620fa2ebd1290302175a81ec47d0f1a218281dc47d2b8140de06f8fc6a06b3a1c814d5db0b71406e3af96c49f27133c82a4cad995a47c47c94ff581663fd2809c1bd0c0d403e3c8961ca00b133c8834fbd8c863ef2801c02b0032131426581890302204c34094809ffb1a043c6961c9c6b1e3471a4a57902a295a7fdc4911dd53fe63b285489feb16542a34fb9902a3dd623d83ce995b4734288851723d532a62858f6495bf1a4caa34ad5a456155c8064ab18b2244ba556c391083212341fe4aa98ebe1f8a005c4c72242002c284913e954b10d453fc24307a1285e4a686a292ff44dc88985af20c525a63438a0e920b05a4b5748df8b12150a2c1d5f1000e241455c8905000e160c4e6868d0032009c06b80e91c2e237a482c67f0d59165e14d82568b071a3437186dd098e13242c7857d07be045c3d5441795a22b8c5078ab715ba2a5c4f98677090a5a7a11dc77b1fc102a60108019015104e650480fd14fd001e26280070b06141c286910b02720064282802115be105c05c81490476165c0604417847604e456f86dd0daa105c25795d0882f001c20b858291bf19fc95648d38922552211dd5cb047520fe0d585fe847708ec003883f1559160e2c18cad04762a9456b8ff48b07160c56f81390b2e1b5436e84af0a0a008400c96cf2ba202e22c1c583195920fe30b8ad715511f36217934e8f7f123c9904583800e144c2c1478186fe57423bec37f0181165e56f82a30b2d08ee0038adf0a0a131c0108019098a04e411d80bb02921df42cb87810f7e141c87d849f21dd1efe87c849f21d9165e2828adf0042501400c94d30176001c36e86d5098e13143b38845107e165c2ea860315a9160e26391188477001c56f84c704760a8c3df85070b051efe26384c522161434882423b84761e0600384c7098a25a4890423b8272001c56f84c7047643ec262850721f108ee24f823b0efb105c2638cad0b07144c88c4417898a141c286910a84771b7436a84c5095e08ec28390ec8477131c8774139800e3ee426385072229001e89187cd02722b7c2628ca9142e0a6c14782a32006001c8f79187241645748008ffb00de233481d9299275a2412003d00302722b7c50b82a305360a8465487cd0476001c8b891750f7e127c20b87cb280645ca20bc0c11561001e3e6823b00de400c65484c5000e48cc93a90011ff623348219299275a1e02003d00302722b7c50b82a305360a84654849f000e0b4c3df876115624c0452d4007a006127c3e6823b00de001c56f8a17195214140108019098a48b441b914101320f7446d88df25da4b8cabc8415201e07247fc423ba0062b7c09c8a17051e32a48ce91a30f7e127c15182a101821d845584007a00604e456f8a1705460a3c14d8ca9098a001c8c59187229e46748d091a30dee0eac11d87bf11a625fc4c986c90ff9001e801813915be285c151828f054232a43e6806f0e52105c46d8d45000e3ff220bc2a305361314976823b22ea105c2c1423ba0361df437e82d3200208ec1d591ee8b0745c48ae87bf093e58dc5584417a5da13143d687cb082e160ca0191708b074bb480d85830efb48b47ba920a8b074bb480d86fd0b060b4c3b5877c882f48bc8b9900124e1001e3e687290272400c6a2806f275a2b7c50b82a30ec2001c20b903b120b15cc90644178f9a1ca409c90031a8a01bc9d68adf142e0a8c14d8ca90a0a008400c84c5093e255c80280b9082e40d42b99172882f07248098417120a4bb480d86fd0f3208ec02182d32459406e918900124e5404e1d483ab20da078485b5005827e5b3c81f87bf1561400e09c8adf142e0a84879500185a6040a7fed3ad04c23ff404c954d0ae640ea7fed2790ae641027fdc2d31a593fe60a280b89feb133c5544ca98f9a) (q (ReplayFast.packedGroup 6 0x19c4013813915d608ec05484c709921a4483885848017002c11d8019141e04e4575802b098a132c340863b0ba2058433a90212509006600c82010d025152013caeb1f5a19d45718add0c161a744ae88b90cea08ec01587bf250a10dc40a816107a228f412189fc8033006409c8aea803302a426484c70d2a15ec0158417107e008400c84c5004e03a43e48fc315ba241456889ed28c51f2633a8fad04761a84235895d117227b410645d7822659521efc643005504e64f2802b8272009c00c80e90056175c0c183df13da3f1a253c34f094d1b9ea3c895c8dab0aec1ae83348ccb119c33244178d2a105a332c4110945105e05484c7099204542c241398bae00ac00c81830272131456e8ad11f260f7e4f9816915b908ee0108ab6827308ec5628139004202a426384c90b163c7c9b08efd082d08ee7da8ac4827318e456b4021827200841ef8aeb04760dcc4b48ad1141e531cae894d50ce62b744f98a9f0c32230c817423b934604e609c89dc83d707ac9734139827208ec1ef8aeb0152131c01580190992009c4f994c701d219d40c18d1115ba22e430c816912ba1a743418fad0af627b42cc862f1f9504e64b0802102720d6c36a4139950e08ec1ef8aeb13aa2824245896902720864947895b1192229433a869d0c1219947de8ac90f92035c37349d587be2bac4b48a0f068e122c07e8219119222947fb81348833123420c48a7a1ce451418990308f930d1c51a46dd8b2a151a36ac02108ea533405486dd091e0aec1d18e848b0f229c34e4021804208eea478a3c80430f7c575823b0042531c2c389f315ba186457886750152131c26489dd14c22a5c51586d52089161e2c389628dab1a0cb21423b84761644a6386d48dc711c498546d593461b8c36a879107be2bac33a802115ba27cc23b89630c3225a4add87c888331064a8249cd87da1192373c9d5027204d21e2c75f10a500864b080210dba1b8c37386d5139a57441b483c504761f5405484c71e4a58724e6c43d139a008423b8a13a9c203024e6c02104760f7c4e6837b1f7a16624e6c439018126ee23b935c8043566c11d95d102921b54015802108ee560c21e8e0912c211649ac8a572005160e08b83328a8f1d7c3f0423b8a8e449c11d85830dc63fac5628007109203022c1c23b0dc61b5401080190b061e444dd837b06fe02ec7cd8a268b07151c11d80a9098e13149219265244a497c2848583139a26ec52291d6939b131c92184c5244a14241bc8a268b072ae45268019004e03ac9bb89cc8a8f1ddc05484c726c2587211dc6e30daa131c00c84c5004e141411d8791142e151c2c190cf04aa0a04059829301d628bc5098a512446401c38c91d4942702a480591d905aa284a528c6ef0032009c07584c70f5e2b2452d89d501b23ffc7f98f0f1fd928be05484c7098a490c932922524be465cafb91d68b07285c37186d504761e440548019004e160c0778a2f24ca497c80487b51592037c52d4a2f8dc61b5411d87910b0613142638a170a8e28bc3dd8af0945f02a49308a2f0f62296a517c019004e0b5c1699007145e4752509c0a9098a489c00c802714a2284c2ab80b301d6402a517c14301d5285e1ef8aeb0476285c3b284c5098e151459290cf0dc61b543c880a90996531cb0e96370b06196441b8add0bfa28bc30592571e9a49622c1c019098a009c93480ef15aa160c8064a89891e4b0250bc23b0dc61b543c888432c6d27f65688c7d14c108ee11d837f13f91c6637b871893fb1d7c4ddc0a90fc1160e16b8a5087bf02a42c184c709920f7c354949887bf02a41ef8cb508ee160c35392ad08ba3dda054c9bb01522bac33f80a92b9e2baa4ddc0a915d6006401380e9137627b656880d713b9279632085829377160c7ed86a90d4e385c95647c98d3a256c4ae928f11721f244f68e8713c91f269fd89fd205e2a22211c423120d08ee263802100321314737875f0a8e523ca4140a9815208ec3e489bb142d1df6217877c942f39ac3f1875f158a001c4218ad10032009c4b18859207a03bc54b900315ba298406f8a169cd70df451e4dff9cd659ea4ddc23b15a226ec06f878d14c126ee11d8019004e26ec3c680ee937702a47ed47c995a2006401389dd01ae03a411d80a91bfe1f247f9823b1bfe27743c68a61067e26ea6ffcad113ba02a400c802712c621640748a9720062b7406b8a1782e23f224ddc7a5150d24162c48ac48bc3285c9fd40a984761e94054456f8c322412054c23b1bfe1f1c4b187cf0f96006401385890b2215bc2b980e913ba02a4010801901723cd2054c0a9255a1a0433a8ac5000e18242f086332caa26ea2f0c0210dba4b7c00386090c66178499881e9043e26eeb41869d12ba22e43df45e1898e008400c84c5017626ec2f04dff84761f3c3e38019004e16242c8857301d20304b1b8021003210ec05d88471e6a406a3dfcff115b912ee08984ba8f17033c0a7475b890a5a722c3c6e30daa1e42196c48309490c96ad0895c84cb099449b429982c2033c104423b8dba1b8c3d582990cb21a345758325047644ba192c6e30daa3f0cad5900e85331b7437187ab0476131c264857d065a0c9408b80a9255a19fc575875b25963f0a11dc6dd0dc61eac11d86d5098e008400c84c50ade1e2c3df85870d524ab422b80a92d6a219404b8359053134464ee8ad115ba) (ReplayFast.packedGroup 6 0x8c41158fb5005e1fdc1e3847b07990f1e549802f1f6a3e9c0948017045600940758fcf07563f52017cfb5147204a4116822b078e1234249802f054a0aac3b08384805f0ffc7d38fb514c604a436f822d002e007c01280b90b2600bc20181f9129e20dca32850301d63f447ea8fdd1fb23f347ef8fd70a262632017c3ff0252005c00f80b903920f5c7d38fb5078e125424984510dbe08c411581e103620f2c28183fd0dda3f547e38fd91f9e0ea401746ed802e009407543fd82524af4116822b21b6431480f83fd209d164e116801710724ba420143ff94723ed453183c7091a12542498129045a007c01489d5016a40fc09483c7091a124c7da8a3907ae12543b28d51070a1eb44ea80b50a0a4af4116822b0b26436c86290e321ca407c7e1874b209e25b41ff93030a423e1486f459382520f1c24684931f6a28e41eb84950eca35441c287ad13aa141495e85930a421bb44cf91188ddb1c743a5896d25324f44a1380672049164e1eb8fa714723ed41e3848d092a124c09487651aa20e142c987ad13aa02d428292bd002e0094376871d0e9625b494c942700ce03ac7e246ed802e00a411583d721fe44c4869902b22163ef403384d311b6026412e913d01fa20c44ef8a0687ff14143d689fb00ce1bb42a187d511b20ffa4fdc22d002e00a411590c521ca43742698ef48ddb08ac38e9427253225b43a38fa10dd92756116822b054a0aac3b1838491b3019c4ea43ff845a08ac86490c521a6407486a806711b10ff61d489fa878f298c7da8a391f4e04a41168017045e08c401283d707fe0ff40738e1708ca3f541158fcf002e20e441b8fdd2b6a3f7c7e18fc7078e07849bf4fc387524ae40ed93089f7b43fc89890d32216532482e4a638252005c0128fa701d63f924fdc9fb01fa298a7dac4291471270e4e1830714cd3eb623b92b09f4f035452e4f9b85ae0b548634f9381aa28421f4c38d07d13e4656888589203102c4804f8f8cba1dd27c6c40b29953e2641094d89e5301e404093069947328c7a8909703ae412a651cca31e8e07448324ca3839a072c7c74aeb866a2bac1974b3f8036004407449cd9062328a361c4910d1e3ca43618b3f040211dcb0f92cb0966032c4e64aa19542085a7c3ce4725de3bba7bbc6870cea18748224f4d85023c3279bc391083a0f3a329c67b02d21b3426788bd117624f44a2855b0ca616da79ac483067a2392799c1950c260b82793c11528b93c6e24b811304393c4e789801525d13c3e06a93cf2c993b2623580d51d925a5277cc62f0dab13d4b3a423b85761b541ae832f254e08ec17a4ed9886e07e275cc5d31db2173a75ac4cf0ab13ace94792828c4719fc34586ab10b2204c94986232baa01549f248c7890a231c10b4e8fa052082a744c67902e240d23f8c72d0fe21baa4f6c3a913d9028e05580a300593a16a1a93869d0320c40d890388ddb1bb43798a872195269601e84d491b31bbc9da89a504c641cc86b83d700e6055c0b288d90bf6433273cc6f300c255647384007818e01340034a8d82ce2a32737c47b102a4f5a571c6d9083e0e4436d86cf15c51cce1a48e792c810e3e23e838f2a1e21943c386ea83171ccc432876d0315262615d898908a20bda406c80d0ed139ae37f85af1f212c8602e8b209cbf1db439a86ea9cbb01740188fa29c8719c434f4e418ec21f8270ec59b0d0a179a707c6871cba1a726fcc86905c137ce04a94111c1d365e3808f3687d71cdc18f83eb04e9349609d9364800f001c94b4d11800e3e1a670c0071d1d06ce00381b29983001c9944cbb800e3ae2647c00729692f1e00393ec836f001c0db4bab800e4f723cec0070f392e3e0038f26971b001c75a411b800e046a5a4c0071b2d2bc60038e8095d7001cb644769800e1da23c2c0070f092b8e0038e408f3f001c3cf4add800e390a3d0c0070f412b5e003966295ab001c96a4ad1800e5972564c0072cb52b1600395ea9573001c9aa4ab7800e4cea40ec0071039062e003818a8dd7001c375402d800e00b254fc05f03a2023a54bc71d00c21bd401a8a97284e2a7c04a840d2952555a54fc6f527792a5e38e86f525c1048609f8120950f012c29084e294c3014ca5e4a5b84fa52ea52bc2931f11165e024859694a33accaa84a4d949a3d7c2838f5c949b14542879104948b3494670833f169128f603a8287280d28d602584e0945f00d402f8094944f055c0f0804709a5285e38b92f11bf1283e97892b894130b5c63049fd881639b24f9c075051e501a4f6c1cd17562dcc0cf8bb093cb0a1ca7649dd80c2323a4eac6f504c526de0a193be92d30a2c7c649058e363e82464c12f05a637ca41fc29d1ea51f260a28f1a899304b426447bf88d619d4810820c8c47167c31185ce8d9b05a410445d1869e22022c2c00709260aec1c892ab1d620814b4d8bc7005a3ccc96c44cb88be11541e544c985a226da263c0c51c39131683c8f5b0396414a20bc167190d0f7e1ef84171976184c65c44178c32183c66043df97162e3c3058b8c8477001c38696c88007397c0019326827300549c640a98fa22182015cd190c322e72013c0f31d11008620e94dc8033089c37f80430d99002e1a493e6800f00ac00580070c7a0062005c02102722bac0058fc3158a0f7c4828e6e803304e401580070c66009a005c019141e04e4575800b15ba))) (q (ReplayFast.packedGroup 6 0x8cc12d8fe71f121414288850d1eda44d401d8045167e0d527c5c0350dea2224466896d01264bfc1a687469f131bd49b5413fa82e40c201dc729028a04fc7f3903105a200ec6a28d2d11b644449768b2312aa44f27c2cf7d20c20c34a649149108644d27bec72900de289c46d892f284e3df44ac44d7a23e135c1519389226a3d1630185dd1955135e26b908293bb277499b96909e8304ec0764eff8be644d276bc07500920c5a04ec09d1d431c6c59d943712da41849818a311c63506c841409d8de60a7414982872202435c873809d299255548418e1da0c2289c4b74e1780f201f42ee4e0183b2074c83080072105347e88090f5229a030424f8da49a2319e40b885b899e71a0440988590f121e0c431884b08a61d3c9ab86ea993b0f8476b4bef86be4a9a2dec5bd0cd92f1e01b851528192e0e1d681d717052eae00a801103852bb602494ec92f31cac383829512f12b9e1898ea1272a2fc256cc203158a5a6a11dc49306ba599c11d4acd991a33246628b9304df4fec4a68a428477124c15d832f04de11f411d8ac504063bfa11dc47d09260aecb4d930d04752a362358648951710dc7dc41cf88d6245448b928f11724a0c0e7820a943f124c50f4a658c163872500c6291f111b3633c86cc87df01041f749a188b226824f5c49314011d763ae89ea949b1a1c71847f184621fc21ffc42b07fd215e34088569463011c7c549f38a8227ca2efc47b0bbd28b61458fa884830ebc12045978e0e165a1d2c46d07491136238844c943f4fdc5e34a1d8d222eaa417d2fb105d28663ce8d1094171164b124a0186c64f124ffc701289927ae2198cf293c300ecab5496b8c7a25aa4e9c37b26b9267e2158d1e8c4b167c31286d48017121400548d99dde2ca472345638ac61a7a0dfc8d908fa38040df48d988fa267a0dfc22f046206fc9b4432588a226fa191c6e50dbe06fc19189c3228d01ae03593ad228a4e8489c41bf88a2277c4e189d913a6231c50f8a3321ee06fc4638a3108a23404516867908d608bc115834b11b228444f582f52d2628a406783251609274e68089c3002e00a4118822b0306418c79689d293bf11dc4e1822f0462277c755846493bf2764adc86e50dbe1eac24689df138608b4874914713c20c2451c837921ed278600f802913f2299450a959b037a2a344f049c3938627645769599147127ee24293751c95276607389d8933f1e345f740e79432088c4fd81bf01ce3d144ff89c3133e1efc505499f93fe270c09480e7133e035c8458a0093ff27ec4ff8a1d149a035c5514a4d93f6270c3439647149211f433a86a112ba22e4118822b041a082423781611e5a2a2a50ec9fb037e039c7a24a19938604a44fd80e7133e28645768f85156528667a08ab2938706fc57340e793f604a400b822b004a270c1e380e71f4e28647e983651471286652e8349156500be1158129002e00940738fcf1c3200bc50f8a11143a286464e846b0cea12041c68ad926990f1e23e83c6938704a440289fb149a2b347d389c29507102c57d49c3825208b47e889c31fa63f6c3e78fe306262a0a566ca4d13f6385c5668a83067e3e4e33d90149c2f3e9c5208a4f14920d0c9438ed4949b08bc115847d0f1a0bf24fdcfad13f629341b08129002e00940738477091e4ac47c98e1693f7123c1ad89fa9f5b277c50589df150604a495e80fd100a3f1406b8acc9f37035c7704f8597e62b327a5c46b1d2d3d261a18ee09e8b08dc576caed10d22aca7a1c46f11e53a1627a8e849e83120c5414edd9dba3b5279fc5bd0bd9267e00b802501d2267a77ac339070906fe42e81be933f08bc115833b1dea267c23e82f49deb08bc115847705ea2932770ca9b01fa55fa4faca1f13ea422c5184e4388563b8271ac46b0cf6082a70fc60b05c1384e3088a6c9c0357fc5f74ad9922a245c48488b9059a5a52569cf9b1f9e0b4c7e94abb85a2387a553c687205d2a3e19e84a094b311ac99f931094070cf457d49eb845a08bc24b8a0293ab186472149d393a627544f549d382d2059c547499f94b2267c4de834b13a529664e38aaf069a2922526ca4d14b21144118822b0862580a54dc6871d6d2a360c9908494c722fcad14a59802e009452680ef0052531c0c4848f091a11fc52e8a9315362a0c5668ad908da0e3415995a301be05c445b8e1312112936117823108ee119432f80090eee5872503c69f129a5a52501c113065d27ee117823108ea2fbcaff846493d3166c74449e38c32416a4efc20109223eb24eac17113c52746346959c938b29347e0499f86920d3c52c48d986760d1450a88c7887e02bcac446ed890a282a154c0b9055106feae181be86571a240ca88c6837f572c31a86d7002e18fc27280290c82061c1158805037e27a454689cb20aa3f1c82680d701aa0caa0dfd5cb0c8200a431a863f002e007c05c81bf0dbe18ac28186d709ca061c11586ed13c605c446c46ed84561bb40b588d991b2415c285905491b33d147a18f3f0a123d2442488431e820eac7a546ed938a0234a3541bfab9618d4014862b002e19040c3863f0cfe007c11589eb151e2aec0df8a030d862a9c20895cf017227440469383108e3d6a0dfcad313d6007c014867f042206540df95cf157627ac00b801f017227440468f4e8b271d846a843ff8362253a1fec46f1c010f1e1af8e34805f) (q (ReplayFast.packedGroup 6 0x44f42bc826c84ef0ae4896408baa6625549cb8fe68007022c0018f6d047314cc89640038116141400190d70076439c01a913d20c200fc02e812f1642559c13b888b11223f9c8a092ed12ea39a40529149101a451438b87b71f41022e00190d70076439c01a913d20c200fc04583010616451411c91410f7a1be4976896f05a63db4097827685a7418401f8035227a4cd4785910107ae0c1c88f82d3265a420c8a481cd2ae90c1e37a871b0e890b4e8808035227a41845a08fc3226909de01a913d0006435c830803f0df2235444887bd0076439c5908df52a5a1464841911f168244d211cc00321ae00ec8738035227a418401f808b0616451439b830106761c2ca1f8fe7025a54cc46a889109c60044025827725be3db41578df507e2420a045c08b1eda01740978239228250fc7f384c92ace1edc288912d228a15ac88f42398f7a1be416983528117012c0458fe7287e08e48a0911f0df24bb44b7912d0ad609b65109144811713243de808a84731c6c37a943f22821ef4b3b86f8800741843898003007200cc7f38f6d225a14cc1df400380063db4896853325dd01663898a8680071c4c02b8035227a4184097805903ae072c88090830006439ca0b88e11122329c631400387e209fca90807f04e64f8488f83010e2a14440014059a5de016488f807d8a3644b202cd2ef0a0a55cc444930300ba508201ad061006a40c403e90f500b2447c11c90e700761e5c86b423984da3db4097803300ba53dc3cb805121ae3f9c16880c5047204141808a4b051a44041838dc3119e55ca11cc033113a227c976888d0472059c72e405980fa43d43829061225a545c2988fe70a6a439c59184e325de3db400890d700b215c489a45358a6200ec151d2ef21ad0a56a77914480fb01f48308035225a14d4818951710923f9c88080390a723db418386b7052a0a2486b83a905451adea8b8fe70fae1c146db8f3b16c21cc48a2911f15ce439a29cc5350e0a0a8498f863d1ea501f603e8b231ed901f689a803520c200cc0ec807d053e0a54144910121ae0ea489682a3a1ce40c402e95171fce3e8c445888925da4a6411c823f047a0b1c35b914104c2514c453407da0621c1489687d72a2e14c479d8b611fce451488f850f29e100d683082a3002201e4038807d00f6420c7b6911f21ce072c019803521ae14e487a8295299e3bcc6fd91351c2e143c46d932312b114e6019805b015a44d429a93bb2292277401983ad11ba44b2151c2a321ae14e489a8dfb8a6a4bba46ec3072a2e3f9c098808f111e4b8caa1914c8a730a8c86b87970a72447a46dc0611d4e38ac048910102520edc94f912c8f2f015ca7b45398546435c29c8f6d1d4e5454873906103b200cc030850f279114e602b829b0a72048489642a3a0c20a8c873930f21ea44b4a8b856d0a623f9c88f8059226a15c47b6828f009604822b8c2d1007e04c40ec80631c5a023c8a4888b25da370c1a8c84522010166168803f06a23db409880630ae20a34880830700b115c61a88f6d0e624f84421884907ae452488083072ae90a8e7e2803b21ea0a8c7b6803f1d4e44b43cb93f30a1e44d4298857110f51e5e0eb81d90e033ed48804035807643d41518f6d006a1c14008807900fa420c88f80ad226a14d49e693bb09ca41848a485ab0396055471b430783ba075c89a93cd20c10a8e038813d05425282045cd8b228100ee89682a31eda00ec88f808b222209b489e871d0dea15ac8a287b7060e3cc4818408b811644b21aac579223d022e0459031060f00ec152c56d223d022e021803b223e0a8c7b68077067608cc12d830700ce0a947f380451bf604a489685270ad6451439193ad11b6237497689830df2040c8a082c7069a1c0489e8355011644d2380c7010fa21e5c3c84dfba25a0a8c7b682a51fce0114033803b223e15ac0a291450e464eb446d92ed02060b1c07580c31bf50a96033803b223e3e24abc42a38546444401a803b223e3f0409782a48547018401d911f054644f438e8f8b275a505c8a2857920613e2e01a88db25324bb47c595330df214147f3943f22813f167d6911e9f8340c47d6c56d22590a8e151912c93bb212488042a5860e00ec88f8fad0df2040c8a082c713ba44f4152912c93bb018438e85170cd64a647c542a5810e00ec88f833b0466096c39793ff0fa214948a2815313ba0a947dec5151f6b212489a4fad80c23e264669299275a2b4e8a288f58ad644b2151c03b223e15b481895171fce0a8c3e5c56b22890a8e39194ea807708cc7c482a30a0a00ec7b680350a16143c8969111226a545c38293cd1fce418409888491eda0cec12d9101054a075c79d88f5228900ee1518f890e5201bc3e591110086141c896913500764e248808ad311b63ea69768f858f323516421914895a74eb46a291450ae640c23e5cb231f11135e2b9914485473e24394806f067608cc7d48f6d225a00ec29f82a322220ae4a8b914105f23f9c569823d1662233494c93ad04c245141a387cb1a110a8e7c48fa91eda44b429f803b09d2135c7c291010546079c05f4fa9806a44b47d48fe702624f6a7d4c0351f12545c88886ff28ea22244668b2125fe40c41638f409f1344f47c4913d0e520cec119825b0a0a1444284850d1eda44b4888913500763ea402583552a6601c44669031253235127d4d13d0676) (ReplayFast.packedGroup 6 0x3a9c03e913500b24404142831721ae022c7f3809f2106074ca0d9323145d027e116800300aa055c5a283f104e60c045a48f9d2061022e03e9135006614140018357229226143a1896d1c024c0c162903080fb00cc02dc52f2259016600181dd0e86435c389827d1c9a4ccc7f39141006239f2028c07d006500d60038fe68067000ca32874110965464001c051223e027c02d9083011600cc880800321ea00d489e906100b24524a9a8ccd1eda439c02580571195016604f8051223e00cc8808059006a44f483093a30b8e3db49b685111ef2382c86b409f80a2447c019910100b200d489e90610a0a14dc7b680630279016e02d808b80b200d489e86f50de2435c169914880b700cc8808035227a4184028911f00b2000c87a95351eda012c02d405180b2147415180590a3a00cc880800321ea00d489e9061007e01447b6804b2746452402d9083199a073487395750e7a0a1c3d9405ba5d2015e0a4912c80a301440199101006a44f402b90e7013e2a5a02bc033220241840eb8035227a4ae446a8891119a22bc02c851d000643d47538b41163e420c2ed805f02aa37d40d08129225a0f5c2b28ba112a64bac96640518066440402c800321ea00d489e90611d4e1c6c38e8717223e439c8a2851d14b62d0458f874d063e435c84185db1eda4b3495c805f039605541eb819a8067000c87a8035227a00cc38d830b223d00ce02c800321ea00d489e90611d4e0144873828501163db402d803321ae015c38982e914b60c5c7268255223e01ec03f8fe705c61444818908307d604ac0e582948117012c29b81f329d9016e02c805b108e452202dc00321ea0144873828500b200d489e9061014a2334457805b0116086c7b6408b8a0a0a14288911f285a254c58f93ef2105016e83080a525da25bc01a949f2279014683082290116435c064805b1eda08f40288fe704c6452405288cd11aa2244a11912d206251d41524263908e016211ec08b21ae00d489e80c90dea418411e914925f2029211ec0590e1e171c273405ba0c200fc02c800321ea012c29b93a3053a510c0f9943b017a26dc51291492062420c02d8fe7014a03147cb40c98116435c02c800321ea027c7b6829d0435027e2828035227a096c0308511223e44b406480510ad63f9c04f88cd2532098c130409f80b24184052823d2292027c8a040c980b2000c87a8ea727ca450414882c705ae3f9c1df81470d9e54e4a1880c90b8617ac2814291806a44f4830803f04b62554466929904c215ac131c56d114d022e045850525dd086e282821a8117000c87a80570e260a4412a8ea704ae0edc7268fe71cc6452402c8035227a41840458f6d0a6e086e0f981439ea644b2045c6f100c200e43a4826312da25d41eb92991122098404a809328460c040e481cb025240c4841821b18a9016600190f5006a44f48308ea7226a01647b685190116447c0a1910106160d4c86b80571cc6296c8a490e70de250aa1a9c035227a000c87a808b223e050c880830b226a01647b6851920c21bd41a9942b21cd0d4e01a913d00b23db400190f50116447c0a1910120c244d40ec8519285a0a140fb807d17110c2e38e871721ce45140418307850a502a0a1c08b223e00d489e913500b23db428c800321ea41840a190d7152e52b47e190e70e2e0f5c8a2831f2599050e045911f1a9244b2045d061226a01647b68035227a1464031808b220204f6a128f78811700d489e9061226a01647b681d90066000c87a808b21ae015c73191490de24a22045c1d90e85016689a805921ae04f488f8035227a1c6c04586f5000643d48308143295a44049d98035227a1c6c025941b210608e4a694143853a09da09ed13500b2435c045800321ea00d489e9061027a0a1c14e90e7295e440209ed13500b2435c8308035227a000c87a804b0116148409e9101075232144288819150d04f603b80bb02863f9c09e9031018a02f437a803f044e534c841815500ca2894215887312a625bcaab90e684ef52b4880408b8096000c87a8035227a4184282850d223e44b403b82b9029215ac8a080bb228a0a748808a172571016689a800321ea00d489e80590a1a447c52b912c80b344d40458059223d022e8968035227a1c6c389800321ea0a4c7268fe70096418429981490242320405d903121ce01cc11494332105000e0018239011509b69a490e68117022c1514003800640c47e28f6d225a00d489e851104da439c03090610066022c86b8277060e45043de8c790bde25d4098830a860f41840198057006a44f4b5d8e55226909de01a913d20c209b487386f10dde45248a0809f226a37ac448914d12ea26a2136c035227a4184019808b21ae09b48a086ef0f7a09dc8a28717060e447c28885ef00c61d1c0988975225a0c2e7f388912ab6507c89a430780063f0213bc26d228200d489e808b21ae000c81890610b8a09fc88083550a221c6c4d58f7884db000c818826d228a15cc896426d806a44f404590d70f6e09b4448897504ed0b4e2e3936c84ef4bbc282874a84db022c86b805720c244b46a492ef2d76447c282913500c6507a045c003206200d489e9061007e022c136896f25da54cc4aa8fe7058e0144692912c84db3db489e8fad223e09b489687b709ad09b62888904811744f404592ed12de09dc8a087bd04da0c1c88f426da282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c86b86ff051e3db41469101051243d4116807b223e018c4f08fe7000e222c97680892259001e0009111006e2c847cf80068113000488880310506435c37f828921ea0a3c7b6807b223e018c4f08fe7006e1be40819141058e4ffc7a0914507e640c203dc001222200c41478f6d006e0a3414490f50506435c03d888b25da1be40819141058e4ffc8a691450f7244b4292808b1a3d01ee000911100620a3c7b68037051243d45908fc080d300048888031051e3db401b828d22020a2487a828321ae075c2e688d5112255cc8188fc500b7142c7bc40318e620004888803120c201a47b6912d00f6435c04790f5261e1f5c818805d00b644041f185050a1614543b3911f226a1c0c783808322925a2c5c1405b80f6435c04f80691eda00c4830808900b621244229083124e44d48a48155115a1c9a047c07b21ae023c89680691eda0004888803120c204bc818856d223e142c03183e3061a0164880407b811e01a47b68ea7012243d4098812f1fce40c4027807b2979024604780691eda4c3c175903102563f9a047d12d013e01a47b68001222200c483080410e620244987903100ba023c445888f258a4bb496b805b2202173486b8e0d0a0a14ec2929135223e16bc63294ef21063c448a24091813e01a47b68001222200c4830804121ea0244818813d1256224cab9413da1ea0244896809f00d23db401890610e620004888813d2282365c02d85050a7644040ff85f115ea435c363814a827b01a47b680912062017404f803120c200048888ea70dee554489a884322920fbc5ad8e2d0aae142c86b8fe7223e013c064c08329790246896809f00d23db400091110062418402087311cf615b41eb911f0a16018c048888b111e4b14971809f00d23db402d910111664532052c64303fd027e0348f6d006241840eb81cb220202248414069806241843988ea729a23c3486b80691fce027c818912d00024444020853f1b2e45042ab82d7019243d407080a51132447c4be856b0efe4512064c53f000244447a984af08561c0c8809149075216cc2ec40a585ae00048888557008224940708507113244d446a88430482452204fc0691fce00048888ea729a2435c37f87310062418498785c521ea4514896853f0ada365c88f91410aae1c643bf850712fa44d4494884307de452203ec5b31c6d01a603a912d006b14fc6fe4031a25a00c439880012222027c7b68037006a141429d8525226a447c2ee8063011201fc88093e103ba0f5c04a8889111e4c0c9718415229a127c87a930f278240c41629144806b027c7b680310bb61cc400091111d4e365c58f9141223e142c01a91351086452403e9083014a435c7068a6121ea01ec0349030814b0004888803713ba1afc7cf407d8e6200d489a88432292027c7b68001222200c42ed8b1f223e142c6cb8ea7011201fc8808a6121ae0eac4b18c84806b027c7b68001222200c42ed8b1f223e142c3988d97228208b475385dd011201fc74c910114c201f40ee90d72062389c01a409f8062176c4f9853f28c244d412385dc806300c4896809f1eda14fc516409f80024444044908300b6249c96b8849108a44d48a4851503a616b430f408b800244443eb87d121ea40048a0405b800244444248845226a2d7c8a44059908a4522018d12d00b640c402c80311eda4404398807d14963a6413a911f2106074400091110a1632ac7218b8880fb1cc46cb9141220200048888ea700fa447c0418ef112a615ac53085650926451486b808b0a2a44d44d38f2f108616fca6e845308be0e5c8a4953f07563f9c17e8a088117365c8a0805d0002444404588c921e9022e6cb91410fae32bc3d8914c80fb1cc46cb91410002444401b850b00d243d418f87d71c1a45143b390d7058a1c0c4978801229101a600091110a1600dc590888b11124bb49819001058a435cab0914480b701640188f6d0e6200048888ea700f64c3c2e28a6121ea451486b912d0ada365c88f91410a16018c3909001262613ca02cc059223e14948964059a25a00c47b680630a0a440400091110a7644d4277892f126e4b144498b5f1c524524a9d90d6806308b403a80472d1a0c04018824702ae28c4282852d005a04a4084911f018640c4034893109dd00c603a968d0e623c3424994dd080200c4028c53f225900c6023822d00ea1cc47868397005a117c4f9913500024444a3380bd0062447ca308edb2a7e21f2018c4e90a0e180c655400180023db40188b23227900ce150829b21ea00ec86b403180023db411c803280074df488f40018006000489e870500aa138c298912c8003000c01985050062439c028911f0e360d5c8a4912d0a5e44d400090d70e8626140ee81d312da4404841930300fe0fc41e493048003000c019912d0a5e44d401890e700a2447c38d85050e26000402d953100fe44042d58951210500c603080330a0a000c896852f0a3644d488f83571d8e4522003d083000e40c2000c05921ea014488f871b045a00cc28280030e26016c88080011fce00c409893268003447c38d80330a0a0004841807d226a25442d595308003000c0039031025e000489a85c92a61000688f871b0066141400181dd000222441ab89751b12452202dc27f1ee50166028911f0066022c8a283072202016402d91348117014488f871b045a00cc282800300aa) (ReplayFast.packedGroup 6 0x45143de87692281011e01d90f5226a010401990e7163e176c7788075045a00048888007227a1bcc4a98a4b07ae02f405d81b11db6008408b90830c0240c403285a7273a00b4830953f1dc90106003913d00024444022804700923f9c83090d70b5e2aea01dc03321ce2c7c2ed873d1de201d411680012222001c89e86f3050e504c17f8953149640c41eb8ee5006a44d401d9061123e24ac43f80410092435c95c9101063a420c032939c808301d411689e5005a06c41cb815e8077011c123802d02b2180201ad413050e292c772831b0602254c1eb873d05fe40c458f85db00ea08b4003913d147a17cc830908302aa019401a91011e5e07341cb81a1005a22c402492ed2572435a01ad4131fce03140009111007a12f47538ed7277e435c094822710ed00ce019911f006a25b494c912d04b615ac2b6903100ce01a201ac007227a0004a389110806700048888007227a3994003913d00de5082018c1e91e25001e00390e700623db4019803521ae00ec87a804120c201340f68051028501360209061006a435c02c80311eda001c87380012222440402d9135009a14b488f898d1efa420a026c00721ce4404020906100b200cc0188f6d048e013202dc00721ce44040188f6d008241840238059006615049cc804da9fe420a020c00721ce00d486b8059006600c47b680012222010488085cd2992233489a93030a820134044404180b200d486b80012222212489a8e6b124e264c2d7884522920ebc3ff4035806a44d442480311eda00d489a94e52106016c8308155000244440208059220207347cc8d4480b700c47b68035226a5394841854100b200cc00390e72a2253fc880403580623db4019805b223e2c941158059000e439c00091110c1200d483095112a7601e48a485db0c061bec2d6895900e6055c518892f158a4b1403d4035800244442d780630e56451400390e700623db4019805b223e1ca402480592966420c039912d0a7e048401a80bb2062229c7f38129098d018e028806280f726947f34051806201447b64079a202001c87380311eda00cc02d911f0e522c942cb847900b20004888953b229216b44a8908302ca2d0ca278d3a80c700cc383876700623db42cb8ef71649016e2cb8b250e0e08aca30872f0a5a1d9c4058a1880b300cc0188f6d000244442828059226a141c896911f0e5e016c86b87072b0216443b3405b806600c47b680012222016489a8507223e44b430a8fe70a0a1cbc6cb91410aae001c873803b05ae43d40a484af294e1c0c02391490b6241841d785d8806700c47b680070066439a02cc50500623db402c90d70092016c88f80770e5e5a2c05e405b9092016486b850509d244b400380311eda012409087071e76229c873910129ca420c1ed84030b2e31cc1998f2510e259ba02cc849220214140188f6d000e439c0009111046600ec87a912d10863d4c7b8914907a218f483083ab27f901360009111008600c47b68077134e501c421908320c245240e6815500f900c60009111006244047de803122020004888800721ce016c026906103b201845e38058809b018c02d80312202001c87380012222544486b803b21ea21148a4804d0b5a45046d7876d058e3faa026c00122221bfc0308037229216b45af8bc71b5e24ac0e481d305ae21fc8418fe7047e055c026839d0301018e8a2806322821dac00091110dee001c873872300b600c48808061006e08a425e8ea900f2544486b807b229216b45af8bc71b5e248449581d32532259c43f8261284e1f9c11f8311293623fc1f4407b80620d4203cc00721ce016c000911100c6450437b906100c22942031d14500b600c4880800721ce0184000911100c6435ca88906114a2507c37d888922924a641e1969104a643d2031c00721ce4514391805b006244040308001222200dc753803b0dfe43d4528829f0fa6418489680631fce386c818856d0196050488f80ad2106078c03c82c729864bfa03cc07907060e241808321095a098423288e107da24d458e40638fa60bc402694fb028e0e0c692848f1d0603aa02dc7010063001c87380610002444401b803100b6238444889351c56025489a81d12106269c04440318062435c0009111006e001c87385050a16145488f9135225a1cbc4d3856d1c1a420c87a8e112061016e02d911f000e439c030806311ea01a2031cfc500b700c486b822b000e439c0308001222200dc4ab8bf127a2420c18083d700c624dc4498e2b00b60254049913520c20724094805302ae01ec08d8c5480f700c486b800721ce0184818912d00d204bc29d897921e9018e003826c8063001c87380610002444401b86ff0062018c4458889258a4bb49818103047e1e641cf83a7225a01ec2b68089a692447a03dd1490e060b1c0009111188207c49819299000e439c37f8229097a3aa48188069012e450416787790ad6447c3948bf112b2259c187859b12221fa2034d0e7228a229ca804063800e439c0009111006200dc7158f9f226a420c4d3911f000e439ca618f848063001c87380610002444401b850b0a2a447c89a912d134e15b4841884307b645243cc88cd253209742b588a6800f00048888031051e0a0c144828d1eda435c87a9101006e001c2858515223e44d489689a70ada420c81881d12ae63ea4445400780d2418400091110062)) (q (ReplayFast.packedGroup 6 0x1a4427e8d30805f048c08e801f005e2b5442b404785862024578881d0eae2142017c627005e20c400f8cf2805f1a440918627044600bc2b695d525b6215a017c7a50a8e00bc09180410446167c313869125de01349d480470bfd01369c792db0baa206ca6f404789fa007c0208627105217ec02385d500a62e340bc8ef32bb21f72023c81710362864ac8402f84461a44020802f023a1e942a380bf003e189c02390f101da03a44c4938f191e4ea2023c041164d00be2cf862712a634c473d401f8082088c3d28029002e08b49fb8a1f066611442478117005e151c00b801f0176201487889b8805f1b5c00b822f003e00a411586270d2216242c6856d0242138caea81bd1f0e20144e282f513962af47d3802e80831e943b08365008e10fc3f085890b220134020822b002e08b4154404d84d2540a020c3650ec21e9402087db105220b45684047808220b441483650ec235447c840438b3e4b3cb348a1c8083088c2cf86270d224ea42fe84ff19e60d943d28029002e164c50f843f037900f64a983fa80771f843b687e2806f047c08c802d036652fa01ac76106ca00ce1568049054d001e1fc83f508c9000e03280c510ed0006003913d0002444400185171eda44b4284911f0ad6451402086f30066435c52b90f50f6e25dc003913d0002444400185171eda44b4284911f0066435c52b90f5009215ac03b8513226a141401a85f3210601ac873873d19020a042b68f4d149602f4010823b296100d6003913d00024444001912d0a12447c2828b1f21ce15b409f4033806e4404001850500024444003913d225a142488f80410a2644d428b8f6d097a089c021803b03d207bc841906102aa4ae4466929929c6439c01a856d21ea40c401980651fce21bc0228145018603a201dc0372202000c28280012222001c89e912d0a12447c02085171eda01dc28991350f923f9c01990f5006a052487393c70172418400a92b9119a4a64a7190830be615b49fa4033800e44f40009111000644b4284911f0ad6451437987b7006500de003913d0002444400185171eda44b4284911f0ad6451403b8513226a141437981f3107e1f2487a8fe70f6e564c86b8033a9d20b4446888f72d1e0132001d12d00063db40009111000e44f437980331112224498189751c0a015a019c0031eda00cc003913d0002444401b85230ada13d427c9135206201747118e7120c207240e99445210500de000911100063db4003805f2279000e0198007227a0004888800321ce44b429e91352aaa00cc8968527223e000ca3b90e6800700cc003913d00061c6c88f85272259000e01b90f500024444003913d0de600ec02387b7228a44b42b5803d0005011e01d80012222001c89e86f30e8e44b401ec0012222001c89e86f312de4b1426a85ab12da4c0c019853d0a4e44d488f86051ab2506c8a4906121060784513815725ca435a01dc033000e44f40009111007a010c7f390d7050244b429e8527028a44d4750911e806f001c89e8001222200cc896853d0292149c89a809d223d00ce0198059225900ce8968007227a00cc7b6896d2532018c88f805b006e450402390f5007615b4028856b228a01a43d78285195d01460198f6d00c6447c0338fe7008e43d40a3805b007615b44b692991d4e1f3c03480830e7a09e417780ec808f25d44488063223e00040289110806f019c7f38001222200cc7b6803712ea2244031911f18ee011a033c0331eda25d44488063223e508c7e04063800244440198f6d000e580489e405fac02447a02dd12d2202000488880331eda001c89e805912da25d47bd9299223e224479090830ad615b4818805d1ce201a40ee8eff163d01660009111000e44f4379937d00af1d24020911e80a300cc7b68037164201362b69030808f15b487a8b2120610106003913d0e2e1f2a01dc06100be439ca1690828067011c01990e700ea0134a039061008243d401d911f000e44f40009111167625bc9628b5b2292211c880956322990136003913d0076447c38d803321ce000488882810516435c880804d167652b470e404da10601b4003913d000238548884047800e44f401d911f0e3600cc8738001222244d402382810516435c88094c9167641844b7896d144e4c0c7184047a26a001c89e803b223e1c6c00091111e8a091ca1b9060808300ec88f803321ce0a1c0209135000e44f4000911100ae3a82020c007227a00cc873803b223e010486b82870e3601d4a03906104ee00cc873874d050e00ec0f994431ea615fa020c057190100ee01990e7163e01042f9804d12a6292c01d90d700923204576811704760084128403b808200cc8738075009a501c8308a4b12a62c7c2f9803b21ea011c7f3804512d24404a6e950a809b44b401d90f50066439c14090d7008e3f9c1459101008201d4003913d000244442b58145228a4f1ca0a8a0f20c1011e003804d2279010601d90f50066439c003913d008e0a0486b80411fce0136a918ad2808344d40009111008e00cc873828121ae0a2c88094c920c200ec87a873d1de22c7c03a804103c21f2489640418002444489a828121ae0a2c880956f2292532483080430082176c03a822d2106198c30081d50b4e169401680c7009a25bc4b992ed09a64b5c37c80af0c42450434b876915a25062026c007227a000488894150e96) (q (ReplayFast.packedGroup 6 0xa5456d88bb128a07740d986750d9612f426186bd15de21b414189af1322097454a87fd051209442da425d95b606cc33a828504ba185c12887f72d4a2b0a14ac28d298e2b6c14681b30cea12f42608e87152a258c21888150eee2b3c63e8a5f2a1e1e1c2ac893b127225144ae82910c12182c427827515c10a460d986750d3a08fc3438169141a25844f8428d83ba2ad213fc3990a3d07760d988690cea09fc0ee827915de27c41448a95050a3a1c30b88bb1586251412e87f705173b4c51d42898c66202c4b18815086e019c143c82d109d07760d9886915de0774141428583663a1c0b888bb128a08fa141c1b315b62b84305828514be0a0c5674285898640f477b87f71d122a52141c1b30cea12f426080df18fa22f445d893d128a158411f877702e2258c54a41dd836621a433a84bd09822bbc340885920761ddc5678a5f01be077463e427f84fe0a060d98675097a1304577868110b244a481d8777152a2b3c52f93fb01be07760ee88bc84ff07a456d427995b62bbc13bc8590c4e03a43c4878304eb20b4414802883d306cc30c81e884db0b0404b426582c2215a023c1b1129e3a04778804684c720c420c426188d6067c3448aa0837f120c0df425d897a130c0b885ba844b1a4c035822484ab13fcb3a42538b9e59a4271425193e2186456d424795c2182c56d423f897a130c33885b6847312f42618238847b130c26086872921043632183c4820f0434083802483e7130c25f81f2847319c42db894312ba1a7a118c4c309821a7c118895b088e195a118c4c30982158c2259490845f211c431422d883e057a115c37f259506ce57495c903662b820e9c1710b6d06ce116868903a608ac0d9819513e106ce0d9822d03a61a24115819f2c422a72115c22b0cf206cc25e84c3097e179c4a58943034216d20e9c22b03a61834561422d941a06cc1158491045a268cb0c8acf13b62a5406b821b2b2a53d2116d5c90d8606ce0d98ab48457274456d422986e64a3210dc4bd0982035c33d855a83e7067c72584b70bcd07664098eb8836707cc0ec8609043606cc3158ae083671a240d984b72cf5086e0ec864113e107ce506868f0cfe56743578adb0c1219040f489f083e311ac20894291be10766567867f03b20f544ed41ef869e2fca0f6c40f14b107a625e84c303c719e40f0c1691f6e4c420eec93d0ac1076625e84c11daa19ec7df41d38cfe010a0dfc34317e506de05881fa8367130c25f81950bcd06863fb8cb4833711cc9a1418b810608920c0c0d71d6e03f41a3957e82f30d14434908a82bf0e447ba4147929a3d0a0a2c2bb06be01ec46b8b9a80fb202c40d807d1259050e6f88f1707d104fe26084c3121904f61ac899c82631a1c629412f86862202090c78d0fbd047e21894c70309047662381951b91046e3208f7e823301bc13293488207040c0b381711795040e5d681691acd03ae3b6876e806f0ebc401823e802f005c01b40e9802e33ca073c01715b1028e00b80a28197005c72f40c7802e062a061c017071d02ee00b8ae2815b005c2c2409f802e286204ec0171d15025e00b81b28127005c6604091802e32ea047c017036d022e00b879c8113005c5c74083802e2d2203ec0170f0901ee00b879e80f3005c56e4075802e1e82035c01715ad01a600b8ad480cf005c5684063802e2b22028c017158900b600b881c8053005c3754025805a005e0318017005208c4115802508f644a40c18f2c804b005c0148181004a2a4c0b389ee804b01440df822b20a241340128fc705a22972012c051037e005c01280ee80c728e402888c713b1017e3398dee80bb10dc737405788ce27ea028c0511386015a02dc0df1d3a31f202cd22b24c6145c7d94057845a43a4755805f00a2276419d8057256211fc19195c300b2045424b903315660c4c02e836f142901664ec833b00b20dbc4fa40598456436437286df0dae005c37480250f2203bc8a188651fd219bc33f805905ae2954235889713ed015e028822b21b2017c4ec833b0dca1b5c00b802508a211f44df879101de450c7f4806305ae0d8c527805b00ae163c897405b8ce6019c235805b112e23944fb4067955e29241e98a6680c728cc514877b1421017e02889de80bb29044728a7280b7120c24289f880b3292406f8aa280af1b9436f86d70dd22aac52a8ac71e6a29e2028c9d906fa28e2021c63f0d59010606a8fe8807b17b4336402f892e4da200fc01f00a2167c3488627007a4e1c00f836b00ae4ea48118041005e01341af836b00861f5442587a714722072021c0ed204e26e4679403d805e007c1af836906d60cec31382230f4a20a402c803d00861f6202cc01f0faa216202bc62710262152023c59f0c4e4ea4b6585fe805f007c1af836906d6088c017804700a31f4c42c40478c4e0cec01ec81301ce21544e389cf137a10243768afa805f204c026802f0dc22b443d3402f8c4e00bc4188cf2805f189c00f811d024600bc2ba8041009a1a4401e93a910521bac31393a90b3e215c190831906d22b5402385cf0cbe32741dc8440808f170426e8922807b189c2fd8cf2805f048c08e86270446167c34885fd2baa20c442b8ad525b5007e02087a5009a1a4400f803d022e00ba01ec59f0c4e0ccc0238953007a5752023c3330c4e20c424993a9066a54f44d0845508c6011a026c59f0c4e) (ReplayFast.packedGroup 6 0x61434b85992246416408186170c3a2f721f9c4f11606059c5a643f18b32448a1f7c6872ab90fb61cd86db27c10fae583861916d10fa6273854880d706e40358ab901990f8e1e18bbd08162ed21eac7530eb200a21e4c4fd105a180a1e3c61d0c32371a0c5c49703150f0e20784111ab90efe30b86a2877320a418543b78f0e09d2010c1b100410e9e219835904860284b1842ef9b621a5c1778da6873318cc27a8fba825f119c097439788ce27f218cc1af06310e3e3c68bee864719c41914389872e4da21c1c07723b50d566f186171b990d4e89793c3226d01c605c92e900e2087a1a8c6710ce63122191c6731ba50c862178eeb102a258cae882ed2c9d0bbe2cc82ee8633069401242ef8c2e3caa174c6331db10a06140903d03de0dd43c684771dee12d422d86b517350a36343888715350a060f795ab16d607bc14096830d2e3164146843d0632531c1778ddd1a9a0cec1748a9b118a22e47438d77048607a218ccdd70302353a146c1ef08ee2dacadd828c850307bc248828119890a361468236830f00740088186851b5a0c62c828d251e256ca6383190d3a0c7e5f186191bbd0a3654d828d174d0a061b689ba83df07bc9c282811bcd0bae23e8d00850307bc6dc8b6b0cfe010c140868d2c462f8a140cdd7069e372406b82811da908fe33d81f0828b11f43c6903d2a1e201c0a241ef9bca2dac0f782eb054603b46dc831f047e34741a48fd306ca331211fc23f1bae31647cd8d4e863f2dac1758db90cea375c68e83491f2603cc11182511a9e2bec02d877712c635e420581f11b3259545f142eb9b7207bc5b582eb2076197c3c6847d16d60c7c1e3835f17de1e9402787db167e4d6ca5e8332863f375c62c8d4f063b035c7a442eba07a1fdc81d86810cea3bec17582511bae377c06b8ed51dee22f46bc88a503e23e3409a8be31216366218dc6730c2e133c34e90890ab90c6633886731b9d0c5e1518fe88627201c04542ff85fe36e2188c4cd0ab90b7e234867301b21dec1888b050c9e157c4a0891d11de0b7a188c46912ba2594474891d05bf0b7c224969c85bf03643bd82de861f1fbc0ae85a883df2dac0f78db9069e379a0f7cb6b046e07bc6dc82ff0cea0014186d6831f0107be11181ef046e2daa0f7cdb916d60bfc0f78d4d037e37520f7cdd704a20bfc0f7430b8f1e1e1c01443078852205471e42ff90d2379a177cd4d1baa3e6c62b42478ec210fca248855048e214a171c73b106908fe11f82e284d309a4050933085d736e41a18d4e85d331ec1a38cc285c7335c1a18cfe85a711bc10642d1929a3b52167c43d1b090b161ad87cc84f709ec42942a98fee5a92152d3d92c990a8e06b80d51a1d0a7e3b0884c853b12046cc4005890a3162001c0050005006600280188537001443a400f800a003a14ac00510dd0a46002887280fb11d403e428d9d6e40bc697428581ae0a0e30d8652850322f44528279811a04da132c0fd026a2284451928f127256c475b42518906353a123cc390e76099c41a412d8f7e422c0969564847f0d2469c423998f60cfc635411b8cfe046a118c77700b507ae323864f104250742ea87772b1d070e347849108ee1b0c0f5961a82b7056c0e1422b868a120c44041c380fe070a104d03d0f1a207c407808b013e1d443ec41e9902a5b4a0eed06f160906ce1ad8431269d01f61ba94cc801b033cb42400584622bbc00282830462003414089f0801b0014570822b03ba06cc33a84c3098218f40068ac30c223c8ca48400584122ad4235800503ba06cc0f48adb04462a14241807d04ca3a5a03ec209156a08c4577800503d22b6c1118a85090601340ee81b30cea0d0c19e89db14be28eca97807d13e20ff454a41e9800a082455a81dd03d227c4762952f150a276c0df8ace8463082455a800503ba094456d81e913e208c4762952f150a276c1a2848317e62b3a118cadb04122ad40ee81b30cea08ac123823904620a1411f816108122a541a58815147629fc52f425184122ad423581dd0366094454283450906129474b891b02c224fc42b822b160a2b3a128c223000908fe23581dd036619d426184c12922112c3244005800a283211ec95d117209949424209841200144b08a0c841308f400281b30cea28344f894c715b605a411f89471182268c10489db01ae2b3a11ed4c704a1001611e9129152a11bc2d5800503ba06cca63885704f2340455a816108fa121474b834b14bd0a2e05781fa847b06cc0ee867505163ab411e428b83ba12fc890800509ea0a2a128c25103650a2e0d98ac30c2e2b6a09fc47d09be4bec3878860800b001409f8247848e06ca09fc1b30d0e077433a828b027e3ce2145c00503ba06cc33a844b15c218441458f3313e10a2e0068ac283e711f42f4400d90260a2a002cae1000a16ac0d9867503ba08f4343869f12b6252436584c30d8a1af425f81f30bca20944cb89910ff63a92002c1b30cea077411e84470d0e1a7c4ae88b90416112c4a1895b12921b2c26186c5097e2b8479981f30bca20944cb88ab132200147438ada800b06cc33a86cb097a003400284c30d7a05cc3fe85b4836f18ec0db425d8e9e019a115c1b30d0a2b8210dc491045507761468295117a22ec45c893d128a25740ee8acf298e2b6c0d98675097a13042ac821b05221dec4ed82512bde297a0eec28d298e)))) (q (q (ReplayFast.packedGroup 6 0x3af442d961c80271a44172804d06ea0db423a912f07aa12cc22d84e30642046426e875309ea030ca5b93070616004c9ad951b05f90466a87804d298e214c42a9449105a0c2c08c84f50a0d046626f8119224a441c89385130f7632ba271c51509ba1d4c27180c28a2b013423a94c708ca214c06384e32d2e04621eac691009a531c1ba836d08ea10f41e084f509c652dcb0e88630a0e1e1c1ea45078a86141c2a543c1887a0f0226ec51509b913b642984ed10a9145641683e10ecd137642784dd0e06199c3b384fd0e563c7226ac7590ea64e1c33484d48a0f012cb4044ff861621821fbc4f5296e0fdc269c75301860c2c32d8861106e13721fbd50f10a62154418882d04ea205475e84d507ee1b52172c04d092211d417284b288cb543c4299449105a09d418580c3057e3e3a172c04d09221a4c1008475084a10c411081b509fe543c26993870922080423a865b08ca0b94b0e44ff809a0db41ba8b0d078302fc34b94c7023e04fc2cc8119220e41641e08f6089f7074479e44f784863a4495744f3a59a4d8c30144f1a59a585caef82732c523c22277c68711862a6a276c71104e913a63b987aa89bb213c429870309b9138e32d84f50daa4e1c983883118a9137634888530bfa4e1c27e876689af0bec38682f488cb1fcc23244d58b4a1fcc75e802889a709d4a838ebc89931fcc2fe860109fe4b72263c6310da901360268007a076197c77b8253000d130e33a86171f49118e1c6816727d50c766b88c23063a34aa225c67520cd0bbe30e8e0e83cf1d7c4cf406f89ea18bc773404d809a01bc0c0cb5d011f21a45b7406f85d6023c1ce86910d2e202c40a89631dfa207c24c87870cb609d427e85fd0c5e112c2cc80012256445488393610fca1bec39b872b0ffa4384892898f00de1424712408f85de079ca87963f17d21a446da8dbf1b6257b41948c3d0ade060445b88b9179234fc947895d0c661a74b2984f5296e3a040478d870912086410b80f3031a118a1dbcdb51b620c6c6d342ef83ce1a5c6da8d6502e20bbc319862f030a166482c42ef9b6a0edc0d583c90186196c36a813f05dd0ede6b28db502e206144f18bc883cf013443481e70cea1a444058ddb01ae3b544b18efd093222f445c87770cb613f449e895d0abe34c432786090d39079e0268869076e19d46be8de318ba376c743868701ae22dc45c856f251e25745f392830d3a18cc0c686170792079c6e643b7809a21a41118d7d1bc6376c6aa84671d0e035c1a18483117a22e44528917026a1284079840b14d636721a9c437102a258c40f83b7109d01360268ef7009a202c1a944c18d02280225fcd831b02133c6bf44bd8f265312257c815095d0fee2a1804b0a950d4e77e849906a60fec32d882d270d12de185966e80430e444188493083e0084a8284af879e4f2c88d44ad80fe181a24cc30b12c5118eaa285fe8897137c387882e8883189c405859f283a0e1c18584fb1a6110562408c3087e3374c0b48bd6865b0d0c19643d789020ff21cdcd7526162ed214ac295112904b633a812c870f189c2cf868108fa204c42b8371ab1617a2194cdb51d0e3592193ce430ec2267a017c2bb005d06f66d88f431ac9027e3c68858809b01341948eab000f1a440a2903b08fa543c81e865b100e022c04f882d0e9e13f4698873f1e4a181c319807f064e544c00381bc86530134129cefb0d221e3481d950f207a196c403809f011620b43a784fd0e7e1f6c303807f06e206ec1394241830a0fcc83141f3987a0a3469f41899b4e2f246b2861d0bc100b634085510aa600b403485d280db00b4433404d80da01343138691031213d4a5b81f283131a44036804d0482189c2cf81891026215c340847d10ce05f412942418c4e4ea441481f3861607ca0c4c6270b3e204c3408eb882331a5c1f8406d80da0f5c3198119048206241e481e783ce1b520c4c4f51d020622120c3d7023213d431981ab15be0f240f3c65b01850626b3f818d0cea1a840c4895d161e388458a41898d0e1a846f7895b1d662d4208cc69707ae18cc036859922462d8c30b8b6880db0f5c319806c815702ac08c85091951046688c85171ebd02ae882910b0a223d72036c3d707f613d49fc83fb09ea0f5c16385db02321b543d185a70a0a072489b9121210a01b4277892f12664b5c30f81e7229620ec0fe81f9015606220f3c2410b5a418c8898055031104661fd84f50d2252dc1eb81a503560e6c7558119105a11f4a87830b04ea1e9c24c8ebc82330f5c1fd81ab09ea44840d781a50d2252dc28286750bb64e1c00084150e4a4c5449b88e322420004392865b1d560e6c0c6850502320aec0f3954501864da43a9832909ed079e180808f0f521d649f08853227e43a40f3866b1edd0466139838721d243dcab68def2b6603f408c4415816a0e643b2843f03fe0d5c42843fb8d2e4ce21facd6b02e2371a1ebc3f50c5e0f5a120d2c525da2d6c12091132a6243621ebc3fb07ea13d42ed8831270e196c00083d70a0a44dc8908725262a24cc48788270d76030c3a984ed227d0fee23e83f509ea1a44a5b8185226e418c20a882d0616218441d83fb2205105627a9121226e14142ed8001270e1c9432d9315018624bc3a992c5227e247c88984ed2a621bd486c43fb87c6076c5e443f587ea0d4e304869706a50fe6235822a87eb) (q (ReplayFast.packedGroup 6 0x186428a86a283e7120c0f983fd184507ce62e8691068a120c23583d31e9608ac6058169088204c20c4c1890ce636c20c4c0192c7e1a844ad928f009a30f40f98b5d09160fbc817821701e6361c418818d0f460c142c884cb03110c16418818d0f4614a40c483071949013600c8bc90cea2df434386a112ca247428e828d060a01345588af6809b2ac402643058d0e0fe215bc91d0a390ad6456800e831f1a1c33986a112ba22e44ad928f0d9a4c2c06e844307de085c0c7800284a7162c767406facca129200cc01900de0ad44348ba91a8e3554129827719ba352c30c82b704ee352c5d481150b22132c06f8169030a194c834862f1a850ad600c806f056a0ade1f48b46856b045453596991752351c699840f157e0adc1298cdc80df006424182b5060a5964003806f16aa2ce4aee8b67095a2c1a182c8690906045453584ff0a3209dc2c8832309960f8c293830508d650a41cd4305830a120c24e833d19ee346428f8ceb073605a4328838d116e405c18289088a4f120c5eb8a03173914662418d9d1a46376c5f3840f140513fe08a847d04a60bac6f18ddb17ce0c8c30c931102d2148445d864d128a16dc2dc84cf0fee373443184d58b1601621f4d65900dd0ad6b2c82b500de001c00c8b392bba1474733891b04ee24fc1f586a2876719cc3388bd2856b006415a811514d6120c33a83fd07660fa42c8827709960f0c52c8d7487d3120c15b840f19ee3cd46c943b3822a29ac349825309060adc20783e31b3a11041a28d9502d23d2a15bc46b14b2128c48b891b117224fc94286a302c2182430e885709aa371a15ac197022a094c235848317ce0d147a584a502c2246c42b893f17ba1a8c304861709aa2f420cbc51917ad006600c8d3e832319cc27f40198a56006408a8a6b0a52164413b84cb17d22f246d88527116e34146da819101be19442b741919b0e34146b28487056611c4ad44019809a11f408a8a6b04a634046d88be91b0e121c5e495e10a5e3594206904527f60e340b3846f0766193432888b7117624246da8945056a0adc4c38d110b6e065c0c887f9099e00646d387150b160fa2297d50f12c620544058efd0f0e0c2c13a84fd1e4a34a4426852d886a3292295d65900de2d72294cd051b620f4c6df452798fa37c466f451f8056147c68c45258eee2162290c67305d6148429183770f1a3bdc27183c70d3a257445c846b073737c41cd4523a0da378a290c2eb17ce2f741bb878d1dee138c5da84c317a1147e28a869c8a3b120c19e93e68a373cd4942931102c2215c68c45199e6a2e7228ac94d2621144e2359285262208ac0b088571bc50fe61fc8be689ff037c2b744e98f1209d2271c5951551137602892ae89ab162c269c3e9105a3a12265c96310163bf43c4808b259d1326238838d14c512ae2c58f1e870319cc45188a51272257c2af864f0d3901be1c0800707720e0425584cb1b622f2406c806f0992228a037c13704f2021c0378da68997001c68243818956001cb2f9699099619cc1c080d92d3203b47e98fdb15f61f544b183e287035a645ce8cf7081e03b406b81f11fa63f541c08cea899734546c98bd708d2103c2508917099322e4b2644ab895636c40038dbf1a7e0f4c68244ab800e097cb4c84ab10d22f9c6918ddb1b3a12b62078afa8957001c12f8e6688cb119469e834d199d11961a3833f1a050ee6b308d3e84bf0d3c12f834919b5032e9b880ca855b145c73c40b9854e0ab402480b8801300241dc969a84e302d43b1827088734b3421c967487ef25ec22d837508ea4d7c9a54007800e0fdc5934439a59a56da1fbd35f00990fb6a6395fc87d313d4a4383e885ef4bbc53d82f687d313d43488ecf00b250d427443d58632131a1e0d02f1a6509c621c82ac818f09c406343bd802a09141f643b98eee381a1d7cdd31e8635d21abc3bd05e908963409366843b19d42b7406b843a06d4112855300d50b965eb8c4f2d4e364a063c833080502de26592ae80c314a4295961280b313d498340139ae2035c3668bb4800f0134ad580070c5e013434b863308ea004c06083750b324d7c31380611086218417696b700b10186009950f00c2258c40a878704ea2132030c0070c5e013434b8633002603041ba859926be189c02cc185017e01647a384171725004e00386330c5e1a5c026935f0c4e04fc23a8425086208bc423811f05ca212432d8659207a21842cc80b70026292c256827280271a5c2cc80bf002601647c18faf1e8e1f0420b8b9080b32e4c0468cb080273b8c9318fb3233649b4935801300b20bccb0880611be502de176912b20b2433c1d78c86802706147d9906b011a040a003c04d00260304026847505ca10f421d950f298e004ca668007018e0f0427a93870f46196c53e80b685cb20a41ea41a5a7b2470208cc50710a9031e0268475002651fa051c8610772213a009c2e5009a0dd41b684750d2e1a44009859909ea52dc08c84d3009a0b9434b83750026166408c84f50d22531ca87836d067611d4232885310aa15cc063883104ea196c32f82bf0daa0fdc0c6847f016e06941ab80870146583c067813711424a3cb49821717ed0d5e0ff83570a9102de05b938f07d1046634884f5296e11d4212843109560f5426a811887ab20b441d84fe823310f42558431084a1a441ba847510964e1c264865b0cd2) (ReplayFast.packedGroup 6 0x186417794c71a961864339821d01be33741b98a2304f23052177c263168d0a0eb568c7c84f31a1c34e909312b634ac947928d07810506212814084c7035c10ec169043a1b34327864d117a22ec49e89450abe15cc2dc41418282001c1318d1517ae2d9c00c94c71ba61864159833f2c82145445d88b90eee25144ae961d2c6e1a7434087f70c9a374c1f885b884c7050400c82790506098c17783d317cd0bbe1418019028209e40038263298e14cc15983d318fa11c428a85411bc622ec225877702d2251432683372c6d098ea6380070a662e74691802b1a3213bc605849101da14d4142816904c6342c7f781370c5e03cc0438fcb09ea4e9c6388157267a3fe2141c14104f2001c2984279828200641778283067e31f445e88a5291e2e4c06c827900b232c2177c0190282523c593428388ee001c59c94c7005613bc605849113a631c2131c8a3070222e43bb86cd2c3a1a0468c414182820064acc8cb682830a0c00c826305de050420b8ffb0a75105e77e86590cb610c44058815298e11dc1b984991f6220b422c884d095e1cbc30342ef97ce2df41e98a2317390506a63818505de050430c854118a60f4c511802a8283531c23b84ad09220504acc841720b112b66298c23186205a46f8846f212610341c688bb0c9a261c66c89450b6e06343fb84cf10c6311c32d8ef885df5964a6a8c5d06e60f4c605426380320a0c17786870422531c25682630aa21a72256c80b298e18242a0855907a620b424c802a84c7122ca638e0f031a064c1318efd0cb2196c40584fd0b4d0bbe141801909161a1ca6382ef17ba2ed42618e8717a222dc2c5862f251e286c26942efa98e122c23b95bb0d0e0bbc30c8d95095a35d2177c6871c1e424c0c98d5c8507006410d94c700b215e41778b7d18a6311c60580df05050bbea6383c7091613fc24594c706fe53542bc85750d0e169c8178193118a0bbc45c93fb1ad515ce3bb85728b4b16442d245a78d0e33dc0c88d948b4b022c3ef459798fa037c9e74593ab322fda1e2c62f0789161e30c90468b0b22fcb20457986fe04862c8812089fb13f424c43138c3a161c13c4121a07a543c18981208aeb20544058963086256fc03387d3105a21322b9c7f72c6d15c64ea894d0dc50f1641883c4884b0064a638322878b10941e2456f8b123f6a2a4c58b1cc108a666e82291a5510862a48b7c86f30de42104309a1e6438c18491328ac311dc40a89631dee3ec4218855b88b24f52274c76108761f8c01d84e910a5156640a8431109d155e003853781da14da1e3c3c717a2185c5ee45518d22257445c895b251e2df45ee8687091631f47438217173a2ed40c6880b1dfa126432d84fd89fa20b4303424f80a20c2c17d82f9057e2ae412780288a931784611454798fa33da2a1cbd1099e2f7202cc58900b115065f386191bc514fe63e8c0a8a7b1a1c0ee453b981614e61e98c5c8a6f3fa429ac0d701be2ce2299c33f068e348a298cb3907a62dba297cd332d4e30520a0c4b50282234a295c1cd0dcd14a62078986877b00441de42098b120822023c42b008d129e43484a684c31224130446586923e4a0e7c675039d097e232812904bd032e9db80ca84e30dec138446388de118a23ac43f259109a61b2826883d310c40f4419b891a066a08fc43d023d10562428414871f11f41c741459dee0512140c007050109fe415827e827b0aec09e40c9967a032205dc49301750d5e48382bb091e0d6cb4d847506ad149e2428aa08a37184ca1745198c6a188a28ac4711e1d141e2428df8882f072420b40ad88f202b21fdc689210d0fa633a869c82331c7c3ca40598c5e13d43af854307d20fec273870b0a0e3b9c42f81190fc6262c02c45138906121460a44d98906121460944cb89062d1a24ec67503e711ac2b141e181e6132a026c8151016258c425882d00cd006602681f310d2078400c8c151a8e2ea46aa86870ce609dc8368d4a83e734fc0f0c04d003207cc241886903c2136413b83230a26127430483c70ebe13d42c481190a860fec20495d708d6073c250833b0fc512760f084d904ee0c8c2418e0f03261a1c34e895d1172256c947821901e609dc23593110736365440a849c8a2721a426c82770646120c5ee84ff0c12185c5e8875f09ea162408c8507081240f429344ff84ee2f7434384ef0d3a2c1c4ad895d251e22e410c80f30b22132c7438bb489b32f9c6ed84d905d621641188d2289b319cc343852283c3313c5be8c5d0ce609dc62986190a2a1a7432681e1099a133c623862f0ebe13d446f44ad9dd240ba1f4c59f0d2213d42c4875f270e52dc2a184d904ea022c94041f397920fa40f9449d906211ec20f84cb015221321f4c48b1b6219cc34883e90c12187430c8da71b6a167c1fcc681102644a475c862487d31a1c7079045031a064c6b28d8708f6205477e8391083e20c432d865f08022134b2793cb129e03243034307abc21a72182cc7d1a0907ce00c8c3c809b07cc18284850d0e013433a86a112b625744b2928f1172247410b818917510c160268019182907ce69f804d8cea01320c4c46b250a0734b3e404d8312120c026801903e61a1c3508965123a199428e895d11720a3418287ad060e35c46758521169d0c1e28e8ef70a363452182c189003201340f986870d42257445c851283e7313c0f9827718a6))) (q (ReplayFast.packedGroup 6 0x594179941c8453087c00c8368843f19cc00c9683043e184c34f822912b6257461e83f9251e22e470196a7060a03cc11d8d8684535a0c11481c105ca30c40cc908485cb19cc309869f12ba22e479982e508960f04221852f066e0832114c6732d06184c34f895d117208a429f8373251a1082114c6730c261a7c4ae88b912b64a3c1728e0301e619cc0ee8df104520d9c11d928d19d5087eb4186731b72316458281dd12b6257468e928f11720dcc8178df11b324a346bc4165843e05940a5442d82264fc478d43f9987a34fc1728db887d703a41e3c7890f0601d21dec37f29a90da64d18db885cb122c7994019801600645eb41b58902364a077c485189d006600580ef000e0b940768019036a21a45b38d151bb603541a48fd306ca32da0dac00b05ca00640a78223189d03be005801901de0b944348ddb08d609dc6e98619262222dc94781b5189e125c0898a6b274e364c0c68528836b1a1c81792831b2606344189091196d03be00c8369092e044c9d38a6b0d260b94077800b0cea364c207848114b20ff46e98d71088206d21b4c2e50016313c0a7c46b0cea1a1c242814f0d3e158c29582e085cb002c1b48db081df0064005836905ca044c5358db104ee364c0778dd285cb09dc00c81450cea002c1b483bd001615041728619029e31221ded63f19f615c46d443698032002c23b83a3196d0a165f38869179108763398b6907d60872015c673005507b61b288d68373208c9ef401f8ef60d2c00f400b8032088c005402b8a6a3464015821c836b1a4c100859f0c4e1a04409866d1d72173cb37870b289501ae9d381b503720144535820108fa4da417a83bd00d5076e2078abe81df12040f6405986d603ba00fc46911ca11242cb400b8016007c5be400b803e0064005805917ce21a45e4811f88ee0e8c5c94059803e047c5838007173a036434381db179212141a4827700b203b45ee8bd10a862bec2618fd7081257ec5da41db803e00641b486b51725047e005801f0032047c5f388691792123c1b389bb1725047e3438019028a2e7413b867318fa22e44ae869d00b20f1a005c687003e19cc0ed811f000e1a844b2891d17922c1c0058b9c823f076c08f8687003e19cc00c8bc917ce2c14ab2895d12ca03cc45c891d0eb62e7411d82bb06ba2ef41cb8bb52c0a033c9578b9283b7047c343801f0ce61a5c27e80070d4225744af8be7160e2e7449c88a5110612b20eac16d02c6000a08fc687003e19cc00c86a112ba22e40a2802198fa2e7200fc02103b6007c003811f031e09dc0768b1701ae314c30c82851fba18bc623411f804212f400c404d885a2a22010c68703b6007c00386730d2e0084026811f09fe036407681d51fb621a429185990b3e189c1fc44ff9a0a21a4691411f803e01340108687000e006408f80d909fe0d9413b80ed1fa60d240c88db489ff1a1c08f8277032232fa08fc0070ce609dc28f404d8032123ca638477074656f47758c8d197e13fc64d402183b6007c08f8181000e006413b80ed0a6a153c40a847b004211ec40a86870ce63f6c054804d0c12112c34e454f87e606147e3411f803e001c59c8019091e11dca6380ed09663bac08f83f3206d12f623b83a317ed12b606c877b069a157c09a87c30a9e12f2183c4932685076e00f855681df1e94720836b022e12b2059c42906c6099c059948a808b135c575401f89fa007c02280ef031f30f44348c5c81df006400f84fd008a051413b80ef18160644629404580321a1c022818f03aa21a46918c7d116e4a3c81792831b3a063441890911995075634386731a0a0c146df80df0ef622f445c893d12ba1a740c8855d0c1236d4266859f0d02204c2e7418f8d0e063c4348520831f0bac3438673060e0bac1ae868712b6257494788b9205e0ca40568d86831303cc11d40458032076c34382770a6222dc947902f008a169a00fc4fd031e062400f81d50aea19cc582864f1816317429f80df0ef6565a2bac95d11724c449428c7d02c215ce42b8c0483ab535c4a681d4803f00640c7801f01df0dac34181170b2203ba00fc01909fa063c0c4801f0aa3257445c853e83131a1c2a88b0512b625744b2928f117224740c445518d0e2c140e7c95d11720c120c7c4fd0032063c0e781d5084a1054348867307fa308c6188441081e296462941d5ac7e2c120e7c18f039e075420a8965123a257445c846b26224a142518161081e215c61541d5884a00620e7c18f09fa30f2056c41f0159063e27e80190d0e19cc0c786a0829f11ac0a781cf2cfa22dc0ea8eb2831f256c4ae8965251e22e448e818f03130624941418f8d0e256c947902f12ba22e409486730602154454c8df1031e355c34884411b0515464ae88b906ba08ec6f8810f1aca039c95541db828a006200fc6730d3e275430e81170f4a007c1298c3e829f4a1423581cf03b659f2077d5f5029e05442a980ee8a83011400c453198fa34149888d18808b0dac08b87a50b2205440a785312c7658e402280bc8a3f147c6824279892609e2298c11704a513fe343858689fb56e400c44ad8b225002225c95b12ba4a3c45c902f0a8d109608b823a882f37c463e8cea8783256c4ae928f117240bc1abcdf11ab90cde067835685df053c0a880ef808a03ba13cc2bb2c5d05064a683e8803305046a38141003219cca638ba91a96) (q (ReplayFast.packedGroup 6 0x4c0028db1092211dc4e98005196d05ae00c8dd68027004c0028db10057258c40a847b1dee10c4775948f0ab5004e0028c4f000a004c30980192d0636c46b895bd02ce17d46c9401380325a0c0028dab1896531c6e7861902d256f46c78aa70bea23146b688b91dee1b8c687400580320014015801309360bfc34288690ce605ac6be91290a4505ae30986852125047667581db1a55004e00c80050056004c08e86130d0a19cc34e895d117205ac24d8191225214c20c8c673082d05ae00c80050056004c08e86130d0a21a481e8521013e3bdc3fb816a823b126c0f781290322347463e88b9122e16440928d4f00b6076c3bb8963023904961b581130b221e9409286dd2cf1064624d81ef10d240f4290809f1dee1fdc32686991bbe3a246bc411d88220f8c646803b169d004e00c9683005619cc009811d0c260fec2a8869c823b5a0c62c8d1d032231f46ef88b722524a3c6bc9283205e3ddc08e81e91b31004e00c9683000a00ac434849b0ce640ec81e85210d021fdc0f786131dee004a0edc46909062a3a0e7c41103bd01862079040805700ac03080050032076c33982a32cae073a0edc02b00c2001400c847d0ce60a8cb2b82ff0d3a34044ad895d04be36d2015c019000a0184151821f0ce6076ca6389a304c61a1434e906f0055098e151867316d6098c6ef41db8032001403082a3043e19cc51182810d0a1a744ad895d1172250ca6382e503b62da210fc019000a01841519683043e19cc34e895d11720c1429f84772b76112a10fc019000a0184151821e8583059c9f142a38c26186417f94c71bbd087eb4186730546087c0c794c718a61a744ad895d04bf22e44a181da843f19cc0ca869d1c1e256c4ae844309124a3c45c82c11b0e087c0d9825e858311f468094e7261636d2151d68305fe539c34e895b251e36645538c58853f11ccadd407d8332065461240618546184c00c807d00c20a7cb2b8673039f073c34e40758b2200ee3b0837d08521f843f1803b0f1201d442688070ed230e2151c01900fa01846dc829f9ff619cc14f86130d0a1a744ae88b9082d0a7e10d849108ee274ca63801916d619cc34b8cb907be098a030c07d0ce60064b4180611b720c1430996ac84db11ec40a8963083e0e443c4878327aa01d414f41e990b218e41f5406188ee0064b4180610a6a03b4a47945f2b7607047e6833703d1018600c9683298e1a5c1de806104da184c339821e84db5a0c62c8ddf1b32161c6bc42398ab6258a0f4c0ed0ce62dac15182391f9a3f6c1898589184d01861de837f298e2dfc40a843103d21584a98876110aa19140308ff480fb01f4339801905d63bdc13696572bce1a7414ec95d11720ca2136d03d0fee3bdc1758a230502184c0b5c67300271a1434e895d11720f041d7816b002501f600c807d04d90a6622d934a80fb184c81e81451dee1fdc81d86810ce601f414c8d65208634fa14ccc1713d230d203ec613028a3bdcb41807d0d3a256c4ae928f1172097c1fc426d8f1a40f4403950f05020ddc2d2421f843e1a7212fd02f2aee29a210ec34b112d034e12f80d283e7304c1a58bf883d707743bd95b080ff0cbc03f943d26d1076e2cd930b0d9a05a414c416585820c1a0a7cc7f0a3a31c2022ccf70a3a34ca01acc0b0a3a3052002c03509360064002812903de0b445214005806a0064002804508d6053c521895d12ca22e448e8f030a8d053e14e8d9903b63472022c0350032001402286730d0a184c34f895d1172059420b40458ce62dac68e814f01be3cd463e8c591a9e22f445c8113127a257402281dd0c9e1a8c2af86190eee50746ef40459e6a353c3398d7927360d2c662946f1bcd0016339800503e607ac34286130d3e257445c847908d6083498580cf043a11fc2409699082a2d546ca82bb02260d74100941d1cee011210ec46b0d3e259448e895d1172128c3248409081e0cec40a8229193507ae33981f3053a3664235840f1cda296448b891b1bbe22e449c893f250a058458286a30c1207aa0f9c3c3043a1a14309869f12ba22e40f9848106ad087614e821c800b19cc002826d0d0a184c34f895d11720592136c14f18b2025e1c8849504024da415e84791d7a025a002c26d0ce6001434286130d3e257445c839b07810fe66f88c22873709b433986850c261a7c4ae88b90736256c947967b0d2e1084089813d15990f069fd8b4e87374fec69540058ce62dac10e8d4f000a044c11d426d8ce6120c10e86850c261a7c4ae896511722474332846b073612941a2809f1af908761fe8d78837b117c22a83ce82cb4a140b0822c806b059410e801903de595c01a86730c261a744ae88b9037a44a46da403582ca087400c81ef2cae19cc309803516b906f6af686cc806b1a744ae88b90379005e214836504ce00d400b899d04da51ca1b4cc7d165d08b640a822c843b059410e433783320654618421d8a6e087433982810d0a184c34e895d11720b969698169298e4d7c65f421d8ce600645b58a430d0a184c4ad895d1172250ca638b69043a166c0b4930b053316dc223855482d705ac28d4229848613dc14c83d0812f107c40a824d279601d404b9504843f257445c8df10782308a0b2c019043e08a434286131346077468290931aca547c0b2836f194905964df84591e4e045434a881508f214b47dc84af079a) (ReplayFast.packedGroup 6 0x39fc02183a5076a09dc5bc81c11cea03fa1dac18502ce396c07f43a788da23e4b03887881ff03fc6ec43a59b3601d6664807504d508e621884771dd6205411c439b815e4a92127c42b049d0d5e238961486470d0447343078c36018216bc679072252341e681610fee3a3a166c6e318fa3742135cbb904d636f2103c48108d2128448b8167071a081a0b7c15502de000a103c8f91172082c10383b1076a192c16b82cd074909ae1918dd881ff11a40b380fe848f0acc28e891928ad090e0d180a70485057e0588eae80f3366c7c68de0809f015c0218307073601e4123826b2be6057c60f811309760d5c32c804f0f3658cc42f426b86d60e9c21b881512c601743c4845908be0e54033807b26a20cc2123c211048d09a622c845f072a2baa123cd7b06260a246f24079860e015c1cd804307d601e420583c680f33324af98761087e091c31984ed28921b443c18078848f0dac057933104d60e74af98b11087e1d8413482470c865a2c656822318850fae0218057073608442338d211b360e342058313199231f46f295f3117609dc11988fb1bc205c41d843c7844630b21d3c223183d0e6e02b8307008633241c4c36b015e1d84b3643079aa60c1c6908d7b0462258a183c3071a410c961928d00860f0e741c484830086015c19e82b3060d0e260218057071209b46bd438987120e742c8803b18d90e2619e82b308d606d411995f319910cde2158859078e2f7a195c2332be50c2e1be80af26610c1e2348afb036a08ccaf98c8880af015c6ec42dd86c60e22049c35d0576024a143c1110049003e971800e834f205475181a3937e3c9c22d81a3034e0244028887c849f06c478a42439e4e04540d181a700a2052a0fac80b08fa0f24127830b04aa196cb37410182c20b72051c47d0145008e40a83a707362a9401183ae81ff19ec06f9695117623ec442840b071a0ec42278afa80af015c6de40939e36175c24b81130346069c216805106ad015e6f483230086015c049822318b5028e31980a2812711f42128d9b1a02378419b810080af015c62d8f27022a068c0d38051057a024c053814b06de332202bcd53068a11f407f8d9b00ae04066f28633048635ec40a843701470a1c0514057868a0cdc02b8de11af63e1c31e843701624a8a07fcd53085603fc6f281b11c8618cc05781fc81ff10ac241846b0cf62b9423e86891a023784183859b116e22ec45c928f128a245c72982170942040407f819d19920634094836f015e3d640fa81fd0656058430484d10b6d0e6e1ae82bb07350f7e0b08a8a810b04440424323864637a21abc0af06c6052a191c3df04460f7c235951d1a420d5c08b80df06961dec63e840926e6165c45e8233056224f41f58d7b08f6205477e9129079a37841c88ecd064613546e543eb881633244f58d9a87bf354c1e98d20814b02c405243c3831a07f21e0c58b0c864ee21d7c17502f600921cdc3a709b90e26213947286a7026c0fd42758c660d4a05bc36f016d090e23e950f05d618cc6f08f8d0fee21843c38cc904ea530205bc243086602da15ec2bd10f90d5e1a58afa867318c42a443379c9655044628d7b1172205471a8161154a3322195c29111162a7a191cde50627316c6cd82fd1a410c1e71a8e8702c208b46bd42fdaa6e31f2172c24b00490b0679381151e524b3ca28930684c719fc131404397ca4e1402141b581be4dec63e415fac6a3bf208fc67b01be113457d404397ca06d45f38bd7298e2174ae180432b56587c3bb84770cfe56ecad781c3023e07040c283f315fa412208fcb7d0cf6035c0af404397ce047c5eb8b9d298e2174b0f87770cfe010c1e98b9f174a569c5d14263ab5e070a0dac1b504c62f9a151c3631339098e5e48bd7173a098c1a595c3070a064453a426384c62f2214dc19d0535098e5eb82a3173a11a43bd82630322217433f8b0718fa4dcc2cb8edd117a08cc158844901e6229449e8b9315f604dc2ae840907c6021c249826700860ce4155854327fe2162151c2a306962e72151cb9d2b3e2df442e8485054611a4250877b07c6165c15889eb17250a8eac3891684c3102c13042658cf65812131c34b069e2bda0dacbe7036a2f5a12fd53105f909065e481bf160d077e15d8493071106d633f825f008611f4680885d030a19fc061886510c61c2426f81b505e22f445ee84cf20aa3f5cae180d707e506d642e81df17a22f7426790ed04821d540da41dfab86077a12fc67f0086570c23e8d0110ba19fc43288630e12137cae2884304be0d645c9425f83be2f445ee84cf048343b43e0910a83bf0614120906321ee444c1a78103099e2f0a0dacb81068a2e1a0c8c0d701be2bda0afcba9160e0d1c1324037881a0b046f840178dfa00da009c199032a30a2002c0050032004c6eb8ddb0d0a184c00b8db110d2057c6c981b5081e12720afc005002600646eb80171bb636c44348675148611ac4ae88b9041637c40b083f102be35c200bc0050032375cade8d93002e313ca638dd30332184c0308ffb1ae10186237840d130d005ea6383230332184c2448e0e802719d400980050032375c309846b002e35c477b912904da374c0308d92802f184c20893fb02ce22ec45c832b116a251448b8c4f039e06646c981911a2a076c6a38017196d064681e809f0fee528c6e9415f9042057c20d8cb68027))))) (q (q (q (ReplayFast.packedGroup 6 0x19d4242868712b6257494788b90701038614a80e082773bdc09d84370cea205460a82291a7d0e06941821907024a12114c6871a8e2c14845895d067622e41148c7e859b44a416643a58cea1a82166c2f500920b3460a438182de5812166c687086e205416689630eee04ec9d28346859b20543438437059a4e944b18777068f33746a58d471a860c5606f831a859b34fc1668d54819318cc40a847b086e0e44740883107fe4f2c1e680c910a10b3666e801f1a8d04ee09d8d3e854f3bdc136415b833e37ba024c15b00920a9c4b08d3e854f056c17a420f929a59320adc20f12c2056c0248d64841f056c0834033854e00cc64b41a792ba331a0adc049062a056c4d18437049636fc33a89bf034e0b3422c8db108e20d5c06f88ed110a0f7c107415b862a258418a843700920e945ae8dbf068e3bf48948963102a196432e8db50eee36c4af6815b1a0a001c14096570c160c6c1c08da7026a190c07988551a524afa1d3c3d31b610e960248ef716ba34141dc815b0eee258a1c9c60b0c22368218ac0491ff60c1e0028bc8859b268c68241a3867e056a03ac6130c162f72024c04900ea34aa024c049034601d418382cd062721a46be42cd8cea120ca978d7d059a35e2183c1a3009201d408a8591120632320d1c075020f00145da4075820e01240d182f5086e069c03a813b1a9e1a146a381dd19b90bd60028ba88347025c00c413b90d23552083c0490936041c0d182f5027607da17ac107034604ec16fc483000a00645eb8be317ce19cc166c68508d60d1444041a39dee041e24d81a3059a041c43484ff12c609ae234833d05661ddc2cb8dda820f11ac33a8097020e09ac6918d1d0d0a08aa135cf350a3a374c6eb826b12350b360d1824b851201d640a8efd086e4e9403a41a38936060c0d181f7800a0a120d1c005021d060e0028196827711e44df81a308b205ec12584370795041e21b8e471dde18f495180af1651025e319810702f6041c0d580a703ed022630596ac809302245a3804901122d3c77b867508d6023c140868504562dba044c0490502022469586851dee025cb4c81831aa9022614086850906060c14080891afa19d4342809f1aea35c430596ad1da902261408ef70cea1a146ed8ed5117244a44ae82c11bc5012624d80890f5a034c0248b470cea120c434846b094a245c45c9605023b14d45b34049893602243d680d30276012424d87ad01a621a433a8cdd1d92417c4859698809301244348ceb05be35c2024c81508f610dc24188690936060c7a5868502c207bc1e883cf024e06ac3198459009102260448b4701122d3c4b187771672016c5b3408982760224695849b023a07bc6aa8685102a10dc9d2912912c61ddc66e8d471a86352c06a831a823b0a246aa40898276022424d811d03de1a1433a834319d659340ad88b90eee257442c8d750583182c34e411d88d60d0c0d586331afa33ac13b82b32c9a035445e88b9114a23ac48b82d9023a35c4119840908ca04dc079808714d607ec646952b0ec213cc155426b927e331a044c08912c61ddc8948815086e0d0c24d826b03de1a140ad8d231a2a34649d2853505330c6c685426b92c61ddc24d828909fe091602d8dda848319bc77e40898686120c24d8675037e11ac7a5928b065a058448d893f011207bc7098d13102a10dc9d28d06811310dc7dc839308b220541e881ab0c6601260fd8049011108fe240818390d219d423585d0827700145d4813b000a21a424d824117ad056e1598514827700145f38bb5021f3bdc4b18ba9173a08c45eb41098cea2a32073c4851bfd01662c8805880f71654a07407983fe26d442a406b8b2a589a031c629264901860ab933c80af207c1ae82bb0f1a0e3c81e903b101e197403d87750fb61f7c031873102760cca027ccc900c2015c0e4804f06de205421a8aa51bda13dc1c980e52252060a030cbb91b7a35ec02b804f047e039c1ae82bb039201841008113092e00bc197806b02b63c6a030cd9b039211f4175950f030a059c97e905518b6378403c81930b5a0182073c04f06ba0aec23e823b0212043c07381df00a2009417a82451991097e97d825e847f08fc0f0804e847f36f402b8dd91af6354c6f48483068a08fa109c2990969015e027805703c30ddc0904057809e010caf78056810b049c042809b00a102160718127063213c40428050820f59440938106809f013c69040758b220b02027c26b00ea3bf433789630eee11ec680826d102a37646f08d9b01be11c40278169041e22dc45e928f11d616440f0821b1b7a58b42078d531992044c24b84350ec20b3442a8609130d07861368d9b18b652740c983131bca0784109404f80ea09ac6ec80430efa013c6de42cd831a06649d38de482a316540a842c986d61e942c1425b86fa4e2a03ac07504d61e040e48dbd009e3762103c0a71b1506e648b81da8287153458882ae80eb35ec135807504360e9402194c718b637846ec81930912550433b83071bca050c6e581b9199101d669080751af503fe734814c80eb36f407f807504d6010c20882c91a022164409831508a6114422a87891b360e340b3820706760cf46a98113065e2bac12d935710460f9c47f88b91c8a0e9a164c07500861044236818502ce366c240838d040e0b3445b88bb11f60ec41648e5b121103fe6de807504d6) (ReplayFast.packedGroup 6 0x5fc21b863d12d623642d192a303f202840e343df9b0e06f6244819f1c3e36d2082cced02b633fa042c105044602146054105837a0214082832f9a32182c68e42e9890a0e7402b84370d0e256c4ae928f1172085ca239284850b33f43058cfe820b1a1c04281051a0a0a145828d14850b12141ce80570d0e256c4ae928f1172085c942818d02c20ba20dec687010a088c1ce80570cea1a7c4ad895d12ca4a3c45c891d086e20541b483df08d611149419285050a03cc0c6816106763ee41e881bd08b20cd41978cf70e6e3d3472581fb0c6634721efc39d00ae0da434386750d3e256c04283df19ee4a3c7258d1c87bf0e7402b80851a0a18ccafc80ed2022097629a8d14810b0974042867508f60e7402b83df0c1210dc40a80db10c2215439687610f8a1f4c50593d487bf088c1ce805705125a0c34f895d078f561c627425d810a0f1c12e43cf803e313a1e3c223189e0c1600f8c5c84bb021411181052c7e07746194105873a3b4402b4085810a11ec1ce8057086e2054144826d01b621840fa8783020a182442a87610fe24f52082c6750d0e1a7c4ad895d251e22e463e8d931c96375a06dc47b102a218c32d8861109a1fd412e4085860a0c041ce8057039202140688de2810b0e7402b8437090a021406d860b02090da621b847b047e08b2082c815073a015c1aa8de71bb6239419d8ccb0eba3b7c273839881b719d4343869f12ba22e463e8dda810b1214343834b2d3a04247a589150c12058404240d1825a19d4242868706965a747a58915122e4a3c45c928304325a54032815501b603440b98105113622a2182c39d00ae1a1c0ee964716ce57e46d842fd9de257d2035c75f016213d40354285882a129213fc0d701aa300a122c19f0a4d08fe1c881ad075e0596102816483670c146d840ad86d22d6202bc05105fa001405d80ad0366015c14240ad85fa0e7402880bb06ba02b41ce823f000a091433a827f16fa0f1c5e4815b079d09fe00c8be2847f0bf41ce81b300a102ee05d800505fa0e7402895ab1dee0a1205dc2fd073a014411f92ab017619a432f827f096d08fe17e8ef7000a09141ce805105fa06cc14086850cea08fc35083c71792256c9478e4b079f279c007423f96f62ddc579823f16e90bf61e78005003209141368b7d17c62f5c5ce82fd17790c7e03a831e87ab2c5cb208c0a879f0e74028946d03ee0e74028824528da00145f380192d0600145be800517920f1c5828965123a1d6c5ce43c7800a2f5a107c20f07d10d4e6dd895c862b007c5cc430d839a13ea16fc4710cea082a026c473009909161ce822300a1043e218835280a3009c14a8049021e00140158b7d298e258c40a843108e63bac0608459091a593c9e584af05da2c6c780953110e20144840827d1e9e41d4156907a83eb1b4c3678834821f0c1c002810f03e9087e3b282ae83eb0014142829501bb001416f8bc880a3067c5db8b9707a62eea013c05100560124028800b004e037424d81f50489009e14a804900a2002c62c8027043e346c52682cd16d5087e1e98d1c83eb087c5f140279bae002e0fa800b004d028e18d8b6280170a24005402780a207d4005842f052a0c54186800b0146002c2608687078e18cc2ac89631dfa205441687770cba4de40138b371a2e035c18d8d091da631ba013c48b0d0e1a5c63e88b7004e50621e3c3b50a6a14cc770430d861a001a1dac3d316710c5602881f5052a012400580a3000e14ea0fac01903ea014414a842f062a0d4e060837305990c560038b670d0e3adc46288b92c9a3452186c373018107d60248c4e814710bc40a80a30599014614a804900a207d4186831508f6205477b88610eee016c68e431583ea375a186cc371b560c34343843708f6205477b912910c24e9467f8db30eee0c546d1430d843e2f12122c00517a907d60288289003106be24586872bba0422093d381067a3452064cc050c2e3002028c29500a2032417f801912c609d43bb84ff048a36fa064c2ff003221a413a83a71a0901460288de700a20a5402480c902f236e2085c00517c5032661b8c4b0ce60d14241830c810b4a3c727928280a30a54024810b1b7e317400c8633086e049c2418815076a0a047518085067607d40d7831900a20af2042c46b102a10dc75180c90c663d2c2528161122a2a94545928f010a4a0c15e818d06a633821dac3b5067a348a1dad08b18b9042e14a8049076a042c1a2908a821700643198437102a00642608351068a120c62983c702160f3c23584a4878f001c1e343cf923624fc1df8c46878f2c5c9458c0a876b0a540248c3d00320ed43198437102a130408595fb1b6236d46d384cf0c2e4422085c4f50b16134c05885450222042ca9883af07a10ed600c84c117d20a345ae43b18b3e1a4427a858b0162151426d83d50aa6042c2be426584ca0d1419e8c0884cb30ec1a08bfe833b067c70740ddabde0a02007c46b0cea12143438b0512b625744b29565251e22e448e92831c9609942518065033a104c06280dd001d0e060c6816108120a2a14acd2b02770bd4024813b06420a521a3c6170d390a5660a82950d0e258c40a94c70eee5a941a34295852a0b36acc8238852b10dc4b18efd102a3eac32c865d26f22d1c34b829501e616042cc8643257e215214acd550cea28ac66e413b85ea012409d82cc8453)) (q (ReplayFast.packedGroup 6 0x185c12a8d410672353212ac67505be3a1c45c8917072e1a1c4ae82550d3d0ba61a5908a85bf11ac343808501fe338c582895b12ba259444b928f11722474064928304160e04b3e40ff8d0e03fc350428b98e233dc16e8cdc83ab082c0ea820c84ab0d546ce81e78166332a0a1c765028503fe2358675090a02144ad895d12ca4a3c45c891d2506082cb3e93e7031a0584204828b019331841a58c8a806b00b416f8035005a314c07f802d1d0e182c45c8917072e09540648c0703ce2ff212ace871172245c1cb86170c16021428e859104aa1e9462c8253188d0956606824180762faa07fc02d010a30745fd8c1b0c2e3cd460c829501621d7c2ca836b00f603fc27140358cea09541748e871172245c120803485bf00b404282df06460c940988c0503ba3122192ce870c2e22e448b8c0b056e0e5c1928bf5185e02cc6224325803e03bcb4e432398422fec00f8c1a85bf00b412a82df03e609962898f4b02e2314a0f9c26503e50b7e016867518a6090674388b9122e25741cb8a6d0d3e3164b498c3106c627320b7c02d010a182433a816f04821a1c34f895d11720b6a120c609182e090445c895d0c6629b461b42db84da33f414ece8719bd09b663e82df1b5205c46b0416f82de0a7413686750d0e182416d426d8b2209b2174c13118921a7c4b288c118fa30120b7c609053a19d43438485088a0b840b782db8d3e257445c8e87059b346445c8c7d1ba505be30486750d3e259448e895d117204a4042823102124a14b028ce5148e33a41a2816e856f1474607801f18250a76304802d04aa1a8c112c22512b90546058815084db182401682550d0e121433a826d02110a16b1f829d0d3d09b634f833b12ba22e43c5960484ab021461142419d0e30d2112c8b91d0e314a082d6871b0100b64b08201020a09b412081ef0c52167c34981ab0bfe4eac39c82550b3e18a4016822484db09b4342824104fb19d40428b391a2a33ac0a3c1470d4109b634296470cea0904350895d1172094663e8b66848f2d9c0ee8b3884830c9408242338cea36c46df80df0ef60d5c19188ed0caa244a118d69d18fa35ba0decd3f161a353a0d7c34920bd04160d7810512c236d2082c675035e06f40828d192516352a0dec1af020a19d468c8ec90902395c6ca4105835e04145b441af820a06f404281af117a22e4452895d198e088c1188233161a29ac69f8b5d1a0a03cc19f80d5026908ceb1081ee846302140d788b912ba331c118846f116e19c41198b0d1a7e34146c382b3071a121c48486510d4108ce2378d1d1a9e2dac6cc82b31d5a0e342438584846335945868d78837b0414111849b00923a1c45c895d198e07bc48b839702e211ac338804514d603cc0de832d2cbe405466e41bd8936132caee8f4a835f3a1c5a78a7119d50416a8f8223020a268c0248db502ff34646ca8dd30902102c55f41058ce2088c0248e8708de22e448b895d020a331c0248671037a09440bf84a320fe06a420486830d3e182430b81ae837b59640248397008906be1cd81fd016232aa0bfc3971a5e1474678410593460414a978db8820b182c34280851b6234146b296492b4502866da886b1b71021612080a1073a015c21b8085004e012440a81af0c22182c0829129274a30fa082c39d010a009c0d7860b00ae05fc08280a1009204ec1328c531dde50741198777048e30f20d7c39d02fe04140508085004e1a14024813b0d3e259448e851d187905fe16680a1073a015c21b8085004e1a142ed80490336182434f895d11720f52082c0a1073a02140248c0a81a711d459840a18cea09f440a839d010a04ec02b8437004e034c050912904da4e940828cc71c2606f40d7410592ca0adc0bf40a1873a0214013813b04fa034c082860b00ae02842ef822d02c259c445c89170a3a36d20decf351b8102860698471073a0214013813b04fa041430586090566028424580570d0a06f477788d9283a0f9c1198777031a085c462928f11d2245416d851d068236fa0dec1af1e6a374a0d7c1bd1b050416245868505c21a7c0cf895d12ca22e448e851d2ce205841168d8681a70e74042802701a6176c02b81050bbe0cba082c39d010a009c13e85db020a034c304839d010a009c34282e90d41034e1ce8085004e1a1434f895d117204ec24582e1033e09f467b822d02c24a1468240a18cea0e7402b80850092028413e8815086e009c2ed813b035e1844305828501a64e944b18da104623702069c39d010a009c2ed827d00ae012405081af0c160a1409d80d3070a03b47e983f101be2d92142c285025a2cd20d7c27d073a021401386850276554c34f83f912ba08b445c81af02c259c4597427d873a015c21b8085004e176c0cd8609059a09f20cdcefd0cbe258c40a884f10aa0f840cd87610fa615820cdcfab0f221b843b8819b106909f61fd867512c6205423d839d010a04ec2458057086e009c170818d07fa0e44a6a8aad079a09f49ea43fd8d0a1a7c4ae88b909160b840cf955318fa2d4a1fdc675298e0e74042813b0916009c1fe860b2aa60b841fd819f04da2cb21fec28d16690fee33a839d010a04ecaa98b33076a2cda1fcc48b0d0a554c34f82e112ca067c48e957b0a3a2cb21f8c2a51d3d0faeac38b5287cf02bcb35417f92ba22e463e8db0810b0e7402b80850446028626085df0d02) (q (ReplayFast.packedGroup 6 0x10f40528643016254ac0fe8157038d02be00d8477005a0724042843d1c125664add960d08fe536cb41913722063ab486c8643015e02cc1d483ab20c6452ca959465280e210c13991131ede44fc15690e881670a54159867508e20b8434f895b12120f646ae40af8cea308c34f839f12ba526c5f5407b899a0e62037c0b10ebe01ec58895f3190501b66d38399194901961ef8db880c7026c1e0404788162fb200fc0af29f9006e00d801e80771a1c33a83ef0d42122c4ae88b9007501162458d3e80770a547438d36806b19cc146401b803603cc01a80450d0e12140968219118a22e412880450d0e006c079848504324a3c48a93170812231445c928502c2256c0968035010a2cac7438397166a2cb458c80630076034a022c02d006a006c079808501da01146018bfb161606fc06b8f4317f23f6c45e88b90ada229448b895d1fb204d409983970d46143c584834f17fa30046088c08808b00b401a801b01e606bc58b403b9c2607ba01ac675003603ccab280c50036011408b802d0b22011c01d80850a3a090401a4047810a2fec60d8f35052901162358675003600b40428323022e07cc0228c0917f2120c1158f4b0d0a05840b88573180d0116016801b022e0adc01dc3c7122d00d61cb851d1819006e0168085003600d433a803b17fe2cbc67d8cdf0d0e051a01dc02d003600d461e86872c8e03b401d8b58806b00d40168045025a302a022c6751d9204b4289841517ee591c13383ff2d0500d601a801b0d0e091a01ac01b006900ee06f8fe8806b00b458b401b8036007e33a802d2c7e59140d9401b8036007c01a803b01621644042875f00f62c44af980451e6a31c201dc0b1010a1d7c03d8b112be632da01ac01f0b22006c01a804700ca01b479a820d0ce61a1c04286a112ca24741cb803a80db1644022ccdd052a00b4289808518fa2afc45c840b122e0112032c46b0cea351c0938dc50c2209dc6eb4047803600b40238c151e6a302a023c02d189d006e00f836b02a20dac2c882c90f4a0bbc2bf801b0aa61cf471c401f808e007c032406ba912032ca1a40659a0a1a1c0ee8db0808f007c0168c3c803f011c691801f008e355479a8dda808f007c035804702f23372023c2e900d5007e0358065006a007c691806d0c1201bc0598d9d1bce06c416e804707623732023c505008d02ce242840b157e376a037c67501fd01b6042861100da3734058858b04c2121430481e71b22239455f833b0812050c64c406d890a35bc6b48c7d11ca22dc064928f0166392c6ad401f80d6019401a806d0b56007c3438d151a3a08f4582406d8b56007c3088d0b0162162c68a86750d0e2c14845895d067601ba00fc675060212143438129039203441a5801f0eb63d2c48a891702da058c94788b925060864b028acb000501ae01a802d00d607cc0368173181101b6042802d0646119c33a817f17f2120c1158f4b0d0a058442b8c0680d700d4016808500d630846048c4d18fa22e43408917072e2fd461780af06c6099c151966d2a120ccc22a82c327fe01b2035c035005a0214191867508ce01ac062c02d181501be45c960b029901ae016801f01de007c1a5802d1e9605840358857189501ae342888080cb00d4035806f00ca19d424286870d3e0b8424e895d12ca063420488b9123a4a1406281ea80cb19d424286870b561a7c1708065021212744ae818d003e0d1420488b918be4a14057810080df00b40f9806e82e713644728c4c80df0214016832308ce05cc5fc848300dd05ce0169665056d01ae01a867503aa1214343869f05c225744b2818d1172247403581eb072e05cc67a82dd18dd07ae042823119d101ae0ea86870d3e259448e895d11721214170818d088a16ac0e4969d00d60e5c180828a83ab00b40ea8c09060a31320eac02d02fe300c2a886a282ff00b41e740e18c520ec2062c1610c7a07ec10580af18dd019634381c9088a141c34f806512ba259445c891d0eb601ac2339381250a58141a2816d02c6031451f80e082e718f4105406b80ca021452392852c0a00e40aa8173018a0ad201ac0351b6a05fc01a81d50c2e182c6dc806b1b4d075601a802d03aa30d467e853d1b51075633a808503aa22f445c893d12ba07ac3438b051b6107ae5ff8c3b1866037c0f541d584da0a720bfc0350cea0214016828482df0634204808703f9053ead18e9b06ad00d60b7803503aa05fc106814f1a3100ee67b803b18e108360428cea82ff09540a7817f1ba63cd46a5417f82fe0e2465f420b88d619d42428687010a042424e82e10d3e10240c6895b12ba22e4105820d02c20e841d482cb03f6242405794b11d75053e33a86872c8a3a1a022c14f0076011212ac0851aea021412a8617010a0abc14a8f351ae10abe242808506d635c46b58abf01621d7c2048c8d055e2c4403d425588d619d42428687093a0b8434f8409031a257445c820b02c207ec0578c8c848b102c12241d5806a1a1c0b7867505be09540ea8d171d0e22dc45c928f12ba4a0c663869b031a346c2a48d0883ab11ac3438129064a34345298b0512b62574ab28179251e22e40ea9282864b12143438e8702e222dc45c8f4b251e245c4ae834525060e5c5828cd318ce063416e8cee84ab05bc01a82e91bc619d416f84850d0e3a1c0b888b711723d2c947895d067a4a0c34f8cc7031a) (ReplayFast.packedGroup 6 0x1401c837706fa0dac5c38003000a065c5d440398072000c00c8124807300e4001800517522f24001818280731e3400180570032001434b809f030a138c8318645027e040c89b897f0c222f62011c2bb047601fa006c05100922dca001c01b2bde006c011835d022e02bc01c8003001a19d4212803b0162190c2c5814d01ca019418c8e608077006c011842508fa00e415d8003001a19d40868da71b6a594c6d88065099e18cc884402d85e6052a011c02d0046162c00d80af0c86000c00686870cea07846d88b050076257407988b909a60ca40328437102a08b41c88ea3075e09342738062805b008c00d858b015e190c058847d0bd2027c3c3802d02fa05dc034816309f215fc693854a8047011c001800d0d0e19d400d847d1b6a369c6d89653099e130c1df8d6512ba002c40a894300ca008c0504047800600347c3863d0d0e19d400d847d0bd2204c1c3809f02e6011435083ef12b62574079928f117201ac10b818d1b72359472591c11b0e058421585d5057207ea011c1611e6d000e00680030072006c18086870cea04a402386a112ba08a445c8a371d0e008c54840478036109434386751b2a1a844b28cbf123a008c1cb8d7480730bac00d4003801a006c23586870cea04a4ab2908b0d420cec4ad895d12ca011c090928f117224749419605250a4c5c0c68155019e00e40b084090266000c06580b71995000e94792830d0e019c5408002819711ac1aa8d7d0196378a099c0b11d95011e00d847d0bd2204c31e895b12ba259494788b9123a4a0c9429317031a058420485d503f606dc103400d808e003461e402d88fa17a440986810baa174c26d85a302c601aa006c00d0676006c1ae80470a263d2c0b086751f021a14b41802710ae09940164047aa5e003419d801b06de26fc23f8ca50cea3e043428cc4801b06f40b681170036090c057800d0162162c0a680e5008e06d4b4140478cea02c408b858b029a033cb0288b912ba0e92006c00d003605b41218675008e193c0988c4f188e0efc4ae88b9127258147438133019e3b04611404782da003433a801b04861a844ae88b9250a0584b0280cf022e0aec23e842509ae0bec02382691515011e6118965123a257445c8e87072e30aa006c01b048616ac00686852d0605fc1c3400d82da071c33a80b1022e162c0a6801b048611f4212800d0bd210241798eef043e011c61141c780360aec33a86a112ba22e49428161038d05b60b681bd8036090c61e416d83aa05b400d8243037a1a140138c1518ba00b41a28264837b006c12181d502da0e9400d895d037a22e43428131004e3a1c01641bd8a2611ac4b2891d094a257445c801b03ba0d140de829483bb4a140b086752c0a033c6288e8717ee02dc01641d58036090c33a88130d02075407096832c8a162c058863d0cea581494280cf02c205347ca85d309b6168c0b141d58036090c28986751f0e0e1c01696830d42006c23e85e9102611ac4ad895d12ca22e448e9285094605841d483a1075a071c15882e71d8624220e3c47d10260bdc7ca41bd8cea0894350400d86ba162c08b8425029a105400641b586320ce20d7c1bd182900b60168c2282ff31640708c5282e71a041b885d282db078400d4163815e0a1a0a1c41d047d04ee3388346826719dc75a412788de36b2086d53904bd042623881b48203597c1dc40ef869e3b72022c4850089038e1d980428017176c00540d38406077a017c201005d01461ce805080af0e7402b4027873a009a068c39d027502be07182bc800b0724002407980920c72033c869045500fe43485d0802f00fc00b402d8126012200dc01b298e00b2020c673028d00b600d8067008202bc59a802d180a19d41468ed119a9019e020806700f21a1c13e407980f21e0400d40af808202ba062c46f019501e6020867100ce083400d80851c12123c057807901a20a340628cd081a32cc4062c46f0c2e032a057c01b2b3231c2033c0c500830104033802d0262591a033c041015e2da2020c0af00ce03b40204067820202bc06880d301de18243058b6b003611dc21e810d2d4a0b3c1e287eb105a019cb0e865b0cb210e41388b2681df03bc23680ca820302bc06880d3020203b4084860b0c12006c076802d08ee10f408696a5059e1fac18b83c5105a019cb0e865b0cb210e41388bf6821303543219010820302bc0168b1301da3fa2077c02d010a03bc5a78671003611dc167828d052903be0768085161e03542c4900c81a70344057801b010a01e6321843d08ee3824add8a13091e02d495d87650d4a01e4155952b26c5032e33881710195034601680d10c2e034c62386872c8d034e0578b6281a30344057801b087a03b40698633202203bc06a89c881df0dec3b091e510a6512416a882d00ce49d2069c671005a034c076802d010a03bc18b86852c9503be58780b31695034689b80d1005a18cc33880d3ad061a7c710895c81a319c400d8477087a02bc0688a89005a021414a8c23051a2d3a068c01b08ee10f450940af815e006cacc8cbe815f02bc30b80ef01a2034c00d843d1c12566423f8cb102be063407fc6872d423a1a077c01b005a164a068c01b01a202ba069c01b010a566464640d1ab32006c016808508ee56ec05292a881971a1c1a9869e819310f478a40af815e18cc89b40b38d0e19cc06f8a06814b)))) (q (q (ReplayFast.packedGroup 6 0x37c08b963f27fe0c6c1298da680b3007c0fb80390c66007c6d8867300b20bac6da952f031e58fc74388b711724a3c4ae806b0792030c32d86d52ca61a72035c18d0362085c2448d8680b300e4319805900d31a0440988590b3e0384ac64059803e36c427f803918fa22f449e80df1b6a36fc3bd8ecd062201b2023d52f0073007c01482fe803f007c02380390031011e00f800500522f8c662838900b100e602c8633133e0ffc0d88e8110621d7c33182fc805b19d40f8401f803e0064016401f83c200b419386330052009c01c8c8d005a0c9c01480270c6600e463f802d0c660c9c0148027007231c400f802d064e00a40138633007209dc64d8cbf0816011c7434039861610fcaf9876110a621549b180112c65007e0168633194a0c2c21f876104f6007a016c029000a2f8c0168d4f1bae00e419e82b302120cac662403983c23472016cdb9005300b4adc802d00521a1401c88690cea01a46b281f722520da46da8d870c161a744ad895d251e22e472581b3012630f2034c0691a0211541758039005a088c4348029031e00b40d988b7251e329472589eb1b0d01a601c886900a30e740314039805207dc014802d00a201a41b49129005200e40c78dbf090a378c0358d9c80d30c4c6b14051805200b4028868105d6204c42c8d010c7a176c7d58ccb087e3b4c5e688f10a06563408b93ff2a890146014802d0d0a00e40c78dbf090a378c07f806b1d0e06346ce88b7251e086407982dd199500e6111802d80720144083802d08ee56ec002802d0072531c5de8bdd134655045be4039805a5884016803900923824a63810f08fe35d46ae806b184500e6016959b0bb60e744d194c7014a1a145fb80391b2a130c6c64039aa8232fa016c02d005207da016c029005a21a46aa848308d600e46f1860b0b3601a40c7806b1b3a10ac03a831312c608b423d82d71bb61ddc0bd817500b613fc05782ed05e6058c1d7809b029501d630586750d0a3e92035c60b0cea0672034c59b0c1611ac33a8d5509060124a948f27022a3a1c0b88d9d031a22dc45d88b908160e3447e8949128a245c09383e514ca16dc0ed84a1060634b471f8908807300a443482eb10b209ac27f40338c1627a2016c029006634fc01c802d05d60e9c27f402d9b6200a421583d309fe018c23e80af102a258c1168391075e0f3404d811105da00b201cc02900d2063c6c38e4b118a22e401c82eb036500e66c38e4b251e256c6da860b007101a6024839d137e114468080638cea1a146da8089065100e633a86850d3900ce6df802980521e040198b7f00a100ce0f0802928be1644014878104360ef400294c700662ed45b88b852a822e2a019c37f08761d8412d87e100661cdc9e9803313fe096400892de805300a44b187771dee205415391290cea11ec34285db0072015c21b93a501b6018c05488550c121a744ae88b9250a0584545839505c60c2c65b806f18e1018e2ed80690c22176c41180570496018c289806b1ba6364c25c8c4e80d71a140378cf7033a302a034cd0b1b8a016c03180d080733bdc89486851b6a36c4682860b00dd00a60348029013e216468080050eee114422a803917ae2e7402d962f175100e60148d0108aa114442c88130d02176c31e833701d200e42ca87c70fa21f54ac688f10b4210fc171833100d61844658406b861231fa01cc0690052027c42c88130eee176c0358ed3007232dc638805b18fd01ae014868110b2204c3c48d01066e18f407484570f06176cac686610cce168404e8eed0af500a601481e10cea01d4342800517ae2f745da8b9d2d5a568a014c06b0b2a02dc035859500d219d434280a10d3a0ddca87847d207a1e3409f895d0fee201c45c80b12c0a033c17c82fb057e00a43a787db156e1cd41858257014e02aa058cdc713d235aa035c1e100d219d4059875f0162503c26695312be601ac3058cbe80d757cc65b8c71197e01ac64640b3816602de308860b1b8d02ce0f08685014319d434e895d11724a141fa80a11ae201bc67540a189860b32034c069060d01be33a828280d301a4409806f00ff3b4c652406f80d218f40748d0108ae115422888590f061e2419b88130d02176cac686610cce168404e82e31dda0c2c650857b0faa0cc41848c7480d319d403485950ebe02c40f0940f099a54c416d88bb128a01fc305859b03a601ba03fd5f3193d01ae2cd806480d319d40f083930d0a5ab416d406582e23edcad140638f4a0b2408b9678808f22e40dc4037833200da01dc95b12ba4a3c45c8e4b020900e61b585910592045c3d2857f02a22c7a010c039004200140018047298e038c01d815b1779011e00c810a807756f401cc0210d0e000c00c800500ae00e45eb8be317922ed4339848508ce09145de803b17ce08741f78189173900ee001800500421a1c00c8be300ae2ed42338245177a00ec5ce8003003200145f18bd7004202cc308831f03d22f4201dc003000a0084343801917c6015c5da8467048a09e45de4039800600ec001800517522f240f081968043000c01189a30041008e0028b7c80430084002800316f9008601c8047000600145e4800300320014011802117c20c540b540218006008c0028bd70d0a000c0028b0512ba22e4010402386ba125c0898201000600640118a6e808f00e4001803b800a03745d440398006) (q (ReplayFast.packedGroup 6 0x3a1a01cc02d006607dc01c88690066329400f8b5d005a011c0c7846d073a19d4b268a2b117203cc4ae807b00c607bc0788a6b08fe125c6c38d3f071a08ca03dc033005a204c6808ed308a2369c078809705fd00e601c964d1172245c0168033008e063c6df8349005236740d484951bb63afc232406b8c160bfa023c047003e00cc4348b5d069a1a1c016839d01aa593410788b7117a182494788a5026e021c652843f03fa0634035821705fe112403185250a29011e01c8687005a00ccb2688b711724a3c4ae807b0276011c04dc43f1b7e37349418643016a0f0a03dc039005a00ccb2688b7251e22e448b8047153636fc6aa8de306924a0c6808029031a114c53b8d9c80b700b46f14047805a332a01cc01f005a2dba019c00508ee016c1d1803926be011c03d8b9d1752068c3bb96370fee00640198be280f7531c01c8bdc80b7001401c8b92808f00e400280a480733b4401c849b003e531c4b0805b00f63a1c45c895d0cea011c605800705025a0c16040479d0e22dc94786751536011c66e407b8262352c6e98f43116e4a3c75b8c5280b700b402d807b00da06bc29c8c4e80f7593445c895d116e4a3c3438a9b027601b4016964d117a24f406a8d471aaa350c6a7877b18fe01ec2ae405bac9a22dc947802d0262352c75b81a318a21dec6244039803e10f423b803915122c9a01cc01f298e024c33a803900b6011e023828080b7007c59c4039803e00b4a63809316ce2d1c0a78b6e805b00b402d8039000a05145ce4039858e016c01c802d003e00140768019014a07bc02c80a106922f5c06c809a814303547ed820f0b1218445df409b9fa60d945c9405b805a051400f805b01da0194045809b0d0e088c605409b9a32130c2b78d0a81170514076809b1fb5019600f825c80b7028433a805b003e00b40a280ed00720354b2688bd1172229448b80a3069200a4032813703de021c7e9824f0115028e01687a5003e051407687ad0145029ea04905e81470354180886d135a26043608fe28143016c00f802d028a03b404d80d51fb5026e31e80e91a02115422888590f4a1f543e88331066a23c409196c281170d9464d40658692593445c89170052257403680971b2a371c6088cbe80b7016c049802d0f4a007c5b38b2706ca07b471d87772b4e2d8a02dc039005a007c13b81ef0136088c58b40598d0a2f8a01cd45f005b007c01682810072027c81e87f70066352a01cc01f005a0a0401c903d20761fdc340800500662f7201cc01f005a0a0402d8039207a40ec3fb866f0d020d0c0198dd31e86035c7cd88b900b2314c48b80f3005259546ca4039803e00b4140803900b640f43c6903b0fee19bc340950f100e00cc6d48f431172257404b8da101161d7c719402d805a0bd4016806500b6597c01c8cdd0cea590445c8917005234cc00f8337064e352c04ac06d03dd00a6205802880db1a140364065807234fc016c03900b6040403280951a0a2e74241802c812b007c01c806500b60404159800501da2f5c5e481911c32120c08f406580b600e408080651a0a119c24186751a2a3d0c06b8f9b00b222e460580f3122e1284b2a840b19ed019600f80ed0566072402d803902021eb433a964101aa068c45c8777122e2164032848303b63864226406581aa0acc23686752c8222f447582d9046a089c4528db110da36d44d789b300b204dc44980f701f6025414884cf0c2e16740324039a91e31fca478477073a00e41ba8212807300e40028b92807325845fb94c700b62a6c46288b91e86593401c40978d0a184434e405b812e028c00280a50142007c5b38b5d0996016c0f78281064e2ce4aee8a830111016e02d80750125016e00f809f10b22ce43bb8b6700b62d72051c005003e2584583409d81462d9a04bc005012e0294050801f162e026c0f7828104ee0c9c59c809301123a1c04e88b6814b007c58340a1803e2d1a04ec0ed08de0acc749811d1c31026e33a809b008e024a04dc01f013e0cdc31e808901d2392c41188c5120222e40564097803e2c5ca638005003e025c57c80191606122cade8afd01fd025e00f8b47003e531c24d967f0916025c5b58281064e007c07687ad16ce2da44368b39023a2d5426189b105662d8c4b884c90ebe1d2c7174097a98e007cb3f8b690986182c4f482a916c5024e00f8b688113007c5aa406d8c16083a034c1352afa085202cd28705a5011e34280891d0d00e67438d0c8053119c959401f803e566400f80590182007c01c8029008d016600f803908623232023c367004e323201cc0390032007c01c95d10c6610f4704847f12c219d45fb9693008e052406481ff031a05840d28216808f011c00f80392ba210f41b986332b7211dcac18f0512c25a4c5fb86751c1211fc19d94c721fa01648e088b7251e085c0c681f921c20f6c0af8c95192640648028c9080b305c41d48cb318d24dcc65e4047803e00e43c08018807300a4085801f0052566c662401f803e00e402c8869008e0c4c77e9129102a258c02b809704ea10dc32e8ddb1bc61ddc319818f09fe215434380df27fe0c6c2558dcc808f01644348039003e07dc3198047031e121403680691bc501b63438e8701fe22dc0c6928f043203cc19c84c31b99016601c801f005201640fb8db10c6635940139129102a258c04b8275086e36d43bb84ff10aa) (ReplayFast.packedGroup 6 0x1a7c4ae88b900a2010401f8e5700450106005812c805719d40058005000e009c342869f12ba22e40158961007d00ae0058005000e19d401386850d3e257445c8005000e009c0158f431ba500ee005815b1ab900e6005815b1b0d00ce342802300162d7458b8b6708ce19cc122956516aa03cc09e8b26804f002c00d80030501008e01382f5004e008c33a80490016006c0018281168e1a14350895d11723d0c6a34027800a008c024839d0016008433a800700360a0434280390076009c005802105021a1433a809f006500ee342867500160084013801f80162da400f8e868073008c0248039000f19d40058021000e2f5c5838059028d00e6005802100360a043428023009200d44b08022806b002c01095ed0cea591416940278016120c0974023801a00d460a8027006a008a013c00b00360a0401a8027162e313c3c686750d0a002c0df80d70d4230f44ae8ffd2c6e22e462987f729ea182c7288c23099e08246234035806a531c0058039003600140768fe903222c040968bc0807300d404f8026806b00d4005801b050200e401d82950056352a01cc0270016006c1408b6900563bdc5a74035801600145eb8ba9006a2c1a013c045000e5a0c01c80272252002c6118041189d0116013803906a2001cb41800b0d42257445c804501a2313c042847900ae06fc9698c3d02c210bc7dc881512c611641e882ed09690116611803f9e86313a01ccb17004f00e40688027007e002c01a8dda807f2dbc013c03901a200ec01f802700ae002c2ef8b5516ce067c02f403f96d2009c33880d10916002c30582e1033e2d540c6808502f22d7455684190e7620ac24c4039807200ec003800b0d0e351c6aa8d4f0ce62c144ad928f1c9634ccade82950d0e011469f8467007d00ee0058675051900e65a3800716d6122c01c8b5d07da531c0058b690c160b840cf95bd16a900e65b386870ce600ce5a78b6f08ce019a016c479083a05940a18391291a06b4172402b8016182c062401f9172069a003c00b0032001c00d400d8042002e016802b001a002c0c78049003e00cc434808f0626015c89489630cea11ac6ed8de30eee23cc06b88bd117224f44ae855f0c9e3b14035869c806700b4015800d0016063c02484971aca3bf440a896303ee196432e84370066543c01782bb1d623a8c1ca818b01062bac04882f1019900ce005802b005a00cc6b291291b6a07dc006818f0092007c27f806d1d8a07ba019c00b003e2d72015c00b003e00cc89480390076011c05d881512c610dc1448777274a07bc342802b00ca345414c8d188057007c019802b0176205421b93a500160a240f791290d0a01b402d820e808f40f43c6802f06be0eea01dc033000a44a4015800d0016007c5be8c531dee0a2404a8c0a807300cc894802b001a00b402480270d0a314c77b860b041e302a019c02b008e00b40058039009205140198497003e03540028d71176a119407980f103de01b40458d7480730034031402b8016007c01c8ef7102a258c89480050eee024c052843705124e940f78685023a0272006c00b005a007c343800d005600ec43483132252258c05d8ddb1bc61ddc76a80d7116e0c6c947809b199500ee015800b0d0e00b400f8d65225220544b180bb1b621ddc06b807f076d00ae006800b003e0602006c6870016007c015800d225202ec77b82a7102a258c144843701da19d40f793a5009a01947ea8fdb0faa1f447e98855093e182401d869c809b02dc026405b8c22371a026c687041d0036002802d001a0514019802b0d0e11c4b2680d5041e22dc45e88b90c124a3c4528917008e12141a4928309422ed40b78136808f00b40058d64806700b4675400d805a00ac00f8295001a027c14080330c1635d2006c02d052a00ac03c800c8057002c00f80391dee0a9c8948b392bfa00140448093014a122414481ef0c16016a006c00b005a35845268cde801700ac023800b1ff6008a005c02b064200ac0378047009a2584015827f003e03b40068431005a1a5c005819b0c8616647ed404d808e00ac00f8ffb162d011e006802b12c6007c02380bb00f60b147d5804d102a10c41b480870c6621540a993ff08e6123c258833b00ba117c77e865d0cb2196c343809701ae131c995818d01e601a204bc0a71a29021e02e839512c63eac40a8431033620d43218153109901ee00f802b008e02ec016800b052a0c8477e866f0862066c30484ee808f00ac023801f01760b14037c04d0471011e00f802b001a02ec5b38687005a002c14a83210862066c1da860900de2cda015c02b00c600b423b8047009100ae00f803900560a0403d860b005a19d427795ab052901eea63802d1ae9011e1d18c8c805711dc01583a3005a3232015c039005a0a5454d88c5117200b4b268cea801b00ac0238005005a531c01c807b003200345d7805917620514305820f172901ee4b0804700c700b461140478056011a02dc6870d3a383c4ae819f07d5011e002802d176a0fdc01c802d08ee0b3c14a8a9b251e256ca638687003e19d40238ce319ca3e6c09d84ef06762914304860b18c216242748ce6808f0a9454d4039805a007c5a7403395364a3c4ad868707d100b6016803300b621a400f803909fe001c17f868505d6011c6da405b806600b400f803909fe001c17f868505d6016c023c60b0282))) (q (ReplayFast.packedGroup 6 0x1fe036808327261594336800300fe17b202bc051277d001e003805680e701cc04185bc812306140194035a0ba415c01a9054807f00fc001408f82ba15b497a93f4802f16cc00b406f80ea01ac037400b8d62002a00cc01900150236af1800a808f011c00540238046002a045d47b0015022665a800a810f587c0054085abca002a041c6a7001501fe31b800a80f718d400540798c56002a03ac68d001501ce33e800a80df1abc005406d8d52002a035c67f001501a6320800a80cf0f7425f40658c7e002a031c58d001501860e2800a80bf20ac99740578b36183c0f14043a8824f1a020cf5b10923d8a016d081006a41ea00dc0571ec1003e0e4801b001e01441f9401b946a3d8451a887b00be3d9426f870f0392006c01692fb0d52217a016c05f146a54e497d81c90036163c2c683f3005a01042b5856d00861ebc7b44041946a3d8c0208f5e80bf072400d800f0b1e0fca02ed0fb21f200d487f405b8fda213202cd115220e00d48924057a24a00148834045808a3d747b280351ebd013e887911d006a44ea024c40500910116022910b006e4462022c045000a4412024cb1f080500ee2b4803a800b145c00240458a220012020c50d000900de2858004806b1424002402f89d60012015c1e500ad009e2fc830e803f217400f40198c6a1aa43539524801f0234002400d80e60162003c4cf000b00146d3802b04c600ac003800f001a11dc33f94c7030a56ecad7805a801b003c0038bad000e003474394c7179500360068d6b001f2174015400dab7a363401588bb11f6001c00181a108c5001eae6802a800b0014015858f004d00160158019001a2d8c0038c47000a01140074027804e0032007c85d04c6046c0018103030a003c6af8da11b3e00d402486771e86035c45d8945006e34d402e826310ba357caf28023005e1fdc1c5804f294633646c68da3081206ec06340378052098c01a885d1abe3d0c45d8945117a229406b86771b4a053c7f78cf901e657943fb804f294636345358da2801f003c00cc0291b99003e42e811b000601246e3800d1b8a35ac5b1867701de0d3c0f880f314d6017a006c00f17a23724015867f10ba35ac237800d1b8e183c33c930b13d200dc45d88b90fee363445a8917196a57944318da71a16114c20881cf03b606346a18a7719610036006802a801f003c08d802a801f003c6d38019005619046238b630d6600ac003858d1b99003e6e4802b0082311cb1094c710ba003a020c1c30055001e0038dc4806b01245ab4033898a0c34020401b803600cc0b880348037059c00d4029a70a002a003c485093604a41a78061000611ac76a80ef095222dc45c80f301f203f407a928f122e001c33f8efd1582350c6b580291b1a32c4133813d07fe342c0f79373046a0a6c724406180560d3c24d81290cfe21746b584670822039cad781ee80bf12046c6405d81da3f1a027caff08c5004e02780131b1d016e0e08103184e412202cc139017900b60b38d7c803705a4016400b800e006c005401f8036007c00540058c6606acb2880050c5a1acc32d856d2ce90016a978004804f1a2c315802680af1724030403f979e00fa028d5c30035013e0098193189501362c7801a808b2174315867f0b3e0112024c01b0b1e011e34786b0808b076428c400d8c6a19f4ace86610019010e7b38fe1025640b2020c4c51e9e075c824403f9cb237dc0e58e728077159433640398e3e00e441286c90d7647f408c40398e3e2664487898312e61ae408c40038006010a01ac00317b500ce0018bb2805b000c6b9402b8006372a013c67f0d55008e33f80c2804301dc281401f8006092200dc003009d006600193e9009d003e6b58dc72a823632006c8132b1a2162005c00316d9001e0018236800b000c11b8b6c8007008c1118675000e015c01386850016000c0428023058a00146278b17187a0b4435040058cea001c02b80270016021401182c5001a00e40038057004e002c0018005073a04b44eb800f16cd0036069802c800f002c0108007298e0032003c007020e009c342800b0cea001cb228b4f1aca3b546b8400d800e041c33a80071aea002c00380270c1629b44ae88b90046006c5a78d711daa35941ad82231846535401d4007801a001c00f94c700320c7a00fc02b001b002c0108005006619d4005800d004e0a045e48b0707c600d2006c00d003d00d63998b9c803f1a1433a8023044600d2006c68500160844006801f003500ce0028033007e009c5f1965916f900fe01980230d0a00fc1118b7c807f19d40118e57006b002c58b86a1129a00fa019c00b04221a1c006801b004e007e01a812d006500360058bc9025a2c1a003c00d003e531c00f8007008a19d4005804700820f8c0248733173a0f5c67b40498cea002c58383d716a9011600580270d0a29b44ae896511722474a63800b006a0e5c6c98ed516a9001e0228005000d011e005828104de001a022c023003e002c00d84230046002c00d8675004e29b44ae88b905a6033c1c791c10d0a00d40228f431bb60d3c25383ad196e204c31e835923c50116013800b0036008c72b80328083002c5ae8d052c96008c111963e805711dc011848f0016006c1ad84b4803f19d40058005000e009c342801f0d3e259448e802b00a20e5c02080751b2901060058005000e009c00f86750d0a) (q (ReplayFast.packedGroup 5 0x19403c939f28c201a4001807b288200ca002c01f00d2000c0078065004e00140198e73003301b4041807900f6159401d801902b2582402d4027803e019403c806900f601dc0248027009a01b4a4a80bf07060164149801500fe55c401d402780ca007c03c807728a2101458f90972162429c84690ab215e0f7401c401f801601340348003001e019403d8027003e011402e81cd008600d200fc00d00f201340f780690006009c41e80010bc643ec0e6801f20ad009e0268027001e0034032806900f641ec83e9079210a00dc0168f4f107a02fc00082a1051e41dc83a8403093e019a013c01f007a01a4032800f000600a401380451086003403c804d03de025c0eb8f6b1ebe3d740178063107a00043f283ad1336265443f898f253201a400181d700ca173404c8f550bee3d5a01ec065001e00a401380450c1243e487d80370081009e026806500f201a4974801502725164100803d0ace01b4041807900f6009a01ec07900d2019402692e90272080400a94590062125405f806d010601ec147805f0ace00f2014c06900ca01e4014805125d2011c09c402980d2024c00fc06900f60242007c06500f201a403d9519001e00a40018a350065003e0078083003e0194025849504424ec42b380728097019403d887b00d20194007804d0106012ca8c807900aa2eac019800280ab019403c807b09ca4a740fa884c8097012c038400f80d2019403d808700aa003a043c06500f6138200fc01f00d22704032807b26da01e403fc2010382115c23083cb1ce6396474689ed1d29007e100806500f601e4034801f005304e4270401f88ae1174230840110720232006c0510052003403f8069000601ec00f8185194500a601480c080b302fc03b9461163e02e2014c06500d202fc00694a500520db41b08f1900ea021a006c07f00d201e4032807b012a003424880c10966014422980bf006228d450282a100b1003609c81c1001a0de4974409580d201fc03d8095030a024a04bd05520ae00dc79e407f88ee01fc03c8069096656ec24881c0812b01e40348ffb053e070203fc0c10052020c02680690006019403d94a500fe025405f8f1906da021e03280790112021c4088fab0f220084075409580f601a400180330123007c0c2407f818201342478361096602fc239809080572f3c03f401b80f6006c97d802b108e022a015c07b00d2006c015800e801701d4005400f800657ec00790588127000c047c08f1ec1009e33685cb004e213200dc0512682006a01cc7b5007100167a890a7000a4272047d05903ae43f2039c06d010619b40398f3f0da6137a03fc06d010201fc01d81c9011d) (ReplayFast.packedGroup 4 0x37800b0006211c042800500c600042b5856d00ca01e458f806d009a000c423822f0112114422a8ef4800b018c0008003108e019403c8005003a140c0428fab01150016032806d000201ec0348079000600140418007001200ecab88501004601ec03c8065010601b4000800700d2000c0028009007616a437086d300c6211c3c8808a80130814101803f28820092003c0630aca013400a80112ae2140c33686cf0db256140048790800b01b4026805700420e0c36d8015080e16a401d4001809a000c424806500020014a8c8044800b000c032806900f602fc21a80048003000c4208001009a211c424806500f201a403d8007001a02fc21d829703de28d402780350fca003c2f1802c801f433400b9104801b000c423884900ca01ec0068044800f013403d8065000621240038045108e003697d808a800f000c032807900d202fc2148030800b061c9e3400380d6006c002801f00d20034032807900f60184001800f0031000e001804d03de0654024856d28ba314c009800700f90066030801b000a007c03480030066006474a81d11bed006e0358065003e01d403d93930bda01a45e785770cda154c00d806500d201e4028945b25d1006e0328069003e00ac4d3801b00f2020458f80030556023c0ab805300490016002800f803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39650 : (runProg 6 (evenMask 217) (s39650,get4 s39650 0) p39650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h63 h80 h102 h103 h124 h126 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2970 u60 60),Z7002,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4218 u102 102),(R Z7704 u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1409,Z5212,Z1409,Z1409⟩,⟨Z2238,Z5994,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z129 65),Z3333,(R (R Z7301 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1018,(R (R Z4417 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u29 Z1554 29),(R Z5340 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6262 u40 40),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z317,Z3575,(R (R Z7442 u16 16) u80 80),Z317⟩,⟨Z1148,(R Z4742 u102 102),Z1148,Z1148⟩,⟨(R u103 Z1810 103),Z5459,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),(R Z6566 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3818,Z7574,(R Z506 u78 78)⟩,⟨Z1248,(R Z4938 u20 20),Z1248,Z1248⟩,⟨(R u103 Z2027 103),(R Z5654 u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2759 u62 62),Z6820,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z2991 126),(R (R Z7070 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),(R Z4272 u20 20),(R Z7741 u40 40),(R Z773 u80 80)⟩,⟨Z1444,Z5243,Z1444,Z1444⟩,⟨(R Z2267 u60 60),Z6055,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z175,Z3392,(R Z7361 u128 128),Z175⟩,⟨Z1034,Z4516,Z1034,Z1034⟩,⟨(R Z1627 u16 16),(R Z5367 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z6330 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z344 103),Z3632,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u103 Z344 103)⟩,⟨Z1182,(R (R Z4790 u20 20) u102 102),Z1182,Z1182⟩,⟨Z1848,(R (R Z5502 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u49 Z2587 49),(R Z6650 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,Z3857,Z7615,Z536⟩,⟨Z1310,Z4967,Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z5710,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2819 103),Z6845,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3088 124),Z7156,(R u1 Z44 1)⟩,⟨Z908,Z4314,(R Z7770 u40 40),Z908⟩,⟨Z1460,Z5271,Z1460,Z1460⟩,⟨(R u124 Z2287 124),Z6114,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z193,Z3458,(R Z7394 u128 128),Z193⟩,⟨(R u93 Z1082 93),(R (R Z4585 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5403 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z6390,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z389,Z3679,(R (R Z7481 u16 16) u80 80),Z389⟩,⟨Z1205,(R Z4817 u102 102),Z1205,Z1205⟩,⟨Z1864,Z5547,Z1864,Z1864⟩,⟨Z2628,Z6753,Z2628,Z2628⟩⟩,⟨⟨Z561,Z3992,Z7646,Z561⟩,⟨Z1347,(R Z5003 u102 102),Z1347,Z1347⟩,⟨Z2171,(R Z5754 u102 102),Z2171,Z2171⟩,⟨Z2858,(R Z6880 u128 128),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7200 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),(R (R Z4368 u63 63) u127 127),(R Z7804 u40 40),(R Z959 u20 20)⟩,⟨(R u93 Z1494 93),(R Z5314 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6186,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z270,Z3505,(R (R (R Z7415 u16 16) u40 40) u80 80),Z270⟩,⟨Z1121,(R (R Z4691 u63 63) u127 127),Z1121,Z1121⟩,⟨(R Z1760 u102 102),Z5433,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2515 113),Z6458,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z459,Z3762,Z7524,Z459⟩,⟨Z1232,Z4864,Z1232,Z1232⟩,⟨Z1949,(R Z5599 u102 102),Z1949,Z1949⟩,⟨(R u124 Z2672 124),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z593,Z4066,Z7669,Z593⟩,⟨Z1377,Z5043,Z1377,Z1377⟩,⟨Z2199,(R (R Z5846 u63 63) u127 127),Z2199,Z2199⟩,⟨(R Z2891 u128 128),(R (R Z6941 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z2975 124),(R Z7011 u40 40),(R u1 Z11 1)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4240,(R (R Z7711 u40 40) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1413,Z5218,Z1413,Z1413⟩,⟨Z2242,Z6018,Z2242,Z2242⟩⟩,⟨⟨Z146,Z3351,Z7315,Z146⟩,⟨Z1022,Z4424,Z1022,Z1022⟩,⟨(R u29 Z1565 29),(R Z5347 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6282,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z329,Z3589,(R (R Z7446 u16 16) u80 80),Z329⟩,⟨Z1155,(R Z4768 u20 20),Z1155,Z1155⟩,⟨Z1821,Z5469,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6586,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3829,(R Z7589 u40 40),(R Z510 u78 78)⟩,⟨Z1253,(R Z4942 u20 20),Z1253,Z1253⟩,⟨(R u103 Z2062 103),Z5666,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u126 Z2771 126),(R Z6828 u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3028 124),(R (R Z7075 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4278 u20 20) u102 102),(R Z7745 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1448 124),(R Z5249 u102 102),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2272,(R Z6070 u40 40),Z2272,Z2272⟩⟩,⟨⟨Z179,Z3412,(R Z7372 u40 40),Z179⟩,⟨Z1038,Z4528,Z1038,Z1038⟩,⟨(R Z1632 u16 16),(R Z5375 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2472,(R (R Z6343 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z353,Z3639,(R (R (R Z7464 u16 16) u40 40) u80 80),Z353⟩,⟨Z1191,Z4799,Z1191,Z1191⟩,⟨Z1852,Z5517,Z1852,Z1852⟩,⟨(R u49 Z2591 49),Z6666,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z544,Z3875,(R Z7626 u128 128),Z544⟩,⟨Z1321,(R (R Z4978 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2133,(R Z5718 u102 102),Z2133,Z2133⟩,⟨(R u103 Z2832 103),Z6853,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3098 124),(R (R Z7173 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z924,Z4326,Z7779,Z924⟩,⟨(R u29 Z1474 29),(R Z5278 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6130,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3464,(R (R Z7400 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1096,(R Z4608 u102 102),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2499 49),Z6402,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z398,Z3716,(R (R Z7486 u16 16) u80 80),Z398⟩,⟨Z1215,Z4828,Z1215,Z1215⟩,⟨Z1868,Z5566,Z1868,Z1868⟩,⟨(R (R Z2652 u20 20) u60 60),Z6758,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z565,Z4008,(R Z7651 u128 128),Z565⟩,⟨Z1353,(R (R Z5011 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2177,(R (R Z5778 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2870,(R Z6909 u40 40),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3284,(R Z7265 u40 40),(R u1 Z101 1)⟩,⟨Z968,Z4381,(R (R Z7811 u40 40) u128 128),Z968⟩,⟨(R u29 Z1502 29),(R Z5320 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R Z6202 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3528,(R (R (R Z7422 u16 16) u80 80) u128 128),(R (R Z295 u78 78) u102 102)⟩,⟨Z1132,(R (R Z4707 u63 63) u127 127),Z1132,Z1132⟩,⟨Z1765,Z5439,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6478,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3767,Z7532,(R u14 Z472 14)⟩,⟨Z1236,(R (R Z4888 u63 63) u127 127),Z1236,Z1236⟩,⟨(R u103 Z2008 103),Z5613,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2681,(R (R Z6789 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z600,Z4082,(R Z7686 u128 128),Z600⟩,⟨Z1383,(R Z5193 u20 20),Z1383,Z1383⟩,⟨Z2212,(R (R Z5865 u63 63) u127 127),Z2212,Z2212⟩,⟨Z2916,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u124 Z2983 124) 126),(R Z7021 u128 128),(R u65 Z19 65)⟩,⟨Z724,(R Z4254 u20 20),Z7723,Z724⟩,⟨Z1425,Z5230,Z1425,Z1425⟩,⟨Z2247,Z6034,Z2247,Z2247⟩⟩,⟨⟨Z163,Z3357,Z7338,Z163⟩,⟨Z1026,(R (R Z4465 u63 63) u127 127),Z1026,Z1026⟩,⟨(R u93 Z1582 93),(R Z5353 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6302 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3596,(R (R Z7451 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1166,Z4774,Z1166,Z1166⟩,⟨Z1828,(R Z5476 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R Z6602 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z515,Z3843,(R Z7596 u128 128),Z515⟩,⟨(R u93 Z1281 93),(R Z4948 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2066 103),(R Z5676 u102 102),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2783 u102 102),Z6832,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3035 124),(R (R Z7080 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4294 u20 20),Z7751,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1452 124),(R (R Z5257 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2277,Z6086,Z2277,Z2277⟩⟩,⟨⟨Z185,Z3424,(R (R Z7376 u40 40) u128 128),Z185⟩,⟨Z1042,Z4540,Z1042,Z1042⟩,⟨(R Z1654 u128 128),(R (R (R Z5381 u20 20) u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6354,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z365,Z3645,(R (R Z7468 u16 16) u80 80),Z365⟩,⟨Z1196,Z4803,Z1196,Z1196⟩,⟨Z1856,Z5528,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6706 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z548,Z3889,(R Z7635 u40 40),Z548⟩,⟨Z1328,Z4985,Z1328,Z1328⟩,⟨Z2152,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2152,Z2152⟩,⟨Z2842,(R Z6860 u40 40),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3102 124),(R (R Z7190 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z930,(R Z4336 u102 102),(R Z7793 u128 128),Z930⟩,⟨(R u93 Z1484 93),Z5294,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2304 45),Z6146,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3491,(R (R Z7404 u16 16) u80 80),(R u14 Z255 14)⟩,⟨Z1107,(R (R (R Z4620 u63 63) u102 102) u127 127),Z1107,Z1107⟩,⟨Z1730,Z5421,Z1730,Z1730⟩,⟨(R u113 Z2507 113),(R Z6418 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3729,Z7496,(R Z404 u80 80)⟩,⟨(R Z1222 u20 20),Z4838,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5577,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2660,(R Z6771 u40 40),Z2660,Z2660⟩⟩,⟨⟨Z573,Z4022,(R Z7659 u128 128),Z573⟩,⟨Z1357,(R (R Z5020 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2184,(R Z5797 u102 102),Z2184,Z2184⟩,⟨Z2878,(R (R Z6933 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R Z7291 u128 128),(R u65 Z115 65)⟩,⟨Z980,(R Z4385 u102 102),Z7823,Z980⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2330 45),(R Z6230 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3538,(R (R (R Z7426 u16 16) u40 40) u80 80),(R (R Z299 u78 78) u102 102)⟩,⟨Z1137,(R (R Z4720 u63 63) u127 127),Z1137,Z1137⟩,⟨(R Z1788 u39 39),Z5448,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6506,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3795,Z7547,(R u14 Z478 14)⟩,⟨Z1240,(R Z4921 u20 20),Z1240,Z1240⟩,⟨(R u103 Z2012 103),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2714 113),Z6796,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z607,(R (R Z4119 u63 63) u127 127),Z7691,Z607⟩,⟨Z1394,(R Z5198 u20 20),Z1394,Z1394⟩,⟨Z2223,Z5958,Z2223,Z2223⟩,⟨(R u113 Z2934 113),Z6972,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z2987 124),(R (R Z7053 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4262 u20 20),Z7734,(R (R Z748 u13 13) u16 16)⟩,⟨Z1440,Z5237,Z1440,Z1440⟩,⟨Z2255,(R (R Z6043 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨(R Z167 u20 20),Z3378,Z7348,(R Z167 u20 20)⟩,⟨Z1030,Z4469,Z1030,Z1030⟩,⟨(R Z1604 u127 127),(R Z5359 u20 20),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2441,(R (R Z6314 u16 16) u80 80),Z2441,Z2441⟩⟩,⟨⟨Z340,Z3617,(R (R Z7455 u16 16) u80 80),Z340⟩,⟨Z1177,(R Z4784 u20 20),Z1177,Z1177⟩,⟨Z1838,(R (R Z5493 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R Z6622 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z522,Z3853,(R Z7609 u40 40),Z522⟩,⟨(R u93 Z1293 93),Z4960,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2082 u102 102),(R (R Z5697 u63 63) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z2811 u39 39) u63 63),(R Z6838 u128 128),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3081 124),(R Z7117 u128 128),(R u1 Z40 1)⟩,⟨(R Z904 u20 20),(R (R (R Z4310 u20 20) u63 63) u127 127),Z7763,(R Z904 u20 20)⟩,⟨Z1456,Z5263,Z1456,Z1456⟩,⟨(R u124 Z2282 124),Z6102,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z189,Z3452,(R Z7382 u128 128),Z189⟩,⟨Z1065,(R Z4556 u102 102),Z1065,Z1065⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5397 u20 20),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2491 49),Z6374,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z380,Z3672,(R (R Z7475 u16 16) u80 80),Z380⟩,⟨Z1200,(R (R Z4812 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1860,Z5536,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z556,(R Z3986 u20 20),(R Z7642 u128 128),Z556⟩,⟨Z1336,Z4997,Z1336,Z1336⟩,⟨Z2159,(R (R Z5742 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2849,(R Z6868 u128 128),Z2849,Z2849⟩⟩⟩,⟨⟨⟨Z87,(R u45 (R u29 Z3125 29) 45),(R (R (R Z7194 u16 16) u40 40) u80 80),Z87⟩,⟨Z934,Z4354,(R Z7799 u40 40),Z934⟩,⟨(R u93 Z1489 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z263,Z3498,(R (R (R Z7410 u16 16) u80 80) u128 128),Z263⟩,⟨Z1116,(R (R Z4670 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1752,Z5426,Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7507,(R u65 Z441 65)⟩,⟨Z1228,(R Z4850 u102 102),Z1228,Z1228⟩,⟨(R Z1945 u40 40),Z5588,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2668 124),(R (R Z6781 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z580,(R (R Z4046 u63 63) u127 127),(R Z7663 u40 40),Z580⟩,⟨Z1363,Z5036,Z1363,Z1363⟩,⟨Z2188,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2188,Z2188⟩,⟨(R Z2887 u128 128),(R (R Z6937 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,(R (R Z7296 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z986,Z4402,Z7828,Z986⟩,⟨(R u93 Z1531 93),(R Z5333 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6242,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z305,Z3564,(R (R Z7434 u16 16) u80 80),Z305⟩,⟨Z1144,Z4737,Z1144,Z1144⟩,⟨(R u103 Z1798 103),Z5454,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z6542,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z495,Z3811,(R Z7560 u128 128),Z495⟩,⟨Z1244,Z4932,Z1244,Z1244⟩,⟨(R u103 Z2022 103),(R (R Z5642 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2744,Z6802,Z2744,Z2744⟩⟩,⟨⟨(R Z614 u80 80),Z4198,(R Z7697 u40 40),(R Z614 u80 80)⟩,⟨Z1403,Z5208,Z1403,Z1403⟩,⟨Z2231,Z5974,Z2231,Z2231⟩,⟨Z2956,Z6992,Z2956,Z2956⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2971 u62 62),(R Z7008 u128 128),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4226,(R Z7705 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1410,(R Z5213 u102 102),Z1410,Z1410⟩,⟨Z2239,(R Z5998 u40 40),Z2239,Z2239⟩⟩,⟨⟨(R u65 Z130 65),Z3335,(R (R Z7305 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1019,(R (R Z4418 u63 63) u127 127),Z1019,Z1019⟩,⟨(R u29 Z1555 29),(R Z5341 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6266,Z2382,Z2382⟩⟩,⟨⟨Z321,Z3581,(R (R (R Z7443 u16 16) u80 80) u128 128),Z321⟩,⟨Z1149,Z4744,Z1149,Z1149⟩,⟨Z1815,Z5460,Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R Z6570 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3821,(R Z7577 u128 128),(R Z507 u78 78)⟩,⟨Z1250,(R Z4939 u20 20),Z1250,Z1250⟩,⟨(R u103 Z2028 103),Z5656,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u126 Z2762 126),(R Z6821 u40 40),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2999,(R (R Z7072 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R Z4274 u20 20),(R Z7742 u40 40),(R Z774 u80 80)⟩,⟨Z1445,(R (R Z5246 u63 63) u127 127),Z1445,Z1445⟩,⟨Z2269,Z6058,Z2269,Z2269⟩⟩,⟨⟨Z176,Z3393,(R Z7369 u128 128),Z176⟩,⟨Z1035,(R Z4518 u102 102),Z1035,Z1035⟩,⟨(R Z1629 u16 16),(R Z5368 u20 20),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6334 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z345 103),Z3633,(R (R (R Z7461 u16 16) u40 40) u80 80),(R u103 Z345 103)⟩,⟨Z1183,(R Z4793 u20 20),Z1183,Z1183⟩,⟨Z1849,(R (R Z5505 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z6651 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z539,Z3861,(R Z7617 u128 128),Z539⟩,⟨Z1315,Z4969,Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z5711,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2820,(R Z6847 u128 128),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3092 124),(R Z7157 u128 128),(R u1 Z45 1)⟩,⟨Z920,Z4315,(R Z7771 u40 40),Z920⟩,⟨(R u29 Z1468 29),Z5272,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2288 124),Z6118,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z194,Z3460,(R Z7396 u128 128),Z194⟩,⟨(R u93 Z1083 93),(R (R Z4587 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5404 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6391,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z391,Z3708,(R (R (R Z7482 u16 16) u80 80) u128 128),Z391⟩,⟨Z1209,Z4820,Z1209,Z1209⟩,⟨Z1865,(R (R Z5550 u63 63) u127 127),Z1865,Z1865⟩,⟨(R Z2649 u60 60),Z6754,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z562,Z3994,Z7647,Z562⟩,⟨Z1348,Z5005,Z1348,Z1348⟩,⟨Z2173,(R Z5757 u102 102),Z2173,Z2173⟩,⟨(R Z2864 u40 40),(R Z6882 u128 128),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z92 1)⟩,⟨(R Z960 u20 20),Z4370,(R (R Z7807 u40 40) u128 128),(R Z960 u20 20)⟩,⟨(R u93 Z1496 93),(R Z5316 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6190,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z276,Z3506,(R (R Z7416 u16 16) u80 80),Z276⟩,⟨Z1122,(R (R Z4692 u63 63) u127 127),Z1122,Z1122⟩,⟨(R Z1761 u102 102),(R Z5434 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2516 113),(R Z6462 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3763,Z7526,(R u14 Z465 14)⟩,⟨Z1233,(R (R Z4867 u63 63) u127 127),Z1233,Z1233⟩,⟨(R Z1950 u40 40),Z5604,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2673,(R (R Z6786 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z594,Z4070,Z7670,Z594⟩,⟨Z1380,(R (R Z5046 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2209,(R (R Z5849 u63 63) u127 127),Z2209,Z2209⟩,⟨(R Z2892 u128 128),(R (R Z6942 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z2976 124),(R Z7012 u40 40),(R u1 Z15 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4250 u63 63) u127 127),Z7713,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1414,(R (R Z5221 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2243,Z6022,Z2243,Z2243⟩⟩,⟨⟨Z148,Z3352,(R Z7319 u128 128),Z148⟩,⟨Z1023,Z4426,Z1023,Z1023⟩,⟨(R u29 Z1567 29),(R Z5348 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6290 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3591,(R (R Z7447 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1158,Z4769,Z1158,Z1158⟩,⟨Z1822,(R (R Z5472 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6590,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3830,Z7590,(R Z511 u78 78)⟩,⟨Z1254,(R Z4945 u20 20),Z1254,Z1254⟩,⟨(R u103 Z2063 103),Z5668,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2773,Z6829,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3029 124),(R (R Z7076 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4280 u20 20) u102 102),(R (R Z7747 u40 40) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1449 124),Z5251,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2274 124),Z6074,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z182,Z3413,(R Z7373 u40 40),Z182⟩,⟨Z1039,Z4534,Z1039,Z1039⟩,⟨Z1637,(R Z5376 u20 20),Z1637,Z1637⟩,⟨(R Z2482 u128 128),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z354,Z3641,(R (R (R Z7465 u16 16) u40 40) u80 80),Z354⟩,⟨Z1193,Z4800,Z1193,Z1193⟩,⟨Z1853,(R (R Z5520 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6690,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z545,Z3881,(R Z7629 u128 128),Z545⟩,⟨Z1322,Z4979,Z1322,Z1322⟩,⟨Z2136,(R Z5719 u102 102),Z2136,Z2136⟩,⟨(R Z2835 u127 127),(R Z6855 u128 128),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u124 Z3099 124) u128 128),(R Z7180 u40 40),(R u65 Z65 65)⟩,⟨Z926,Z4328,(R Z7781 u128 128),Z926⟩,⟨(R u29 Z1476 29),(R Z5279 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2300 45),Z6134,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,(R (R Z7401 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1098,(R (R (R Z4617 u63 63) u102 102) u127 127),Z1098,Z1098⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5414 u20 20) u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),Z6406,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3718,(R (R (R Z7487 u16 16) u80 80) u128 128),(R Z400 u80 80)⟩,⟨Z1216,(R Z4829 u102 102),Z1216,Z1216⟩,⟨Z1869,(R (R Z5571 u63 63) u127 127),Z1869,Z1869⟩,⟨(R (R Z2653 u20 20) u60 60),Z6761,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z567,Z4010,Z7653,Z567⟩,⟨Z1354,Z5014,Z1354,Z1354⟩,⟨Z2180,(R (R Z5782 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2872,Z6910,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3285 u60 60) u62 62) u63 63),(R (R Z7271 u40 40) u128 128),(R u1 Z102 1)⟩,⟨Z969,Z4382,(R (R Z7816 u40 40) u128 128),Z969⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5321 u20 20),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2326 109),Z6206,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z296 u102 102),Z3531,(R (R Z7423 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1133,(R (R Z4708 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1774,(R (R Z5442 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6494,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z475,Z3773,Z7534,Z475⟩,⟨Z1237,(R (R Z4893 u63 63) u127 127),Z1237,Z1237⟩,⟨(R u103 Z2009 103),(R (R Z5616 u63 63) u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2682 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z601,Z4094,Z7688,Z601⟩,⟨Z1388,(R Z5194 u20 20),Z1388,Z1388⟩,⟨Z2217,Z5875,Z2217,Z2217⟩,⟨(R u113 Z2921 113),(R Z6951 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R u124 Z2984 124) 126),Z7027,(R u65 Z20 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4256 u20 20),(R Z7726 u128 128),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5231,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2249,Z6035,Z2249,Z2249⟩⟩,⟨⟨(R Z164 u20 20),Z3359,Z7340,(R Z164 u20 20)⟩,⟨Z1027,(R (R Z4466 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u93 Z1590 93),(R (R Z5354 u20 20) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z334,Z3613,(R (R (R Z7452 u16 16) u80 80) u128 128),Z334⟩,⟨Z1167,(R Z4775 u102 102),Z1167,Z1167⟩,⟨Z1832,(R Z5477 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2558 113),(R Z6606 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z3847,(R Z7604 u128 128),Z518⟩,⟨(R u93 Z1286 93),(R (R (R Z4951 u20 20) u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2073,(R (R (R Z5679 u63 63) u102 102) u127 127),Z2073,Z2073⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3045,(R (R (R Z7081 u16 16) u80 80) u128 128),(R u1 Z37 1)⟩,⟨Z883,(R Z4298 u20 20),(R Z7753 u128 128),Z883⟩,⟨Z1453,(R Z5259 u102 102),Z1453,Z1453⟩,⟨(R u124 Z2278 124),Z6090,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z186,Z3430,Z7378,Z186⟩,⟨(R u29 Z1044 29),(R (R Z4550 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5383 u20 20) u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6358,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3647,(R (R Z7470 u16 16) u80 80),(R (R Z375 u16 16) u40 40)⟩,⟨Z1197,(R Z4804 u102 102),Z1197,Z1197⟩,⟨Z1857,(R (R Z5531 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R Z6710 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z550,Z3892,Z7636,Z550⟩,⟨Z1329,Z4986,Z1329,Z1329⟩,⟨Z2156,Z5732,Z2156,Z2156⟩,⟨Z2844,(R (R Z6862 u40 40) u128 128),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u124 Z3103 124) u128 128),(R (R Z7191 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z931,Z4341,(R Z7795 u128 128),Z931⟩,⟨(R u93 Z1485 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6154,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3493,(R (R Z7405 u16 16) u80 80),(R u14 Z256 14)⟩,⟨Z1108,Z4650,Z1108,Z1108⟩,⟨Z1735,(R Z5422 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3730,Z7502,(R Z405 u80 80)⟩,⟨(R Z1224 u20 20),(R Z4840 u102 102),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5580 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2662 124),(R Z6778 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z574,Z4034,(R Z7660 u40 40),Z574⟩,⟨Z1358,(R Z5022 u102 102),Z1358,Z1358⟩,⟨Z2185,(R (R (R Z5801 u63 63) u102 102) u127 127),Z2185,Z2185⟩,⟨Z2879,(R (R Z6934 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R (R Z7293 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z983,(R Z4386 u102 102),Z7824,Z983⟩,⟨(R u93 Z1527 93),(R Z5328 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3545,(R (R Z7427 u16 16) u80 80),Z300⟩,⟨Z1140,Z4734,Z1140,Z1140⟩,⟨Z1789,Z5449,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6518,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z483,Z3797,Z7548,Z483⟩,⟨Z1241,Z4924,Z1241,Z1241⟩,⟨(R u103 Z2013 103),Z5633,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2719 113),Z6797,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z611,(R (R Z4120 u63 63) u127 127),Z7692,Z611⟩,⟨Z1395,(R Z5203 u20 20),Z1395,Z1395⟩,⟨Z2224,Z5962,Z2224,Z2224⟩,⟨(R u113 Z2939 113),(R Z6974 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z2988 124),(R Z7067 u128 128),(R u65 Z24 65)⟩,⟨Z767,(R Z4265 u20 20),Z7736,Z767⟩,⟨Z1441,(R Z5238 u102 102),Z1441,Z1441⟩,⟨Z2257,Z6046,Z2257,Z2257⟩⟩,⟨⟨Z172,Z3382,(R Z7352 u128 128),Z172⟩,⟨Z1031,(R (R Z4510 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1606,(R (R (R Z5362 u20 20) u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2456 u40 40),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u103 Z341 103),Z3618,(R (R Z7456 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1179,(R Z4785 u20 20),Z1179,Z1179⟩,⟨Z1845,Z5495,Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R (R Z6626 u40 40) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z524,Z3854,(R (R Z7611 u40 40) u128 128),Z524⟩,⟨Z1304,Z4961,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2812 u39 39) u63 63),(R Z6840 u40 40),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3082 124),Z7121,(R u1 Z41 1)⟩,⟨(R Z905 u20 20),(R (R (R Z4311 u20 20) u63 63) u127 127),(R Z7765 u128 128),(R Z905 u20 20)⟩,⟨(R u124 Z1457 124),Z5264,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2283,Z6106,Z2283,Z2283⟩⟩,⟨⟨Z190,Z3454,Z7388,Z190⟩,⟨(R u93 Z1070 93),Z4562,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1659,(R Z5398 u20 20),Z1659,Z1659⟩,⟨(R u49 Z2492 49),Z6375,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z383,Z3674,(R (R Z7476 u16 16) u80 80),Z383⟩,⟨Z1201,Z4814,Z1201,Z1201⟩,⟨Z1861,Z5537,Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R Z6747 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,(R Z3988 u20 20),Z7643,Z557⟩,⟨Z1342,Z4998,Z1342,Z1342⟩,⟨Z2161,Z5743,Z2161,Z2161⟩,⟨Z2851,Z6875,Z2851,Z2851⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3202 126),(R (R Z7195 u16 16) u80 80),Z88⟩,⟨Z936,Z4356,(R Z7800 u40 40),Z936⟩,⟨(R u93 Z1490 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R (R Z6175 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u14 Z264 14),Z3500,(R (R Z7412 u16 16) u80 80),(R u14 Z264 14)⟩,⟨Z1117,(R (R Z4671 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1753,Z5427,Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R Z7511 u128 128),(R u65 Z446 65)⟩,⟨Z1229,Z4855,Z1229,Z1229⟩,⟨(R Z1946 u40 40),Z5594,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u124 Z2669 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z581,(R (R Z4047 u63 63) u127 127),(R (R Z7666 u40 40) u128 128),Z581⟩,⟨Z1368,Z5037,Z1368,Z1368⟩,⟨Z2189,(R (R (R Z5813 u63 63) u102 102) u127 127),Z2189,Z2189⟩,⟨(R Z2888 u128 128),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R (R Z7297 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z988,Z4405,(R Z7829 u128 128),Z988⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5334 u20 20),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6246,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z306,Z3566,(R (R Z7435 u16 16) u80 80),Z306⟩,⟨Z1145,Z4738,Z1145,Z1145⟩,⟨Z1799,(R Z5455 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6546,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,Z3813,(R Z7563 u128 128),Z499⟩,⟨Z1245,Z4933,Z1245,Z1245⟩,⟨(R u103 Z2024 103),(R (R Z5646 u63 63) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2750,(R Z6805 u128 128),Z2750,Z2750⟩⟩,⟨⟨Z615,Z4202,Z7698,Z615⟩,⟨Z1406,Z5209,Z1406,Z1406⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨(R (R Z2967 u60 60) u62 62),Z6994,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2972 u60 60) u62 62),(R Z7009 u40 40),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4230,(R Z7707 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1411,Z5215,Z1411,Z1411⟩,⟨Z2240,Z6002,Z2240,Z2240⟩⟩,⟨⟨Z139,Z3337,(R (R (R Z7306 u16 16) u80 80) u128 128),Z139⟩,⟨Z1020,(R (R Z4419 u63 63) u127 127),Z1020,Z1020⟩,⟨(R u29 Z1556 29),(R Z5342 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6270,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3582,(R (R Z7444 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1151,Z4745,Z1151,Z1151⟩,⟨Z1818,(R (R Z5463 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6574,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3823,(R Z7580 u40 40),(R Z508 u78 78)⟩,⟨Z1251,(R Z4940 u20 20),Z1251,Z1251⟩,⟨(R u103 Z2029 103),Z5658,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2764,Z6822,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3021 u60 60) u63 63),(R (R Z7073 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z776,(R Z4275 u20 20),(R Z7743 u40 40),Z776⟩,⟨(R u124 Z1446 124),Z5247,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2270,Z6062,Z2270,Z2270⟩⟩,⟨⟨Z177,Z3395,(R Z7370 u40 40),Z177⟩,⟨Z1036,(R Z4520 u102 102),Z1036,Z1036⟩,⟨(R Z1630 u16 16),(R (R (R Z5372 u20 20) u63 63) u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z6339 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z346 103),Z3635,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u103 Z346 103)⟩,⟨Z1184,(R Z4795 u20 20),Z1184,Z1184⟩,⟨Z1850,Z5511,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6658,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z542,Z3866,Z7623,Z542⟩,⟨Z1316,Z4972,Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z5713,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),(R Z6848 u40 40),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3093 124),Z7163,(R u65 Z62 65)⟩,⟨Z921,Z4316,(R (R Z7775 u40 40) u128 128),Z921⟩,⟨(R u29 Z1470 29),Z5273,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2290,Z6122,Z2290,Z2290⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R (R Z7398 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1091,(R (R Z4588 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6394,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z392,Z3710,(R (R Z7484 u16 16) u80 80),Z392⟩,⟨Z1210,Z4822,Z1210,Z1210⟩,⟨Z1866,(R Z5555 u102 102),Z1866,Z1866⟩,⟨(R (R Z2650 u20 20) u60 60),Z6755,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z563,Z3998,Z7648,Z563⟩,⟨Z1349,Z5006,Z1349,Z1349⟩,⟨Z2175,(R (R (R Z5760 u63 63) u102 102) u127 127),Z2175,Z2175⟩,⟨Z2867,(R (R Z6886 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7240 u40 40),(R u1 Z99 1)⟩,⟨Z962,Z4374,(R Z7808 u40 40),Z962⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5317 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2321 109),Z6194,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z285,Z3517,(R (R Z7417 u16 16) u80 80),Z285⟩,⟨Z1125,(R (R Z4705 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1762,Z5436,Z1762,Z1762⟩,⟨(R u113 Z2517 113),Z6466,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3764,Z7527,(R u14 Z466 14)⟩,⟨Z1234,(R Z4869 u102 102),Z1234,Z1234⟩,⟨(R u103 Z2004 103),(R (R Z5607 u63 63) u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2674 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z595,Z4072,(R Z7672 u128 128),Z595⟩,⟨Z1381,(R (R Z5050 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2210,(R (R Z5856 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z2978 126),(R (R Z7015 u40 40) u128 128),(R u1 Z16 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4251 u63 63) u127 127),Z7714,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1416,Z5223,Z1416,Z1416⟩,⟨Z2244,(R Z6026 u128 128),Z2244,Z2244⟩⟩,⟨⟨Z159,Z3353,(R Z7324 u40 40),Z159⟩,⟨Z1024,Z4430,Z1024,Z1024⟩,⟨(R u93 Z1580 93),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z331,Z3594,(R (R Z7448 u16 16) u80 80),Z331⟩,⟨Z1160,Z4770,Z1160,Z1160⟩,⟨Z1826,(R Z5474 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z6594,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z3841,Z7592,Z512⟩,⟨(R u29 Z1255 29),(R Z4946 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2064 103),(R (R Z5671 u63 63) u127 127),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u126 Z2775 126),Z6830,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3033 124),(R (R Z7077 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4286 u20 20),Z7749,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1450,Z5253,Z1450,Z1450⟩,⟨Z2275,Z6078,Z2275,Z2275⟩⟩,⟨⟨Z183,Z3417,(R Z7374 u40 40),Z183⟩,⟨Z1040,Z4536,Z1040,Z1040⟩,⟨Z1643,(R Z5377 u20 20),Z1643,Z1643⟩,⟨(R Z2483 u80 80),(R (R (R Z6347 u16 16) u80 80) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z356,Z3642,(R (R (R Z7466 u16 16) u40 40) u80 80),Z356⟩,⟨Z1194,Z4801,Z1194,Z1194⟩,⟨Z1854,Z5525,Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6694,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z546,Z3887,Z7633,Z546⟩,⟨Z1323,Z4981,Z1323,Z1323⟩,⟨Z2150,(R Z5720 u102 102),Z2150,Z2150⟩,⟨Z2840,(R Z6856 u40 40),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u124 Z3100 124) u128 128),(R (R Z7188 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z927,Z4332,Z7788,Z927⟩,⟨(R u29 Z1477 29),(R Z5281 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z6138 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z244,Z3488,(R (R Z7402 u16 16) u80 80),Z244⟩,⟨Z1101,(R (R (R Z4618 u63 63) u102 102) u127 127),Z1101,Z1101⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z402,Z3719,(R (R (R Z7488 u16 16) u80 80) u128 128),Z402⟩,⟨Z1217,Z4831,Z1217,Z1217⟩,⟨Z1870,Z5573,Z1870,Z1870⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6763 u128 128),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z568,Z4012,Z7654,Z568⟩,⟨Z1355,Z5015,Z1355,Z1355⟩,⟨Z2182,(R (R Z5785 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2873,(R (R Z6917 u16 16) u80 80),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z3286 u60 60) u62 62) u63 63),Z7275,(R u1 Z103 1)⟩,⟨Z972,Z4383,(R (R Z7817 u40 40) u128 128),Z972⟩,⟨(R u29 Z1505 29),(R Z5322 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6210,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3533,(R (R Z7424 u16 16) u80 80),(R (R Z297 u78 78) u102 102)⟩,⟨Z1134,(R (R Z4718 u63 63) u127 127),Z1134,Z1134⟩,⟨(R Z1786 u39 39),Z5443,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z6498,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z476 14),Z3793,(R Z7538 u128 128),(R u14 Z476 14)⟩,⟨Z1238,(R (R Z4897 u63 63) u127 127),Z1238,Z1238⟩,⟨(R u103 Z2010 103),(R Z5619 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2708 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z605,Z4096,(R Z7689 u40 40),Z605⟩,⟨Z1389,(R Z5196 u20 20),Z1389,Z1389⟩,⟨Z2219,Z5915,Z2219,Z2219⟩,⟨(R u113 Z2927 113),(R Z6963 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u124 Z2985 124) 126),(R (R Z7038 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4258 u20 20),(R Z7729 u128 128),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5234 u63 63) u127 127),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2251,Z6038,Z2251,Z2251⟩⟩,⟨⟨(R Z165 u20 20),Z3372,(R Z7342 u128 128),(R Z165 u20 20)⟩,⟨Z1028,(R (R Z4467 u63 63) u127 127),Z1028,Z1028⟩,⟨(R u93 Z1591 93),(R Z5356 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3614,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u103 Z335 103)⟩,⟨Z1170,Z4777,Z1170,Z1170⟩,⟨Z1833,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1833,Z1833⟩,⟨Z2575,(R Z6614 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z519,Z3849,(R Z7605 u40 40),Z519⟩,⟨(R u93 Z1287 93),Z4953,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2075,(R (R Z5692 u63 63) u127 127),Z2075,Z2075⟩,⟨(R (R Z2808 u39 39) u63 63),Z6834,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3051 u127 127),Z7088,(R u1 Z38 1)⟩,⟨Z900,(R Z4300 u20 20),Z7760,Z900⟩,⟨(R u124 Z1454 124),Z5261,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2280 124),Z6094,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z187,Z3434,Z7379,Z187⟩,⟨(R u29 Z1056 29),(R (R Z4551 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5386 u20 20) u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6362,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3649,(R (R Z7472 u16 16) u80 80),(R (R Z377 u16 16) u40 40)⟩,⟨Z1198,Z4806,Z1198,Z1198⟩,⟨Z1858,Z5532,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z551,Z3922,Z7638,Z551⟩,⟨Z1330,(R (R Z4990 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2157,(R (R Z5737 u63 63) u127 127),Z2157,Z2157⟩,⟨Z2845,Z6864,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u124 Z3104 124) u128 128),(R (R Z7192 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z932,Z4350,(R Z7797 u40 40),Z932⟩,⟨(R u93 Z1486 93),Z5298,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2309 45),(R Z6166 u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3495,(R (R Z7406 u16 16) u80 80),(R u14 Z261 14)⟩,⟨Z1111,Z4652,Z1111,Z1111⟩,⟨Z1736,Z5424,Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7503,(R u1 Z408 1)⟩,⟨(R Z1226 u20 20),(R (R Z4848 u63 63) u127 127),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1931,(R (R Z5583 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u124 Z2663 124),(R (R Z6779 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z575,Z4036,(R Z7661 u40 40),Z575⟩,⟨Z1359,(R Z5023 u102 102),Z1359,Z1359⟩,⟨Z2186,(R Z5803 u102 102),Z2186,Z2186⟩,⟨Z2882,(R (R Z6935 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R (R Z7294 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z984,(R Z4387 u102 102),(R Z7826 u128 128),Z984⟩,⟨(R u93 Z1528 93),(R Z5329 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6235 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z302,Z3546,(R (R Z7432 u16 16) u80 80),Z302⟩,⟨Z1142,(R Z4735 u20 20),Z1142,Z1142⟩,⟨(R u103 Z1796 103),Z5450,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),Z6534,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z488,Z3799,(R Z7551 u128 128),Z488⟩,⟨Z1242,Z4925,Z1242,Z1242⟩,⟨(R u103 Z2016 103),(R (R Z5637 u63 63) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2731 u125 125),Z6799,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4190 u20 20),Z7693,(R Z612 u80 80)⟩,⟨Z1400,(R Z5204 u20 20),Z1400,Z1400⟩,⟨Z2229,Z5966,Z2229,Z2229⟩,⟨(R Z2942 u125 125),Z6975,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z2989 126),(R (R Z7068 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R Z4266 u20 20),Z7738,(R Z771 u80 80)⟩,⟨Z1442,Z5240,Z1442,Z1442⟩,⟨Z2260,Z6050,Z2260,Z2260⟩⟩,⟨⟨Z173,Z3384,(R Z7354 u40 40),Z173⟩,⟨Z1032,(R (R Z4511 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1621,(R Z5363 u20 20),Z1621,Z1621⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6322 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z342 103),Z3619,(R (R Z7458 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1180,(R Z4788 u20 20),Z1180,Z1180⟩,⟨Z1846,(R (R Z5498 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z6630,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z525,Z3855,Z7613,Z525⟩,⟨Z1307,(R (R Z4965 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R (R Z5704 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2816 103),Z6841,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3086 124),(R Z7136 u128 128),(R u1 Z42 1)⟩,⟨(R Z906 u20 20),(R (R (R Z4312 u20 20) u63 63) u127 127),(R Z7767 u128 128),(R Z906 u20 20)⟩,⟨(R u124 Z1458 124),(R (R Z5267 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2284 124),(R (R Z6110 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z191,Z3455,Z7389,Z191⟩,⟨(R u93 Z1076 93),Z4570,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5399 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),Z6378,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z385,Z3675,(R (R Z7477 u16 16) u80 80),Z385⟩,⟨Z1203,Z4815,Z1203,Z1203⟩,⟨Z1862,Z5538,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z3990,(R Z7644 u40 40),Z559⟩,⟨Z1344,(R (R Z5001 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2164,(R (R Z5746 u63 63) u127 127),Z2164,Z2164⟩,⟨Z2853,(R Z6877 u128 128),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3204 126),(R (R Z7196 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z957 u20 20),(R (R Z4366 u63 63) u127 127),(R (R Z7802 u40 40) u128 128),(R Z957 u20 20)⟩,⟨(R u93 Z1491 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6178,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u14 Z265 14),Z3501,(R (R Z7413 u16 16) u80 80),(R u14 Z265 14)⟩,⟨Z1118,(R (R Z4672 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1758,(R (R Z5430 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u113 Z2513 113),(R Z6446 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7515,(R u65 Z447 65)⟩,⟨Z1230,(R (R Z4858 u63 63) u127 127),Z1230,Z1230⟩,⟨(R Z1947 u40 40),(R (R Z5597 u63 63) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2670,(R (R Z6783 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z585,(R (R Z4048 u63 63) u127 127),Z7667,Z585⟩,⟨Z1369,(R (R Z5041 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2197,Z5839,Z2197,Z2197⟩,⟨Z2889,(R (R Z6939 u16 16) u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R (R Z7298 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1016,Z4407,(R Z7831 u128 128),Z1016⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5336 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2356 109),Z6254,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z308,Z3572,(R (R (R Z7436 u16 16) u40 40) u80 80),Z308⟩,⟨Z1146,Z4739,Z1146,Z1146⟩,⟨(R u103 Z1808 103),Z5457,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z6554,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,Z3816,(R Z7570 u40 40),Z500⟩,⟨Z1246,(R (R Z4936 u63 63) u127 127),Z1246,Z1246⟩,⟨(R u103 Z2025 103),(R (R Z5649 u63 63) u127 127),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2756 u62 62),(R Z6817 u128 128),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z616 u80 80),Z4204,Z7699,(R Z616 u80 80)⟩,⟨Z1407,Z5210,Z1407,Z1407⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨(R (R Z2968 u60 60) u62 62),Z6996,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R u124 Z2973 124) 126),(R Z7010 u40 40),(R u1 Z10 1)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4234,(R Z7709 u40 40),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨Z2241,Z6014,Z2241,Z2241⟩⟩,⟨⟨Z141,Z3339,Z7308,Z141⟩,⟨Z1021,(R (R Z4420 u63 63) u127 127),Z1021,Z1021⟩,⟨(R u29 Z1564 29),(R Z5345 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6278,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z328,Z3585,(R (R (R Z7445 u16 16) u40 40) u80 80),Z328⟩,⟨Z1154,(R (R Z4750 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1820,(R Z5464 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z3825,Z7581,Z509⟩,⟨Z1252,(R Z4941 u20 20),Z1252,Z1252⟩,⟨(R u103 Z2061 103),(R (R Z5662 u63 63) u127 127),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 Z2769 126),Z6823,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3023 u60 60),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4276 u20 20),(R Z7744 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1447,Z5248,Z1447,Z1447⟩,⟨(R u124 Z2271 124),Z6066,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z178,Z3399,(R Z7371 u40 40),Z178⟩,⟨Z1037,Z4526,Z1037,Z1037⟩,⟨(R Z1631 u16 16),(R (R Z5373 u20 20) u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2466,(R (R Z6342 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z347,Z3637,(R (R (R Z7463 u16 16) u40 40) u80 80),Z347⟩,⟨Z1186,(R (R (R Z4798 u20 20) u63 63) u127 127),Z1186,Z1186⟩,⟨Z1851,(R Z5512 u102 102),Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6662,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z543,Z3868,Z7624,Z543⟩,⟨Z1318,Z4973,Z1318,Z1318⟩,⟨(R u109 Z2122 109),(R (R Z5716 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2829 103),Z6850,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3094 124),(R Z7171 u128 128),(R u65 Z63 65)⟩,⟨Z923,Z4317,Z7777,Z923⟩,⟨(R u29 Z1472 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),Z6126,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3463,(R (R Z7399 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1095,(R Z4602 u102 102),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5408 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),(R Z6398 u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z395,Z3715,(R (R (R Z7485 u16 16) u80 80) u128 128),Z395⟩,⟨Z1211,(R (R Z4825 u63 63) u127 127),Z1211,Z1211⟩,⟨Z1867,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1867,Z1867⟩,⟨(R Z2651 u20 20),(R Z6756 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z564,Z4006,Z7649,Z564⟩,⟨Z1352,Z5007,Z1352,Z1352⟩,⟨Z2176,(R (R Z5773 u63 63) u127 127),Z2176,Z2176⟩,⟨Z2869,(R (R Z6902 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 (R Z3209 u125 125) 126),Z7250,(R u1 Z100 1)⟩,⟨Z967,Z4378,(R Z7809 u40 40),Z967⟩,⟨(R u29 Z1501 29),(R (R Z5318 u20 20) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6198,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3527,(R (R Z7421 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1128,(R (R Z4706 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z1763 u102 102),Z5437,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3765,(R Z7530 u128 128),(R u14 Z471 14)⟩,⟨Z1235,(R (R (R Z4875 u63 63) u102 102) u127 127),Z1235,Z1235⟩,⟨(R u103 Z2007 103),Z5610,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2677,(R (R Z6788 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z599,Z4073,Z7679,Z599⟩,⟨Z1382,(R (R Z5053 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2211,(R (R Z5859 u63 63) u127 127),Z2211,Z2211⟩,⟨(R u49 Z2902 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z2979 126),Z7017,(R u1 Z18 1)⟩,⟨(R u14 (R Z696 u13 13) 14),(R (R Z4252 u63 63) u127 127),(R Z7717 u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1419,(R Z5226 u102 102),Z1419,Z1419⟩,⟨Z2246,Z6030,Z2246,Z2246⟩⟩,⟨⟨(R Z162 u20 20),Z3355,Z7333,(R Z162 u20 20)⟩,⟨Z1025,Z4442,Z1025,Z1025⟩,⟨(R u93 Z1581 93),(R Z5352 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z332,Z3595,(R (R Z7450 u16 16) u80 80),Z332⟩,⟨Z1165,Z4771,Z1165,Z1165⟩,⟨Z1827,(R Z5475 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R Z6598 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z513,Z3842,Z7593,Z513⟩,⟨(R u29 Z1267 29),(R Z4947 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2065 103),(R Z5674 u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u126 Z2778 126),(R Z6831 u40 40),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3034 124),(R (R Z7078 u16 16) u80 80),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4292 u20 20),Z7750,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1451,Z5254,Z1451,Z1451⟩,⟨(R u124 Z2276 124),Z6079,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z184,Z3422,(R Z7375 u40 40),Z184⟩,⟨Z1041,Z4538,Z1041,Z1041⟩,⟨(R Z1653 u80 80),(R Z5378 u20 20),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6350,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z359,Z3644,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u128 128),Z359⟩,⟨Z1195,Z4802,Z1195,Z1195⟩,⟨Z1855,Z5526,Z1855,Z1855⟩,⟨(R u113 Z2604 113),(R Z6698 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z547,Z3888,Z7634,Z547⟩,⟨Z1327,Z4984,Z1327,Z1327⟩,⟨Z2151,(R Z5721 u102 102),Z2151,Z2151⟩,⟨Z2841,(R Z6857 u40 40),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u124 Z3101 124) u128 128),(R (R Z7189 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z928,(R Z4334 u102 102),(R Z7790 u128 128),Z928⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2303 45),Z6142,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z247,Z3489,(R (R (R Z7403 u16 16) u40 40) u80 80),Z247⟩,⟨Z1102,(R (R (R Z4619 u63 63) u102 102) u127 127),Z1102,Z1102⟩,⟨Z1723,Z5420,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3726,Z7494,(R Z403 u80 80)⟩,⟨Z1221,(R (R Z4837 u63 63) u127 127),Z1221,Z1221⟩,⟨Z1871,(R (R Z5576 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u124 Z2659 124),(R (R Z6764 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z569,(R Z4014 u102 102),Z7657,Z569⟩,⟨Z1356,Z5017,Z1356,Z1356⟩,⟨Z2183,(R Z5796 u102 102),Z2183,Z2183⟩,⟨Z2876,(R (R Z6932 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3317,(R Z7277 u128 128),(R u1 Z104 1)⟩,⟨Z979,Z4384,Z7818,Z979⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5323 u20 20),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2329,Z6218,Z2329,Z2329⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3534,(R (R Z7425 u16 16) u80 80),(R (R Z298 u78 78) u102 102)⟩,⟨Z1135,(R (R Z4719 u63 63) u127 127),Z1135,Z1135⟩,⟨(R Z1787 u39 39),(R Z5445 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),(R Z6502 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3794,Z7546,(R u14 Z477 14)⟩,⟨Z1239,(R (R Z4900 u63 63) u127 127),Z1239,Z1239⟩,⟨(R u103 Z2011 103),(R Z5621 u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2713 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z606,(R (R Z4118 u63 63) u127 127),Z7690,Z606⟩,⟨Z1391,(R Z5197 u20 20),Z1391,Z1391⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z6971,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2986 124),(R Z7045 u40 40),(R u65 Z22 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4260 u20 20),(R Z7733 u40 40),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5236,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2253,(R (R Z6042 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨(R Z166 u20 20),Z3375,(R Z7345 u40 40),(R Z166 u20 20)⟩,⟨Z1029,(R (R Z4468 u63 63) u127 127),Z1029,Z1029⟩,⟨(R u93 Z1593 93),(R Z5358 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R (R Z6310 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u103 Z336 103),Z3615,(R (R Z7454 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1175,(R (R Z4783 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1834,Z5490,Z1834,Z1834⟩,⟨(R u49 Z2576 49),(R Z6618 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z520,Z3852,(R Z7607 u40 40),Z520⟩,⟨(R u93 Z1292 93),Z4954,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2076,Z5693,Z2076,Z2076⟩,⟨(R Z2810 u39 39),Z6835,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3080 124),(R Z7094 u128 128),(R u1 Z39 1)⟩,⟨Z901,(R (R (R Z4309 u20 20) u63 63) u127 127),(R Z7762 u128 128),Z901⟩,⟨(R u124 Z1455 124),Z5262,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2281,(R Z6098 u128 128),Z2281,Z2281⟩⟩,⟨⟨Z188,Z3451,Z7380,Z188⟩,⟨(R u29 Z1057 29),(R (R Z4552 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3651,(R (R (R Z7473 u16 16) u80 80) u128 128),(R (R Z379 u16 16) u40 40)⟩,⟨Z1199,Z4809,Z1199,Z1199⟩,⟨Z1859,Z5535,Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6724,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z555,Z3976,Z7639,Z555⟩,⟨Z1335,(R Z4993 u102 102),Z1335,Z1335⟩,⟨Z2158,Z5739,Z2158,Z2158⟩,⟨Z2847,Z6866,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7193 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z933,Z4352,(R Z7798 u40 40),Z933⟩,⟨(R u93 Z1487 93),Z5299,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6170,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3496,(R (R Z7409 u16 16) u80 80),(R u14 Z262 14)⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨Z1737,Z5425,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,Z7505,(R u65 Z434 65)⟩,⟨(R Z1227 u20 20),Z4849,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1943,Z5587,Z1943,Z1943⟩,⟨(R u124 Z2665 124),(R (R Z6780 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z579,(R (R Z4045 u63 63) u127 127),(R Z7662 u40 40),Z579⟩,⟨Z1360,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1360,Z1360⟩,⟨Z2187,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2187,Z2187⟩,⟨Z2885,(R (R Z6936 u16 16) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R (R Z7295 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z985,(R Z4388 u102 102),Z7827,Z985⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5330 u20 20),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2334 45),Z6238,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z303,Z3547,(R (R (R Z7433 u16 16) u80 80) u128 128),Z303⟩,⟨Z1143,Z4736,Z1143,Z1143⟩,⟨(R u103 Z1797 103),(R (R Z5453 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),(R Z6538 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z489,Z3800,Z7557,Z489⟩,⟨Z1243,Z4926,Z1243,Z1243⟩,⟨(R u103 Z2021 103),Z5639,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2734,Z6801,Z2734,Z2734⟩⟩,⟨⟨(R Z613 u80 80),Z4194,(R Z7696 u128 128),(R Z613 u80 80)⟩,⟨Z1402,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1402,Z1402⟩,⟨Z2230,(R (R Z5970 u16 16) u80 80),Z2230,Z2230⟩,⟨Z2946,(R Z6981 u128 128),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z2990 126),(R (R Z7069 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),(R Z4270 u20 20),(R Z7740 u128 128),(R Z772 u80 80)⟩,⟨(R u124 Z1443 124),Z5242,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2266 u60 60),Z6054,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z174,Z3385,Z7357,Z174⟩,⟨Z1033,(R (R Z4512 u63 63) u127 127),Z1033,Z1033⟩,⟨Z1624,(R Z5366 u20 20),Z1624,Z1624⟩,⟨(R Z2458 u16 16),(R (R Z6326 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z343,Z3620,(R (R Z7459 u16 16) u80 80),Z343⟩,⟨Z1181,(R Z4789 u20 20),Z1181,Z1181⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z6638,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z531,Z3856,Z7614,Z531⟩,⟨Z1309,Z4966,Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R Z5708 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z6843,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3087 124),Z7153,(R u1 Z43 1)⟩,⟨(R Z907 u20 20),Z4313,(R Z7769 u40 40),(R Z907 u20 20)⟩,⟨(R u124 Z1459 124),Z5270,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2285 124),(R (R Z6111 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z192,Z3456,(R Z7391 u128 128),Z192⟩,⟨(R u93 Z1077 93),Z4576,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z6386,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z386,Z3677,(R (R (R Z7478 u16 16) u80 80) u128 128),Z386⟩,⟨Z1204,Z4816,Z1204,Z1204⟩,⟨Z1863,(R (R Z5541 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2626,Z6750,Z2626,Z2626⟩⟩,⟨⟨Z560,Z3991,Z7645,Z560⟩,⟨Z1345,Z5002,Z1345,Z1345⟩,⟨Z2166,(R (R Z5749 u63 63) u127 127),Z2166,Z2166⟩,⟨Z2855,Z6878,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7199 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z958 u20 20),(R (R Z4367 u63 63) u127 127),(R Z7803 u40 40),(R Z958 u20 20)⟩,⟨(R u93 Z1493 93),(R Z5313 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3503,(R (R Z7414 u16 16) u80 80),(R u14 Z267 14)⟩,⟨Z1119,Z4676,Z1119,Z1119⟩,⟨(R Z1759 u102 102),Z5432,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2514 113),Z6454,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z455,Z3761,Z7522,Z455⟩,⟨Z1231,Z4862,Z1231,Z1231⟩,⟨(R Z1948 u40 40),Z5598,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2671 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4054,Z7668,(R Z588 u16 16)⟩,⟨Z1370,Z5042,Z1370,Z1370⟩,⟨Z2198,(R (R Z5842 u63 63) u127 127),Z2198,Z2198⟩,⟨(R Z2890 u128 128),(R (R Z6940 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u65 Z128 65)⟩,⟨Z1017,Z4408,(R Z7847 u128 128),Z1017⟩,⟨Z1553,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6258,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z314,Z3574,(R (R Z7438 u16 16) u80 80),Z314⟩,⟨Z1147,Z4741,Z1147,Z1147⟩,⟨(R u103 Z1809 103),Z5458,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),Z6558,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,Z3817,Z7573,Z501⟩,⟨Z1247,(R Z4937 u20 20),Z1247,Z1247⟩,⟨(R u103 Z2026 103),Z5653,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2757,Z6819,Z2757,Z2757⟩⟩,⟨⟨(R Z617 u80 80),Z4210,Z7700,(R Z617 u80 80)⟩,⟨Z1408,Z5211,Z1408,Z1408⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7001 u40 40),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39650 ok39650)
