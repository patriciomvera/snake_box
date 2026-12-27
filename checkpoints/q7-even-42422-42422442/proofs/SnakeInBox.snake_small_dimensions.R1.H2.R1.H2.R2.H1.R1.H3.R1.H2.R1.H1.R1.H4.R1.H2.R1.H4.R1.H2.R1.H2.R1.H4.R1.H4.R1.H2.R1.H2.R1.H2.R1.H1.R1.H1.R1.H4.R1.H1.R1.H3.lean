import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 7969822192339821985828) (lf 57349)) (node (lf 34636696838159) (lf 963865988708352046) (lf 34636696838159) (lf 34636696838159)) (node (lf 101717107974313) (lf 8855337962174994251806) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321693) (lf 11006148635) (lf 6510321693) (lf 6510321693))) (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 10920724715757726105608) (lf 14362001443) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 118756383326216) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 7822284257551779889168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 900818889976905780) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722662957) (lf 134149948997646) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14295408773) (lf 10469531676) (lf 14295408773) (lf 14295408773)) (node (lf 31339638579221) (lf 100066027552796) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 963886876946251860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 1441872) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597575) (lf 3408145) (lf 9076843009546522525732) (lf 1597575)) (node (lf 1368227) (lf 12080021539) (lf 1368227) (lf 1368227)) (node (lf 516123) (lf 10604232734) (lf 516123) (lf 516123)) (node (lf 53332555800657) (lf 15972810779) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13490004103) (lf 3506497) (lf 13490004103) (lf 13490004103)) (node (lf 101716168319113) (lf 16107724912) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933595545776) (lf 8855446056262632734764) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944167) (lf 1153018270757945352) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 3162487) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 131951059927056) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 8265006136212335362102) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 140747421515796) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 963877533244899358) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 117658213859356) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 16107159664) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 13153992772) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1108016362028974190) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 954868679756480547) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575925) (lf 7822320299542938452008) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 828753601303609382) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3195211) (lf 11476770955) (lf 11476770955)) (node (lf 7181017131) (lf 7084261372214724771856) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115941660810297348) (lf 864786794422992942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015))) (node (node (lf 792713258540826760) (lf 734173610343907344) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 7895963154052764991516) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040845511) (lf 131953610063926) (lf 16040845511) (lf 16040845511)) (node (lf 1080995317913796782) (lf 7305649325995941199894) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12416376969) (lf 963862690173468712) (lf 12416376969) (lf 12416376969)) (node (lf 65424767508519) (lf 7822194193255813709854) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 1107970729612066824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443613373) (lf 16509747280) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1153049056546455632) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 1080973874818842696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1071975468972752984) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3440987) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856059404) (lf 8855211853688846254096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503909063) (lf 123156980039726) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 1153018271026380812) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 13087408144) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497287824) (lf 8855220867485170778140) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 5839167571) (lf 131954281152576) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 130852890460196) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 221203) (lf 954857684640227372) (lf 221203) (lf 221203)) (node (lf 135801968418983) (lf 7896017198347805163550) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 1098963530759962638) (lf 123709622493385) (lf 123709622493385)) (node (lf 70926084087873) (lf 140753461313646) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 7969876235535350530084) (lf 548871)) (node (lf 105014031999119) (lf 1080959579020197934) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416639145) (lf 8265096195010743402526) (lf 12416639145) (lf 12416639145)) (node (lf 8523620447) (lf 1441819) (lf 8523620447) (lf 8523620447))) (node (node (lf 40133315338247) (lf 3424567) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168335525) (lf 117656200593443) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806492703664705601592) (lf 7896107278036934131756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 140746616209416) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956875) (lf 3309933) (lf 9731956875) (lf 9731956875)) (node (lf 11142112669538808283150) (lf 7822320286348798918672) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 8265105214304626065460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639371844329701420) (lf 792723703900438542) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 7822230220957683957892) (lf 774708756708950046) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 131955623329876) (lf 134704738771141) (lf 134704738771141)) (node (lf 1108019665060905138) (lf 15973351534) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1335443) (lf 3178773) (lf 1153018272771211302) (lf 1335443)) (node (lf 29140078370853) (lf 98966986276916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 95668786282536) (lf 1564861) (lf 1564861)) (node (lf 12987084341976450695256) (lf 16509747227) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 128105521225897) (lf 1032259) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620096901296) (lf 1080958477025542188) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986864231) (lf 882780299124572168) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 6346391615862070296604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044953874296258756) (lf 109963377180726) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438291503) (lf 9076536755975767752724) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12282159239) (lf 1080971123556745246) (lf 12282159239) (lf 12282159239)) (node (lf 134702859460773) (lf 1008892086894460956) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 698139315229851656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 135253084520516) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 1368103) (lf 963875879145463872) (lf 1368103) (lf 1368103)) (node (lf 4094074909) (lf 7896161319033439420456) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 1044936279022436408) (lf 843843) (lf 843843))) (node (node (lf 15944059559947) (lf 3211601) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772000427) (lf 86871082516496) (lf 15772000427) (lf 15772000427)) (node (lf 125907571875973) (lf 8855337970971087274030) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 91268860657676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96766755192968) (lf 864780748316999696) (lf 96766755192968) (lf 96766755192968)) (node (lf 132503030833321) (lf 6715389547731715719196) (lf 132503030833321) (lf 132503030833321)) (node (lf 15973728454) (lf 7896107289032050409536) (lf 15973728454) (lf 15973728454)) (node (lf 62129856946257) (lf 792724803948953622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563844233) (lf 11275624488) (lf 14563844233) (lf 14563844233)) (node (lf 65424633258007) (lf 94568603549726) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 738675560435449868) (lf 1777753) (lf 1777753)) (node (lf 17181802684) (lf 130856380121176) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 109964250038344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523358271) (lf 7084360466799689891884) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1099009161364930670) (lf 1925315) (lf 1925315))) (node (node (lf 11611021453) (lf 3375457) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577771) (lf 7822203192758487072784) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461608) (lf 6051207674188580175886) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46731190509573) (lf 756694358065217564) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187603) (lf 7379508363183486566428) (lf 3557187603) (lf 3557187603)) (node (lf 16309215443) (lf 116561655005256) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 11812519974) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269899) (lf 11543085091) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 810734802801426462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 972862741596012564) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141303352131776) (lf 792724804888477732) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 7969885242734605287460) (lf 1106053)) (node (lf 999903581552459918) (lf 95668451393582) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953526441) (lf 8855401012569777553438) (lf 12953526441) (lf 12953526441)) (node (lf 8523603999) (lf 13153894427) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740205138888510980100) (lf 3391803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318121824393) (lf 15033172003) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441222253865304120) (lf 7896161321232462676012) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15638241445) (lf 8560027915313891016712) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510375) (lf 900799098767605776) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745161) (lf 8855446060660679245876) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177957) (lf 828759097989333006) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830836371463) (lf 819744752982736926) (lf 47830836371463) (lf 47830836371463)) (node (lf 93091568025198314593337380) (lf 7896107269240841109532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070630109380) (lf 123159664394326) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724904574675183108148) (lf 107764488110136) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 3162391) (lf 9445777892120896274470) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 954863182198366262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564851) (lf 7822239234749645635624) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 17181139072) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13490266249) (lf 3342661) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034123428) (lf 6641530507245635469328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 7969885227341442498568) (lf 7986798631) (lf 7986798631))) (node (node (lf 1224988445433233416) (lf 3359103) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 7084261378811794538524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296242312) (lf 116560447045686) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13503584177088541540398) (lf 108861718052886) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118208171532435) (lf 89620801896478) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 6641584558137745408030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 747682759421771784) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 127556637229126) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 8560262135479863541828) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1080969471201927232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559197) (lf 963862687690440744) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 1044942876092203076) (lf 942147) (lf 942147))) (node (node (lf 9887580933094851559428) (lf 3539285) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1417261) (lf 7822176171160722800656) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 108861046964236) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3422740499) (lf 954870333050617872) (lf 3422740499) (lf 3422740499)) (node (lf 106114751733905) (lf 8264916049926136627228) (lf 106114751733905) (lf 106114751733905)) (node (lf 130856783495310) (lf 8855392024062220468288) (lf 130856783495310) (lf 130856783495310)) (node (lf 70926084186193) (lf 11812503588) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 118757323341960) (lf 810742494416699427) (lf 118757323341960) (lf 118757323341960)) (node (lf 93696104730989123407855638) (lf 7895990176750040891422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 1098963530625744908) (lf 53332287332425) (lf 53332287332425)) (node (lf 115457138711704186634747966) (lf 130857453863016) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 1080980471888609364) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 1597603) (lf 792711608869699592) (lf 1597603) (lf 1597603))) (node (node (lf 11611119757) (lf 3514795) (lf 11611119757) (lf 11611119757)) (node (lf 130304007577765) (lf 98965710602256) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 7896071253637961613364) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 11812323342) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 8855247889082935050268) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 117661166649416) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 118758396592166) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10478164998020038606860) (lf 94568939765804) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653868811560468630) (lf 7379562407478526738462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 1107970730417373204) (lf 1007711) (lf 1007711)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 8707836070477622345764) (lf 1597573)) (node (lf 319523) (lf 900818886352863267) (lf 319523) (lf 319523)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 1269840) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205152083120300036) (lf 3350935) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128104447402121) (lf 123156242088032) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171377) (lf 954857687458938924) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3457393) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 8855401004873196158992) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 1080962875072053300) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177901) (lf 90169885884436) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044238822162438) (lf 900827138461597726) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702591025331) (lf 8855392004271011168284) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 14362329174) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 130854232637496) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1153022671488811064) (lf 1409392645)) (node (lf 99517145063557) (lf 12214362166) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466523) (lf 7822284270745919422504) (lf 1466523) (lf 1466523)) (node (lf 17181712606) (lf 828752499644497956) (lf 17181712606) (lf 17181712606))) (node (node (lf 2885787659) (lf 3260743) (lf 2885787659) (lf 2885787659)) (node (lf 8560118009301034107016) (lf 85771570872336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8560262102494514708488) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030849709) (lf 8264852999531353325596) (lf 132503030849709) (lf 132503030849709)) (node (lf 1605772) (lf 963870384271835190) (lf 1605772) (lf 1605772)) (node (lf 132507192058031) (lf 6125057705276382412822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551422750854) (lf 819747502097350696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 6420241643651337650206) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 972862740790706184) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805122822326) (lf 14496235600) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 1153030364848586822) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 13087801408) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548469) (lf 131952670539816) (lf 1548469) (lf 1548469)) (node (lf 1990885) (lf 972886381565771846) (lf 1990885) (lf 1990885))) (node (node (lf 9731940491) (lf 3277145) (lf 9731940491) (lf 9731940491)) (node (lf 59926403915789) (lf 6641602564839673528336) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 8855401021365870575662) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960214593576) (lf 130851279847436) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161191059) (lf 1080971122617221136) (lf 14161191059) (lf 14161191059)) (node (lf 7084346957107568115856) (lf 6715398554930970476572) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 62128917192721) (lf 963875881829974080) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323242064) (lf 11006509092) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 118759605043336) (lf 864785697394393132) (lf 118759605043336) (lf 118759605043336)) (node (lf 101717107859607) (lf 6715425577628246376478) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 738675560569667598) (lf 14564384981) (lf 14564384981)) (node (lf 2105473) (lf 135255768875116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 116556688949283) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575599) (lf 7084369473998944649260) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 101164197019656) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204103) (lf 3309923) (lf 17043571204103) (lf 17043571204103)) (node (lf 130303739076749) (lf 7822239221555506102288) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 7822320306140008218676) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 118756785979406) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537312389) (lf 1080949679992365084) (lf 10537312389) (lf 10537312389)) (node (lf 16308920467) (lf 7379517370382741323804) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1080973870188331080) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 140748629475366) (lf 1990771) (lf 1990771))) (node (node (lf 103364630364308) (lf 864786790463569966) (lf 103364630364308) (lf 103364630364308)) (node (lf 35737953558569) (lf 105563719991326) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 972862741730230294) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 1044931881579905060) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8560118002699601379364) (lf 90117)) (node (lf 10551816850382935736334) (lf 1008901980485435427) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12416639157) (lf 109961766567966) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 11007123492) (lf 6241820701) (lf 6241820701))) (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378440740) (lf 14362632278) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 864796144030826654) (lf 105564659515436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693605) (lf 127552476479496) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448981879765196806) (lf 3342697) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1433647) (lf 8265006115321614434320) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 8855392017465150701620) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639371844329750628) (lf 135249460641806) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 14295670933) (lf 13087506460) (lf 14295670933) (lf 14295670933)) (node (lf 29140480991253) (lf 819740902544556060) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 8855446078252865290324) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 14496956504) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1204363) (lf 3457297) (lf 828759099599945766) (lf 1204363)) (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 1007679) (lf 7822194198753371848744) (lf 1007679) (lf 1007679)) (node (lf 70925010280529) (lf 15973179502) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9731907717) (lf 3522881) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160357) (lf 131952335110256) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151800) (lf 123156845821996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 8560117987306438590472) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745353871) (lf 3252619) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971407) (lf 1080943083862753296) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 105565330604086) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574827) (lf 792723704303091732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546503) (lf 1008895937332641822) (lf 10671546503) (lf 10671546503)) (node (lf 101716973625493) (lf 963856090620674076) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 1269883) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 118760409858116) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 1153052358302761070) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 954868685058244672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 7896107275837910876200) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 1044926383417786406) (lf 827427) (lf 827427))) (node (node (lf 11476787339) (lf 3293515) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 7379409277394614468624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295834821) (lf 7822320302841473335342) (lf 14295834821) (lf 14295834821)) (node (lf 16577781959) (lf 7231790286609372577804) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724123619464) (lf 711647910458277904) (lf 79724123619464) (lf 79724123619464)) (node (lf 132504104607919) (lf 8855193845887406506012) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966907023) (lf 1080963974583681078) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 8560027923010472411158) (lf 1974385) (lf 1974385))) (node (node (lf 14563860617) (lf 1008898686447255592) (lf 14563860617) (lf 14563860617)) (node (lf 65424767508503) (lf 7895981169550786134046) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 1153006725885853704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17181868268) (lf 17180917840) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 13422362659) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1098997066737025112) (lf 1892547) (lf 1892547))) (node (node (lf 9731940485) (lf 3490139) (lf 9731940485) (lf 9731940485)) (node (lf 11068532865973856010252) (lf 94567664025616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430036103) (lf 1008901982499110958) (lf 14430036103) (lf 14430036103)) (node (lf 128108474212521) (lf 828739302619283468) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004465171) (lf 89619862372368) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855301943827363070096) (lf 95667980976156) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430150867) (lf 1080969472141819968) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 134151425392676) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1286299) (lf 963864884028997667) (lf 1286299) (lf 1286299)) (node (lf 135802505322663) (lf 8264952079822667284510) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 698140415546802196) (lf 15101272277) (lf 15101272277)) (node (lf 17248952545) (lf 135256305746036) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 8781532974780047196196) (lf 155659)) (node (lf 855771350710796430) (lf 11677319203) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703145) (lf 8855392005370522796062) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338079) (lf 1441947) (lf 6510338079) (lf 6510338079))) (node (node (lf 22541129293829) (lf 3178809) (lf 22541129293829) (lf 22541129293829)) (node (lf 92919941079177) (lf 117660831432790) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806492703664705601592) (lf 8855337969871575646252) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594852390) (lf 7896107262643771342864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333810761) (lf 8855401024664405458996) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177963) (lf 7969732108252646506510) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 878296495940796446) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 8265006121918684200988) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 1080980467258097748) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 16376004724) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3227925) (lf 8560118003799113007142) (lf 1597587)) (node (lf 29140078338053) (lf 864791188308672547) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548467) (lf 8264952085320225423400) (lf 1548467) (lf 1548467)) (node (lf 12987084341976450695248) (lf 16510050422) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 11342585993) (lf 3227973) (lf 11342585993) (lf 11342585993)) (node (lf 128104984289417) (lf 1597566) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 11543756844) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 7969876220142187741192) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 6420178592157042720796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 972888033719779464) (lf 900819989488533558) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503584177088541573222) (lf 828759098391986196) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14429642887) (lf 10940039198) (lf 14429642887) (lf 14429642887)) (node (lf 134702322458773) (lf 131951865233436) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 698140414741495816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798700558169410289718) (lf 140750642741316) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 9445624786226239815748) (lf 13221568645)) (node (lf 30239724216359) (lf 1008911880586788928) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094009373) (lf 116559507521576) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 1071957876786708536) (lf 843811) (lf 843811))) (node (node (lf 24740957888523) (lf 3244369) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452171) (lf 711647914417700880) (lf 11745452171) (lf 11745452171)) (node (lf 15369674949) (lf 109962840309806) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 11812306956) (lf 1908841) (lf 1908841))) (node (node (lf 96766755176584) (lf 864770297789153296) (lf 96766755176584) (lf 96766755176584)) (node (lf 106114751766673) (lf 7379472334386467536924) (lf 106114751766673) (lf 106114751766673)) (node (lf 14899789966) (lf 109964048269376) (lf 14899789966) (lf 14899789966)) (node (lf 62129856913489) (lf 828759098526203926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14564139157) (lf 11274838056) (lf 14564139157) (lf 14564139157)) (node (lf 65424633159703) (lf 774706005782396958) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 882790748511567884) (lf 53332287348821) (lf 53332287348821)) (node (lf 16376496316) (lf 134154915053656) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 2617434119) (lf 3309867) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 963886874261880867) (lf 1384489) (lf 1384489)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1108016360619688046) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 95667175669776) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 100067638165556) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855486620552901755048) (lf 792716007318929422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 46732801187861) (lf 46732801187861)) (node (lf 7717953587) (lf 7822230220953321111580) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 954873080621727816) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 101166210285606) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286173) (lf 11544059948) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1044920335634071572) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 6789149506826970382372) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 8560181053094384680996) (lf 1138821)) (node (lf 8191210140077751713934) (lf 819754099167117364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495992488) (lf 117658348077086) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1843423) (lf 13154607172) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605864921497911300) (lf 3473723) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 15033720928) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691389105) (lf 8265096202707324796972) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 792724803009429512) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 3342703) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510351) (lf 8855391997673941401616) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485877768) (lf 123157382692916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057823917) (lf 1044931880103510030) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447049751) (lf 864780749256523806) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 109961632350236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972894631594852500) (lf 1008923972731666518) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724904574675183108148) (lf 12348686392) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409359877) (lf 3211543) (lf 891813893100847160) (lf 1409359877)) (node (lf 99517413531813) (lf 1008906383028650038) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564843) (lf 7896026211044618059816) (lf 1564843) (lf 1564843)) (node (lf 140752589668568) (lf 17180917883) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 6715317483540607893520) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 9445624753240890982408) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851340) (lf 3383707) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97318524526761) (lf 7379409283991684235292) (lf 97318524526761) (lf 97318524526761)) (node (lf 1486246156182241290) (lf 8265105215404137693238) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175194347) (lf 10066984982) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488007) (lf 774711505823563816) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 8264898036627138740254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 828747552714588168) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259766) (lf 130855172161606) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 9445705851019532632132) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 12885426211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581245) (lf 8855446054063609479208) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 1071964473856475204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 8855193839290336739344) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 116559910174766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807456308923179341512744) (lf 9395896332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 82814444134824463330082835) (lf 963877532305375248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607913) (lf 8855211860285916020764) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192777) (lf 116561118134336) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084153425) (lf 101166076067876) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118759605059732) (lf 810742501865848876) (lf 118759605059732) (lf 118759605059732)) (node (lf 93696104730988573316399126) (lf 8264925058224903012382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205854937160) (lf 1107970729880502284) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 115457138711704186634616894) (lf 135255500439656) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 14228414548) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 8855247897879028072492) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 90169080578056) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 810727106220032016) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852103) (lf 8265006135112823734324) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 101164599672846) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147925139) (lf 900827138327379996) (lf 12147925139) (lf 12147925139)) (node (lf 16308936883) (lf 98966515908636) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 963880279876485192) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587504) (lf 127554489745446) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85837127663780156267462668) (lf 810743601377476654) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515577) (lf 7822284265248361283614) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 10403102742) (lf 778267) (lf 778267)) (node (lf 3227907) (lf 9076545771971115532324) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 8781623046772594769956) (lf 1138823)) (node (lf 352291) (lf 963869282075574307) (lf 352291) (lf 352291)) (node (lf 499739) (lf 1008893186406088734) (lf 499739) (lf 499739)) (node (lf 1826975) (lf 14496784472) (lf 1826975) (lf 1826975))) (node (node (lf 9731907719) (lf 3375425) (lf 9731907719) (lf 9731907719)) (node (lf 101716705222821) (lf 16107044899) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728433) (lf 8855401020266358947884) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 9445480638052814864392) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222795) (lf 3482023) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 117657408552976) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668906183) (lf 12080627764) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941733) (lf 11812372500) (lf 1941733) (lf 1941733))) (node (node (lf 10256777044239291965446) (lf 954849988058832926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517816152213) (lf 116558702215196) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 131956428636256) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 135252279214136) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 972885283463430212) (lf 2483134469)) (node (lf 125906229469349) (lf 13087719478) (lf 125906229469349) (lf 125906229469349)) (node (lf 1400987) (lf 8265006128515753967656) (lf 1400987) (lf 1400987)) (node (lf 17181712600) (lf 882795697320525860) (lf 17181712600) (lf 17181712600))) (node (node (lf 2885804043) (lf 3293511) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 6346391609265000529936) (lf 1400875) (lf 1400875)) (node (lf 11953940565910847266882) (lf 8265006131814288850990) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 9445705818034183798792) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 3506559) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783081) (lf 86871887822876) (lf 106114751783081) (lf 106114751783081)) (node (lf 15839297676) (lf 8855446061760190873654) (lf 15839297676) (lf 15839297676)) (node (lf 16175194287) (lf 792723704437309462) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659209) (lf 864783498371137576) (lf 10134659209) (lf 10134659209)) (node (lf 31339772796967) (lf 6641602572536254922782) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 15570108496) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3326245) (lf 9445705852119044259910) (lf 1105927)) (node (lf 100616656707719) (lf 105564056043584) (lf 100616656707719) (lf 100616656707719)) (node (lf 12684992669) (lf 11275321384) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3342681) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068316684945203691532) (lf 6715389541134645952528) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503794375) (lf 117659421818926) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 134149814779916) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013723795) (lf 9663963152) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320616) (lf 7822203199355556839452) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513271053890756680) (lf 8855446067257749012544) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577380161132323209296) (lf 118758262374436) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1269787) (lf 864785690951942188) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 7084360459103108497438) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 882790748645785614) (lf 123709622509769) (lf 123709622509769)) (node (lf 70927023743073) (lf 140753327095916) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 116556688949315) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575583) (lf 7822239236948668891180) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 3178857) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936768500368374268044) (lf 8855256889685120040976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964745) (lf 7896107282434980642868) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 127552879132686) (lf 16040943787) (lf 16040943787))) (node (node (lf 12147990677) (lf 1080953531236483100) (lf 12147990677) (lf 12147990677)) (node (lf 8929043885775664726162) (lf 7822239228152575868956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 13422805064) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 12349472824) (lf 7986913395) (lf 7986913395))) (node (node (lf 103364630364300) (lf 900815593925050414) (lf 103364630364300) (lf 103364630364300)) (node (lf 35737953542185) (lf 864777998329970718) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 1044920335768289302) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 1153018272636993572) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 9076626836764408348708) (lf 155653)) (node (lf 10551960982613777399830) (lf 1008901984982138926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719529) (lf 900806795349000222) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 11006861348) (lf 1826911) (lf 1826911))) (node (node (lf 1122313) (lf 3473717) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378424328) (lf 14362001475) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1581121) (lf 864785694911365164) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 130851011411976) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3195245) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 105562780467216) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 116560312827956) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429734148749317144620) (lf 140747018862606) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117108525670533) (lf 89620667678748) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987412517) (lf 7379562406379015110684) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 123159530176596) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 15570698344) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 3522833) (lf 1044931881714122790) (lf 1335435)) (node (lf 1466531) (lf 12080144436) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 94569274638376) (lf 417835) (lf 417835)) (node (lf 106390194929471084095537232) (lf 15972917358) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 131954482593904) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231151792) (lf 1008900882987483180) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 9445561702846107680776) (lf 7047274567) (lf 7047274567))) (node (node (lf 6420178585566483398790) (lf 3277175) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 9664708624) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 864791192469504054) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574767) (lf 6789140490831622602772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282224791) (lf 1080953531370700830) (lf 12282224791) (lf 12282224791)) (node (lf 134702591025317) (lf 8855446047466539712540) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 698134917183275016) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 127556503011396) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9445777902016500924472) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 954868679756505152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575901) (lf 8855337967672552390696) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 1071947981182058534) (lf 876647) (lf 876647))) (node (node (lf 765696608578928779) (lf 3342667) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11745468587) (lf 7822131135164449013776) (lf 11745468587) (lf 11745468587)) (node (lf 15369576645) (lf 7896107279136445759534) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 82472767504396) (lf 16577781927) (lf 16577781927))) (node (node (lf 792713258540826760) (lf 878288798419763216) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030849681) (lf 92369446043676) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040648847) (lf 12214845494) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 9002749780780306956310) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14564139159) (lf 1080956280485314600) (lf 14564139159) (lf 14564139159)) (node (lf 30239992635415) (lf 8264916051025648255006) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 698139315498287116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753864851644) (lf 127557845188696) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 1543626759) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 13423108168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1108013062084804712) (lf 1892515) (lf 1892515))) (node (node (lf 95118293082253) (lf 3539291) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 774698309201002512) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503777927) (lf 131953073193006) (lf 15503777927) (lf 15503777927)) (node (lf 132506789159081) (lf 792714907807285262) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46731190509587) (lf 107212048416784) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 783712105525526556) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 12885934144) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 135250937036836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302683) (lf 963864889196724268) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 8855247890182446678046) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 10403086356) (lf 14564368585) (lf 14564368585)) (node (lf 17248952513) (lf 140753863966836) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 9002893903664964468772) (lf 548883)) (node (lf 999886538786652302) (lf 11678277678) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953526453) (lf 116558836432926) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 1441915) (lf 8523604055) (lf 8523604055))) (node (node (lf 40134926016521) (lf 3211577) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 1080987066810892384) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441222253865320508) (lf 109962706092076) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16443580645) (lf 6789140484234552836104) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 3211631) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142328850567594852366) (lf 8265042144118633463824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933703852041) (lf 117659824472116) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057873069) (lf 9076536752677232869390) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650327059) (lf 783715955963707422) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 14228111444) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675403390463279188) (lf 16510222454) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 9445561719338782097446) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 864791194952532022) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 98967321215016) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450662480) (lf 16509788278) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 13490069641) (lf 3260741) (lf 13490069641) (lf 13490069641)) (node (lf 128105521160329) (lf 5829873768000938803216) (lf 128105521160329) (lf 128105521160329)) (node (lf 581699) (lf 7896017207143898185774) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 9445615746041636225032) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3219847) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 6641539521041959993372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044945627757707400) (lf 8265096208204882935862) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503521126143666995246) (lf 90170020102166) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429905047) (lf 10603749406) (lf 14429905047) (lf 14429905047)) (node (lf 6936804533563976614036) (lf 1080949680932519964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 10402988040) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 13288210502) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 972885277557784644) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1008913531800387648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 8265105207707556298792) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 891820488761327684) (lf 942187) (lf 942187))) (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 6420223621556246741008) (lf 15772016811) (lf 15772016811)) (node (lf 14295801989) (lf 900815591442022446) (lf 14295801989) (lf 14295801989)) (node (lf 62129453998121) (lf 101164465455116) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1543675923) (lf 900827137522073616) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 7822194192156302082076) (lf 132504104607917) (lf 132504104607917)) (node (lf 15973531790) (lf 900825487046672448) (lf 15973531790) (lf 15973531790)) (node (lf 70926084202577) (lf 1107982275423682582) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14564139145) (lf 92369916510248) (lf 14564139145) (lf 14564139145)) (node (lf 93694038668630720082395158) (lf 7084333437505344225310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 972862741059141644) (lf 48934106603593) (lf 48934106603593)) (node (lf 70927023792239) (lf 135254426697816) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 1080980466318344227) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 76974940848136) (lf 1990851) (lf 1990851))) (node (node (lf 10537246853) (lf 3473761) (lf 10537246853) (lf 10537246853)) (node (lf 103915728511141) (lf 7379508356586416799760) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964805) (lf 7379562419573154644020) (lf 48933166964805) (lf 48933166964805)) (node (lf 1049465172316979368) (lf 90169483231246) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182981046450943836164) (lf 783715955829489692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 92487031301390908245950482) (lf 7896017197248293535772) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 8265105225299742343240) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347121) (lf 107763280150566) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10478020865789331144716) (lf 11543273516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 1071941933398343700) (lf 1007709) (lf 1007709)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 9002902910864219226148) (lf 1204357)) (node (lf 1335331) (lf 864790088797028387) (lf 1335331) (lf 1335331)) (node (lf 516157) (lf 963857190132301854) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 13154345028) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205152082650513412) (lf 3506491) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716168335497) (lf 15033172035) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197744825) (lf 8855392013067104190508) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3375473) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155303) (lf 116557896908816) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502125765) (lf 1008905281033994292) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974509) (lf 1071953477867782158) (lf 1974509) (lf 1974509))) (node (node (lf 10256632915856606773254) (lf 864777994370547742) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93091568025196665124454420) (lf 900805695837372444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070630109332) (lf 131955757547606) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1675403389523623988) (lf 118759604551736) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 1044936280431722552) (lf 2483101701)) (node (lf 95119098552453) (lf 1080963977066709046) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564827) (lf 8264961092519480180776) (lf 1564827) (lf 1564827)) (node (lf 15101313240) (lf 747687708499165220) (lf 15101313240) (lf 15101313240))) (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 8560118005452542083208) (lf 7084252365015470014480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 972852292208951304) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250851336) (lf 3408255) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106114751783085) (lf 7822131141761518780444) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906414733) (lf 8855401025763917086774) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090799) (lf 118757322850326) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532423) (lf 783718705078321192) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 92369580261406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 882790748243132424) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 135253218738246) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 9445777908613570691140) (lf 13221666949)) (node (lf 100617059377319) (lf 12886237248) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 123156577386536) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1098986071620747332) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 3490135) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964965) (lf 92368640737296) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 954858786970566702) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 118756651761676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 1008895936393117712) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 94568469331996) (lf 132503030800529) (lf 132503030800529)) (node (lf 53331750363153) (lf 954868682575216704) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279995991999184976) (lf 107763145932836) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 972878684649324680) (lf 819749701120606252) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107957927) (lf 95668115193886) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346960968) (lf 698139315632504846) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 115457138711704186097745982) (lf 140753058660456) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 14227767363) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341855) (lf 98967589650476) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 7084369458605781860368) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 105565196386356) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960523) (lf 107761669537806) (lf 7449960523) (lf 7449960523))) (node (node (lf 14295408787) (lf 954870333855924252) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 810733703289798684) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 123158724870216) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837104) (lf 130853024677926) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558581) (lf 7896071241543333707806) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 738675561106538518) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260675) (lf 828759099465728036) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 9076770951952484466724) (lf 1204359)) (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 1007677) (lf 131951999451166) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 15570526312) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454791) (lf 3408193) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121808009) (lf 16107462768) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 117659287601196) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 828759097586679816) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3277173) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 123154966773776) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502125705) (lf 7822284278442500816950) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 9932767252) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 963857187447529502) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 954848891365916700) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587159) (lf 1080987064327864416) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 140749837434936) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 118759067680848) (lf 4630618117)) (node (lf 99517413499013) (lf 100066497904694) (lf 99517413499013) (lf 99517413499013)) (node (lf 855787295240175770) (lf 105564391079976) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 843877) (lf 1044925283906158628) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 3342663) (lf 5033287691) (lf 5033287691)) (node (lf 3154485291) (lf 6641539514444890226704) (lf 3154485291) (lf 3154485291)) (node (lf 11953868501719538221060) (lf 8855301942174068244526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577847527) (lf 9445777875628221857800) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015049) (lf 3539327) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524493969) (lf 711654511487467548) (lf 97318524493969) (lf 97318524493969)) (node (lf 1933452) (lf 123157516910646) (lf 1933452) (lf 1933452)) (node (lf 16040943791) (lf 6789140491931134230550) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416376981) (lf 900812295390167080) (lf 12416376981) (lf 12416376981)) (node (lf 34638441930791) (lf 7084324430306089467934) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1071941932593037320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985325) (lf 15972810832) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1044953867785797712) (lf 1006706695)) (node (lf 100617059360903) (lf 107215269642304) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548461) (lf 7084333445201925619756) (lf 1548461) (lf 1548461)) (node (lf 1876131) (lf 127553751547984) (lf 1876131) (lf 1876131))) (node (node (lf 10537246859) (lf 3359067) (lf 10537246859) (lf 10537246859)) (node (lf 11068532865973856059428) (lf 7084324422609508073488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512007) (lf 963865986225324078) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404841) (lf 135249326424076) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (node (lf 8855234388183685070992) (lf 7895990175650529263644) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1513271052884049936) (lf 123158187999296) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 13577380161132188991568) (lf 127554355527716) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 237595) (lf 900827139401121836) (lf 237595) (lf 237595)) (node (lf 135802102669463) (lf 7379508364282998194206) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 972862741193359374) (lf 15101272279) (lf 15101272279)) (node (lf 70927023743041) (lf 134156391448686) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 1080981569252753494) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 100067101294636) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 108860778528776) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3211625) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 100065222246416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 8855337974269622157364) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857723322538) (lf 129751902421006) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 14295474325) (lf 10469269532) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 7896026204447548293148) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 8855401042256591503444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 13154779204) (lf 7852679219) (lf 7852679219))) (node (node (lf 846763051944411276) (lf 954858784151855150) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1405154423445291048) (lf 7822320294045380313118) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14899888282) (lf 1098963531296833558) (lf 14899888282) (lf 14899888282)) (node (lf 3350935) (lf 7231952429390097743908) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 7305793448880598712356) (lf 286727)) (node (lf 10551960982613777399822) (lf 1008913530592428078) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526455) (lf 7896161313535881281566) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 11141341222) (lf 6510338135) (lf 6510338135))) (node (node (lf 22541129293831) (lf 3408183) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318121824421) (lf 14362894422) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702584) (lf 7822320301741961707564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 135249057988616) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 3244397) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049777679) (lf 864770301748576272) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 954862085505450036) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639371844329750572) (lf 6125057700878335901710) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 117110136283269) (lf 756694358199435294) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1008922873220038740) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 15839133804) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 3490067) (lf 1107982276497424422) (lf 1597579)) (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (node (lf 94905178124558540946620442) (lf 8264925063722461151272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 16375832692) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11342520453) (lf 3178821) (lf 11342520453) (lf 11342520453)) (node (lf 101716705222793) (lf 1335422) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231119024) (lf 131952938975276) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 6198817663272125448220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906121) (lf 7822320307239519846454) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324271) (lf 7305649324896429572116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429708439) (lf 1080950779504255006) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025301) (lf 123155772080156) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 698136016694919176) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162455) (lf 130855037943876) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 891820483728162884) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 963875879145439267) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074925) (lf 109962437656616) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 135251742343195) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 7895918111459421437968) (lf 11611234443) (lf 11611234443)) (node (lf 13490495621) (lf 8265042160611307880494) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 96766755192972) (lf 819744752043212816) (lf 96766755192972) (lf 96766755192972)) (node (lf 106114751766697) (lf 6641602571436743295004) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040845455) (lf 7822320312737077985344) (lf 16040845455) (lf 16040845455)) (node (lf 70926084202605) (lf 9076536757075279380502) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12416360585) (lf 11274616867) (lf 12416360585) (lf 12416360585)) (node (lf 65424633258023) (lf 8855211861385427648542) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 10403020812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181868220) (lf 129756868477016) (lf 17181868220) (lf 17181868220)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 13423370312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1153049058358591592) (lf 1990891) (lf 1990891))) (node (node (lf 10537279629) (lf 3318163) (lf 10537279629) (lf 10537279629)) (node (lf 97318390292621) (lf 6715398548333900709904) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 11677974574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 82472901722126) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004465157) (lf 734173611149213724) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 7084360458003596869660) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 8855392028460266979400) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 140748495257636) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269907) (lf 1080958479508570156) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 98966650126366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 882790749048438804) (lf 15101272265) (lf 15101272265)) (node (lf 17248821441) (lf 140753998184566) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 9076680879959936892964) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 13087653934) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416622761) (lf 954849990877544478) (lf 12416622761) (lf 12416622761)) (node (lf 6376054815) (lf 12349300792) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740061023700435124228) (lf 3359035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222823) (lf 1080987068958376032) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441222253865320504) (lf 900814491930394668) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15638241477) (lf 7969732104954111623176) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956871) (lf 3244399) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594819598) (lf 109960827043856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729796874249) (lf 963869284760207412) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941739) (lf 792724803412082702) (lf 1941739) (lf 1941739))) (node (node (lf 47830836371475) (lf 810737553727979550) (lf 47830836371475) (lf 47830836371475)) (node (lf 93089501971846011145191444) (lf 864776898818342940) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 8855446079352376918102) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403390463148084) (lf 17181311104) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1089541) (lf 3293461) (lf 8560262118987189125158) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 864791188510081078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548443) (lf 7379517376979811090472) (lf 1548443) (lf 1548443)) (node (lf 12987084341976316444752) (lf 17180917787) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 110512261177481) (lf 3293509) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 6346382602065745772560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 614467) (lf 8264952088618760306734) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 891787498379329544) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3416479) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 6715326497336932417564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044953874296258696) (lf 8855392018564662329398) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503584177088541573166) (lf 11812388886) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 100615985488019) (lf 13087522846) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 10470015004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 738675560167014408) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 118760544075846) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 1153029265336959044) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1080969474624847936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559213) (lf 117659019165736) (lf 12953559213) (lf 12953559213)) (node (lf 876579) (lf 972885282054144068) (lf 876579) (lf 876579))) (node (node (lf 24740957888517) (lf 3424597) (lf 24740957888517) (lf 24740957888517)) (node (lf 8633859947400709554314) (lf 7379454313390888255504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 8265096203806836424750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 107761535320076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3422724115) (lf 954842291477438480) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833297) (lf 7895981168451274506268) (lf 132503030833297) (lf 132503030833297)) (node (lf 15973728398) (lf 7896161332227578953792) (lf 15973728398) (lf 15973728398)) (node (lf 62129722695761) (lf 91270471270436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101165137297544) (lf 783720904101576748) (lf 101165137297544) (lf 101165137297544)) (node (lf 93696104730989123407855654) (lf 7822203200455068467230) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1044920335097200652) (lf 53332287348809) (lf 53332287348809)) (node (lf 115457138711704186634747998) (lf 129757942218856) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 1080980466318344259) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341879) (lf 7896017206044386557996) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 78074452492296) (lf 1990819) (lf 1990819))) (node (node (lf 11610988677) (lf 3490145) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 8855247882485865283600) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 7822284277342989189172) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110232232) (lf 91268994875406) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10182981059645083369476) (lf 819744752848519196) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 8855401035659521736776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314353) (lf 11140726822) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10478164998020038606868) (lf 13087637548) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076653869361651826838) (lf 819742002056183838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1098963531162615828) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 7969741127546529169444) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8560262117887677497380) (lf 1335429)) (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 499763) (lf 8855446048566051340318) (lf 499763) (lf 499763)) (node (lf 1827031) (lf 13288824902) (lf 1827031) (lf 1827031))) (node (node (lf 9740205152083120300038) (lf 3522875) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128105521160359) (lf 15033983072) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197744817) (lf 116559775957036) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 7969741112153366380552) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3408241) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 954842294296150032) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 131953475846196) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177901) (lf 6051207677487115059220) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777031044682629126) (lf 900809546275553310) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973740197) (lf 7896161312436369653788) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070629994644) (lf 1080981566769725526) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443662549) (lf 127555697705016) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 3326231) (lf 1107986675215024184) (lf 4630585349)) (node (lf 125905692598437) (lf 12215148598) (lf 125905692598437) (lf 125905692598437)) (node (lf 1466539) (lf 100066832859176) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 828752501791981604) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034123400) (lf 7379400270195359711248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1152996279988125704) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250834952) (lf 3441023) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97318524526737) (lf 7895918118056491204636) (lf 97318524526737) (lf 97318524526737)) (node (lf 1933508) (lf 117659958689846) (lf 1933508) (lf 1933508)) (node (lf 16175194343) (lf 135249997512726) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 810740302842593320) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 756691607272882206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 891797947497889800) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 140750776959046) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 972886377069412422) (lf 13221798021)) (node (lf 96218610196615) (lf 12885450816) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685058205) (lf 1008898683964227624) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1107993270875504708) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3178841) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124849165) (lf 756683910691487760) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 127552744914956) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013707411) (lf 1008885487811190800) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 774704906270769180) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 117660629778496) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132323242088) (lf 108862657576996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 118759605059720) (lf 864785690750451747) (lf 118759605059720) (lf 118759605059720)) (node (lf 105015777091751) (lf 783713205037154334) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 10403037198) (lf 119311441764553) (lf 119311441764553)) (node (lf 115457101795695841518534718) (lf 130857722298476) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 14228676692) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 810742499382820908) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 11812274184) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204107) (lf 3195235) (lf 17043571204107) (lf 17043571204107)) (node (lf 103915460010125) (lf 7379517363785671557136) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453641) (lf 864790092957876276) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 9530114062) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 963856087935901724) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308953267) (lf 7084369465202851627036) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 131954818023496) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731804336) (lf 135251071254566) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 86321998758028) (lf 864786796906020910) (lf 86321998758028) (lf 86321998758028)) (node (lf 31339772813353) (lf 8265006123018195828766) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 882790749182656534) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 972874287541846052) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 9445705833427346587684) (lf 1335431)) (node (lf 1351843) (lf 1080962877555081268) (lf 1351843) (lf 1351843)) (node (lf 516139) (lf 1080950780444147742) (lf 516139) (lf 516139)) (node (lf 53332690018385) (lf 15838961772) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11342520455) (lf 3473729) (lf 11342520455) (lf 11342520455)) (node (lf 128104984289445) (lf 16107044931) (lf 128104984289445) (lf 128104984289445)) (node (lf 869299194305118384) (lf 963864886713696300) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 1044931879700856840) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 3309941) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 1008885489824694288) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 7896071254737473241142) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941677) (lf 135249863294996) (lf 1941677) (lf 1941677))) (node (node (lf 12282159251) (lf 963859941058854942) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573461) (lf 8265105201110486532124) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 15033417824) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 108864805060676) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 1153040263674855512) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 900825483422752832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548349) (lf 864783495888109608) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1071946881670430756) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 3020251147) (lf 6715326490739862650896) (lf 3020251147) (lf 3020251147)) (node (lf 11953940559313576148996) (lf 105564793733166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 78074720927756) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316510998665) (lf 98966985793588) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849705) (lf 7822176177757792567324) (lf 132503030849705) (lf 132503030849705)) (node (lf 15839297676) (lf 1008906380545622070) (lf 15839297676) (lf 15839297676)) (node (lf 16040911023) (lf 7231862349700968775702) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563860629) (lf 900812289283219496) (lf 14563860629) (lf 14563860629)) (node (lf 31339772698647) (lf 7379472335485979164702) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1098963530357309448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248919741) (lf 16375513168) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1153040260453302352) (lf 1543577607)) (node (lf 127005875364007) (lf 954873077803057219) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548445) (lf 7379481350381815316524) (lf 1548445) (lf 1548445)) (node (lf 1925351) (lf 1044953871208480856) (lf 1925351) (lf 1925351))) (node (node (lf 11610988683) (lf 3391835) (lf 11610988683) (lf 11610988683)) (node (lf 11068532857727317475340) (lf 7822194185559232315408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118210990497927) (lf 8855446057362144362542) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 140746884644876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 9664225296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 8264925057125391384604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716473473078722576) (lf 1008911878103760960) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107241) (lf 129753378816036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 954857689941966892) (lf 253979) (lf 253979)) (node (lf 100617327796375) (lf 7822230222052832739358) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 1044920335231418382) (lf 14564384969) (lf 14564384969)) (node (lf 70927023611969) (lf 135255903092846) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 1080981571400237142) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 9127460872) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750407) (lf 3228009) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 819734305474789392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852101) (lf 109963242962996) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 130851414065166) (lf 1941613) (lf 1941613))) (node (node (lf 12147925125) (lf 10940022812) (lf 12147925125) (lf 12147925125)) (node (lf 31339638579237) (lf 8264961085922410414108) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 117661971955796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 13288996934) (lf 7986896947) (lf 7986896947))) (node (node (lf 1302559) (lf 963865983540641827) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 7896107270340352737310) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1107970730551590934) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 7305739405685070168100) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc37451ad84321acc128480d8d7620328d5c521099d46a645d919b049d469e40891a5913222f48a346af895a1abc2cf84d6a3470c6487e51a192021b52481c90310cd218e1df838b10ba218a8cfc01100421a642c484ce85e70bcc173843ca33b435445a519b91ce21928ccc6670e8116ce33b86d48b5f16cc2d785fca32f1b548cad11d11f5449e25586850ae613022e2c4b50a32449a2e1c5c30bee17128c9c5d90ac617028c8c7810d3219ca8c7c5750981463634c85892251425625990949207226448186d0832f12b426b8197076e22e28c5d16b00c646264808095101f239c40743ef8d8601dc27343ed87da10c41f751878d1a1bb2887c217221d218e10c8862a30b08641e0827504a244c436b518390c22076491881ca30316dc273517f843209cc127917da2760252431c6a700d6094241ac219029a0efc128819910c60ede4888834830f08e40c383b3876e10ac1d9517b83be1eec30484750fa641f410251798c2e13642de50d38106434a8bbc6130c7145ce8b991751eba09e47cb517584fa09fc7a951739d0639e413d8e72a2e3087c027823ea2df119c3059102a2db1f8c31c4873923621ca8b5c6a50da945a615e830ca2cf1a7412351658b0e17f28b1c6f70e81458605f80f2a2bf0464016515d8e421522134c47f090209a28adc47d07cd456632a86570e81423618687bb2119455e44c8902845f085c01d82d9045d455605f81248f73185c2fe47b58f6a19843dc50a783ca429c2fe50c188f24302107c61b041d225e49e8427114a225a8a9c3d122a324dc444c92911110846240821083f7078c0fd514f8c2a18d2163c223058e00b2897c063225d45361e08250a29711e424f47ed900e1fb445984d4a293007c33951478d66135625684d4a28b0c743a05143895a01bc26b51418c261fa248ec911123944fe1b7843ca27b08843608672a277424c403513982ba16bc2b751378c26152a89ac5832251214e4299133925a2022898d09311f544be25684d5012644b6459892b100d44ae1628326919f24a446751298966148c893c04b099d449635a86e8a2471194244512191d618a288fc445091512fe25584be9d8700ec0218ec2a23b24ac459511b9ea23e141388f68a233085c11747558ab21d5288bc0830a954456255867b0a0212fa889c81710a9444630986348f071e0c2fe510f870e19f401f8230911719ec28286d490bb0ff442e892b1115443616280c30249442e3cf87c6a12f11fc84b5103a20618a2884c4c30a71441e3cd87970ce544163159103891a440647788f1114143160f2820ea1830b1419a832c89531f1c3e487810d2619ca150c21f00921a6c1d282a10489129e2548429094d1fc640487ef801e1fc43f750bb8c561f5478ed07b11d120be19a90ba901b08841ec829704cd022646c880c800f018c09780071f59021e33e822e800f04bc02f8f33025e018c02e80071dee43847de4007825e021c04480c700c2017402d800700023e0477b8f6f1c320c5c11086c721fa437c1328fbb07b20a1c3508f931eb219f486286d51f4223f43f8885304620df41c383891e3a3efc0aa80550b1e43040c447f98ff220ba87fc5850bf943f611086bb0526099287dc377087943e61b783e8911b43b444650f78966087c02b802ca1eb158c2fe50f1a1e21b52485c92b121543ce3fc891ea1e343b447e50ef91ce22ba876c92d10a5216e2cc85d28ffb1ff442d40c583d20312871c315062210f246cc91111b1410635086a320812016427862b100a23ca422d0e3108943ae390832ca1d31b1413350e7844209a2872c1230659438e49988e8830305d40c0802ca1c315147d642118c3607940918210a1bf08843638268902f248c40b50dd88a61292862c6a12189436e33d86810eb943660be8596a19b078c86650d7915a20b6488882ca1a3434438149079246241a86ac92d1151434e3638266a1a3241c49188aa91ab20ec475486f925e21ba469c8f111a91ffe3ff88d2a19f078c86050cd88a207ea865c33b0941432622790aea18f220c494883ca18b0024000867b097e1b54861c8a9125a23f2860c45f03f542fe19d90b8a17b24643ac4931858a0ca238ec2c50e3a08dc17e46f18caa1eca377c6ef0caa1bc248cc93112662452400c801123142ee227849ea173104424f5077881a41da85bc3f1216b10dc19850b381da07ea858c223044a10f2857c2c505fd42b622e871f0f9542ae4008823026542a644e883b925e20ea853c15d041d22064978880a14b12dc2fe50a38ac216a2850c36f213f0b1422a843ca13b115c0bd8490a13710240eb50998306076284bc1e5034a083a84ac699099d424e495885ca12303ec778508f927a1224451c805114523d63f688f50ca542363ea893910f3246c43c4875926621d2845c155005942260f28210a10f158c2ca508584720ad2841c1df08ce12341039081913641fe4998844a0fb24ec426c8f1109941ee4998930a0f3102c83bc44d093d41d622a82fca0e71234838c9311266226a837c1e301e241b622d81faa0d71194401c44503ba123406688a103e2200c420506983ba03340f88133104320ec4978820a0cf199c32b845f092207e43e5817b0f4107e60f1817d03f112460f181f8891f124420a848ea0cb0774300844503dd418e0ef860b08ce0812317c0b103b118b631785eb0c59) (ReplayFast.packedGroup 6 0x3d6c2798f56a2630ac4496892e813309ac03982ab052224bc2dd80990a163d72834c76706b5035606a802ca03b185484450118202460c127492f925e404427a9016a03722f4433824ea0133fe413a8fe8a00f1534785c31912671b041324925924a40442759008924b13fc2799006924720b4007486580ce1d2c49140999e16405c7f7901d00ce219404c490f8c364222432c6a700ce219445d890f202213d426a490fa12623ec430890f0d4e139c35f8925203524be28584f3202524b636384e692571ae4273492981fa1fba33ac6a509aa22e488e88d911f617548b585710cea133a492c74b060e48e20aed0a502b9099e1478266832f01b40cb49238d4e461248dc06122fd244627e918a91f3112c83448f18d4e44c235ec6bd243923be35591a891cf01ec92148e589f2482a471c6b52405238603591de91bf1a2c8e648dd89664642465c7672289021e10b808683df07740f7420383be080a103c1df040d08c610b823083e307740f841f383ba07ca0f6c1dd03d912ee25584ba897b12ac25e420583be0812129c21904a5093610c824c89af12b426b424f8432093a3e8c7bb0fa11f5e3dd87d68fa71eec3e947cf8f761f3a38ec3330e391f563dd87d4914b14148c7484f914a213a421c8a5108520964528824912723c4449415391e2054a44cc8f111dd1fee44c87fa903f226440f481191322042435c8e710d51fde47387f69177239c45d481991ce206245fc91b117d21a648d88689047246c41148839252220a448c92f11211fd649787f4912b24cc44a436d92220db2462c9111249230e49188ca90fb24b443e4815925a20523f5c92b0fd5194e47c86528beb23942fa48c191c217d244ac8dd0be9224e47185f49123237c2fa4533918a14ca43ec8c10a6521ae4618532884f225421348279126109a3fac891084d0db643e836c858721ac1614153904e054a007c7f5001d1fce3f9800e8fd71fac00747f78fee003a3fdc7fb001d474603491d0a35b01bc8d643ef896a0fba8e7c4fb239d09a61108268a2cf087c8b3422f8d0608ba89cc4b72271451e03791469d8700fc761510f84f6443a417c479105d41b60f1906c82bf079c0af42cf84460b3a132c22104c9098e110826283ef078c0fb41fd83c607f2123c21f048d091610f82448483087c1204243843e090a130c22104c1139e25a84e686f708941bd456f896e15ba11fc21f047d08360f2820c84270794109420b83ca082a1f2c07f07c916ee36185ba901b01fc40642e984460ba287ec07b21f9437e04190dea48f10dc21983e8a48b06740165243852204f4059522f8a0a48ba874c29521a50946353821921d20942920c07504420a4418b8264a47f1cec3b9523d82c2074a91dc7450d9d48e6396863f0da1463e020918ea14311f485048419082109c478889490cf226443351dd84ea477291bc3d5087948d6092835922aa0d84061876d060148ce30b854aa4631af43d8522f8082222c861918e90c709d443149278f5620de4938836a26309d404c90e9a2621b521f2c22107ca43a28cad1950da548b630b85c0a457186c2a442678442099c132922987aa438a1edc22107b515ee2bd922791d6233649788cca31f12ac33d918ea44b0a3c869522380c21b549049210a44342a4243520d895a48320aec7830bfa05742b7521f85ea0d8a90ed1990f61130625584c0a43719e436a5219843209428eec2190d4e4772174c6f905d1485e22c843ca35308648e8830723511fb635287eca42b04a404952138d4a1352869c22121a548460198094a41f046c016520d8b42135a869c3d921a5482e33c916aa3871a648e143db8d8a0f6a8abc81122ae1b4a904d1571021481e8998094a30302048c052058a8617f22ddc4b5010216ec273483580d620d2901c2ab23fd480615591b88017002c080464d8e5a19343d550bb8c1242ea8ffc7650dd524164968904a3fb1a142bc8790903724ac40d490f9246243a8d5c68f235547ee05a8100a357162c8d5488f9266223c21351bf8d7246fa8fcc14d0aea01040b751f78aee174a8fac2f3028518ce3098632a3e71e043d851e7a3ce47428f8c8d7012147be31e84d491af204444c88bd09a712b4269419b81f6066a459c8b31256235c2e951a580de46948d651ed8442434a8edc06f23b546968d28866a3d722bc3c848db829a15d40cc85d3106e226446d51e98d1a1d8c89244cf8966133a8f3c101103a22da8f2c68d23831adc37448a9915224b403791c0a38f14948e351e3808215d40a684c10332229c418c92b106147861e187aaa3bf190c31e91dd877e09428edc6af2336026610c8098a3b31bcc38251d78f0e1eca107c20f22a947560a68198a3031ae425a851b230143f618b90fca3a7198c332802ca337466c45d51bf8d1e46fa8e8c6ab09a90ba618982e901860b3a8e7c0630d5d4736149876b0dd10f8e1f083e30879472e28b86ea924f226449348f7925a23dc32950f38442099a457d0f3115d24864958920a3931ae428b91c78d1e1bb28e2d1330121470e2c783a70f41470645a9146a34f469c048514d8432018404cc6b12299025e04b8001013146fe28b86e687b70f6c13351bd895600dc26051ab896646aa8ddc6b3225d46e63b286eea36f20ec42351b5859a10f2899d133115146ce0fa8188a36300dc89351ab80aa46aa8d7c6bb0526)) (q (ReplayFast.packedGroup 6 0x17560339093223a47748a38f408ba701cc27480671eae3d4c8a38275223a23bc8ed88fb1ec23d944728b0b1ec505b67a7816d1dd9167603591dc82db01cc28e859d1eb6175403981c1038e3d740338219095613a47ac85d3018e3cb47028e011e3201044528575029a229c45687eb105a236405e816c8ba713a47968ec70ba63c622eac0730a323d522cec59d1eb9174e02080b715ed167649288f082db47e40b685d50ba6112430081f10c3e167444a8838924b09d47a948f1a02624944784af7895605342ba87eb114e12f2492c0730a32147405681c71eb613a44928f5891e301cc28e8f5b00e6019c28c901309d23d644788af71eba1a9c7fe88fb21263d4c8ee8f2c95ef02b42748f590376249656a8f551eba3d1478c48f180ce146427488f1200a408480786a71e7648bc49281bb1e5123c628c84e915ee23c41f683cb0b4630ca57bc6b100ce146428e84e903762bdc1e08f551e763d72809c0b100e5403626a874b23293ff636a86d70cf219ec3a58ffd2019402e47d9009a23a451a800c6a509aa19ec8cb4ffd9616402a7a3c67b0da93d164528575115a435446c88fd0baa156436b4f3b8cf609426b6c03d22292c2e3c0923090cb1a1426047f38fe6040240ec6a70d66404a36cc6b70dd901ce7768b0b10ca207436c804500e635b47a281cd1e7a3d5c0348f3b23163d4c7a783bf228e1acc45e88671ea2094c18391b91ec13cee79d92010a9935b60228d6d1e8a01d40598ee985223d426b6c1cd1dd13316228849097ff11ec1054b0b9dda01cc40e886516163d1436c4b0b9eb215348888ac716162ffc07d916b198a35b439d85591add3c9623f820a97ff45ac5ff4af79ffa3c94801922f20012196039881d00ee480c496892b07de1b647ac886515ee3d1609f8f5095ef01dc49683ef008a2bda783c73b0ddd20767ac8f0710393d0e3b186e69e7b0a6403a80b29e731adc8f94b1995f6064c58c4f079e721a3c783918f0a993ce68ef8f0780e63d6403b83ef125624b478381c923053c1e8c181cd231a46147834f17a0123fd2783c3b307da3cf479c8f17124a33aa36cc6d90a71207640e8f5709d63d5240ec077125646a23f9c81d0fe52afe14880751e1524be46188aa91e33d0c79e8f3f1e8e3ce433d806711e121964328f528db33bb44978abf0d1e405478381c9039a46347ac92390a9a238c0a386d89e0f2afc347892f1eb248e480a80730a9a238c0a38b0a957f24bc0398abf238e3c1a78bcf171e7a0e2c7a251c7839207348c6854d1e5a3d6491c86d90156026c0a38f0b230b3d7478c8f531ec6218c7a746d987662bb47a98f1907163d8a36bc6d90c7a1b5a783cabf1e0e071c7ac9239125e01cc58580ab0136051c2a691851e163d3a8c2cf57095a451c45a806704323c647638f2d029a00e405b87ee9e0f3d6491c8abf125e3c1c03a91850156401c0a3518580e62c2e585916b9eae3d6c2d08f2c9e0f2afc49780731dd33d3c7a98f071dd246947ab51318d2a14f2783c3bf1e592c262c79094957f24bc0398f5900ee0fbc49692030a9e186c58481cd24723c1c55f4fed9ae2064c6944b099eb201cc497807707de24b490184e70cca195402584cf0a7a3fb4584814715ef02cc7a7840922612afe1f68abf16162bdc58881930f523d1a7f6c04b099e2c241538fed1e9e44c67968f65079634a2584d239009612cc0e98175005a03141658b091e0f02ac78350b78ede1bba80ac07712553ffe35a854c925f3ffc03b809f125e153435a91c69fff24bc495868f0a9a1ad4373875f0a793fce471854c925f3d644978077226124be7ac9131125e01cc7ac83ef125a3c1c0e691829fdb101c38a871f06b63c9e23e90b69e1b10dc1f84f0787da3d4c7a78925186e3ba613a8f5c925f3d6449784d122612b1e30d820c925f3d644979131125a0ac40e6916a925f02ac0398f59054e0a4449783ef158e0fb47868ee91e0e0f2c91c8afc925f3d0449790131ffe3fb40e4918d1e4e218c80a4ac79eb248e4025807309ce0fbc90186650caa133c2a785f705220a9c055804b0966461401680c505962c2255fc3ed158e2afc56587a9200a24947f95185854e0a44055817502be10c421b833116130fb47a98f4f124a2b9c1838f60924b0efc1e08f46813347bc25f4073924a01cc8c2892b0132011c022804b16123d62492c073230a24ac04c804b1eb2070c4924b098386028c58492399dda04ac7634b09961645fc8888593161a2c242e58f5aa30b01cc91c81c1038646147a95239814e026290ed0c3241719ec36952038d7e139a7ffd00309ea3ffa8efd1311eb14736309854ea3533d742808f54813302640e08f52a3073d742858f5a8207093c8c18102a2d73fdc2858ff899f30f947a7409980e63d6404c81c303764614495854d22d645fc67c918f91c63d4267ccf191eb60fcc347868d1eaa164c1d98f630aea0e2c67c51859eb63d647ae91850a9a463c8c8cf0b1ea1463e2858f4f04ea311a8c2cf5d0a16461204cc09923170aac7a8501b8aea12f233ad01b228d02660e180991eb2462c13581bb01563d6c7768f5d1eae3c6403486a5245e13547aa911d0cea23ec36b8559161d462e039918589ce16ec49686bf10cb3bb47ae8f4f1eca21947b04099838602628bfc5f70a9544c67ae84f51ead02661f980731eb20264898892b22d7) (q (ReplayFast.packedGroup 6 0x4b6a06bc0e101ad4bc61fd8488a5df1c943ea40d781ae00b2976c10901894bae07492e98e3e14f2973c695099d4b963d1818b07d94b8e12d83e6a0db45443e94889a0da124402680db02e200b2424c88910914b863608262a5bf41ec3ea52dd8ace057a468c84311a14b6e3f192c4a5b31f8c31d52d78822027c0eb52d5a19e0bd43e452d384664b443de82fca5a308cc1d752b7889e0cd495b52cf8ac616fa072c0e5219d0f3e12583cea59b177488852cb83060ec2964c5e322214b1e03d802ca58b1c5c3e450bda17a1f52961c615212d209e1b3824b104e21e418552c188a64ae2958c48125614afe23a87d320fa081a95ec7830f414aee3d48d949127224c49d52b986824ade23c84a4a56b1ea43e952b382d607ca958c11120394abe2088351094d234e469893aa55b1a6c12052ab80a608fa954c18b254f1e8c1f552a584aa0c9a951c69104814a8623b840709454a7e411884a89af018427d86b3012a44b426b529d8092090a94dc1ad202b147c80a51cb8d1e472a94cc73107120ff294bd25310a6025a845c0792115485e3d0836f242d0c9603d8324a43319f401a8809100e43b4849808704623d5c22382bd2431001e04a8007012d486635380611eae48641b3846b061a21e44135295a40e449a432c57910c94a4e093912e926701ec499487f90fe0e4a948c80f120246ce35386d481ab01348d9818921620352947c0330a0e47ba494c04f0485093644d848c832b201c41890931012086492883bf029a1924126892903294a3624b843ca4e71a74939526f80a649ba945c61921114a260088244a50f1e141bd5285809a12cc2c7802d01ba06228d9c04d2365476e34e805723b54a0e029869b07560912940c033122149fe23b9076a4fb1bec167527b806e025293cc5fd02b215ba333c6670cae1e8290ac03100ba485293bc5b70a2a24b293ac29b074a0912939c057099d49c601886a1025e455e3a59157012516c62d885ad0bf940868108230a343203c8d0500d8d424032584c0551611477614691dca4df0a8c34883a387460912398c38924dd1cbe34686e68c8b1cbc3228730a4df1a1c118526d8d1212fa355c6ab006204bc897526b8d721baa446c36f07d50ff644683fca04340840b752698d1e14843764c2f87da0efc61752678d72145c8c352658106099a931c6ad00c204b41838093227744ec12752618d72146c376525f80fe477292ed25b04ce19541228243072e0b94871843d07ae098292dc2ed074208fa92cc6c704c9495e172843ca4ab01748e8912d0121477e1d091de9027204c069525380820e1c118525180d60efc90c48c1919e2302927c69b0489460e8c188fca49b0dbc23e83eaa497195412152498d22147c921c6b90dd948e6074853aa10f060c843522f8342057a152c2a5009201d48ee521d8d22090a906c5630f714806021868923de0e1c45887fd046147be2ba84c0a017402c36951df85ee08fa7a1c6b51e85477635d869123b743cc13282452142090a8e3c44f093e10cc17f51b9912e1f428d4c69d0485467655f854ca32f0bbc1215195918a16844595191809208fa8c7c6a72317443c33e90f092470104255814d124647e28c2c6170a9d460e8768230a2d701dc28f80b2a04320b442b501b8096149405950138da623f4807d0d5097d401e33e86d49ffb22ec4808f638d4e3d1a7abc6a704ee093a7aac61d0fd13d16030827724213d0658d8b1d1e7f172c58a4f2d8e321dca192c3250d82439a499c32512653ca690e8d6c832b05340ca48c580da48323d5c77b224e1eac46288ac9e33101c24f4005800a3bb2774c6f911fd026601e80989c0321cc4134c338c52224447540998aba232446390d5223a0262585c36f075924be1668672916f0cb421b82cb005a057c14cc5f70a9d05b62fc854a80e746748e84005853200140348f5902da01cc03a84e91eb6149c2918f5d1eaa1a94800867b09aa09ac88e8f5111f63c2c49786ce85330014268816d116e0a6403a90071ea10a6614c8f5c916f17240028f5909a205b403984e90d9614a480986a500d2135488e88fb0c3e22dc91c85351ebd22de352806909aa447447d861f116e230c585874b0d9e157c33c86231ec63d7c3de8f66961701d48c88f6091ff0304167400580e600147ab851d1eb500160b6807500e613a47ac8ee91ea23d5c785851f0a3247b47b08f5d1eaa0ee4350874b0cf61b3c47e88ff21aa230c4528f1903763cb4032855b0cf623f447d90d51062445425d80050b96066257bd0c30d9d24be3a58f60917311ec25242538d6a1a2c3af86e8833724bc2ae4197829a065a0b6ceed1e9e05b40cd82528ba71d94892419b80e6174c274851f0a4e02b40cd8f5a903b0c0c1ae419ba28e22f443388b9076e22d486a86b300ce20744928f19038e06ec7a98f2d22d60efc0cd4925916a43542ea481d903a06ec79685a11635207678c85d58082406a2e9c5251ea9094e039816d0a3e3d5a0b6ceed04a605b403985d30a523d3c2748f57039a070c7ae9147117a219c40e8f5300ce17548ee8f3e91e312743b3836091df12741b145d58cf609d436a88fb038617522e9c5231eb5094e7768f4f02da094c03981c1038e019c2e484e91eae3c648b58f2d228e22e41db91d507720f2c3da8f6484a7174c7ae419b8336094a30fc6770e9e1b3a2e9c16d0ba5) (ReplayFast.packedGroup 6 0x1f1c477c76d11dd445e13585f91c864fa49ff85f9222e390a46fc1e303d2237a9e8c26b28260044a0584f90bf24f44721808300f6152a9e8c26b0d1649849e84e3f9c8a09bc71f541389f209ac21794132832502c178804f274e1c543e3849d283b0d6c08a8142a833504c13585f92832506e93093cea83309ac27c8e43282b3c2c2fc93e90a9d504e27c868b0d2e5052721ce43282636eaa0ad4191b5922be45791fc9bb3377c13e8dd89beb37ec13e8df4a82313e46d64e419c1e09fc70e4e37a822505271ace3704f209cc71a4e379c8209bc71b54199c0609f470e4e499c9209f471b53c984fe4f22721d4191c8609bc71e541984ee09f471a54159c9209dc72054139b6209c46d7541184fe09cc72153d384f609fc6d753c99b7609e471e4e17835a074a375c76b0d761baa6f9c1e903ca0c5c09248df85ea03ca46dc69705f2090a357c6bb11bd13e646d84f91c0e1aec46f8e0a89f313e4707826b04da1aba6f2cde504f609d471a4de59c6e09c472048db89f209ac7078e1d04f61abe70194111c1513e613585f90bf6071c0e681c128264f2411083db278e17049e988db125a13e46f98e171c3637947098e2b00da1aba46dc221278e07040e681c703ce07a427480a923a600b487984b5077237cc70b8de500da384c70d85a111b54f4e0e685f9038217ec1ed85c1202a4f3a9e4c1c1039a09ac2fc85fb27a65054345851f279240529e9d3d32829505e09e8e0aa82709ac038807500ee504ca0ac26b1c165034a088e02a82717e41298550a8230124a05540f808a14e2935c76b0d1649aaa06ce0704e23872a05c2f1264d50268999210a4eb1a6c93a5407914e0c0ca0353bf8b1e4efa810c687071a4082a03d093049d214e429910ea80b013407954038b121e82a00c1e703d20884041802ca7ff3c2c2a753fd8bf207a40f28125063e15229fdc1e303d203cc0288536a7f309fc04b53e9862e01ec78593e8a7ef09bc04953f587b209829f9c3070d5a40429f8c611040d4fbe70382771c394fb636184e6a7d719dc13b86d2a7d317e492c8548a7cf2c749f2cb250fbe2c129f1d08109154f8628485111c9d49660419258a7bf227424353dd8a1e19f413e9270a7b721cc44f53d98bf2153a355c4f70d551bae34586ea9cb3168426b44f989f24f6427785051cb113e67268e5109f2393a9ecce5b09da397a9ebc4b50a914f563b486e8a78f079c0f484b3009600b26e4c1e703d2372487b93c6a7a709ac9e8c5f9279f094c2a453cd8d761ba29e5ce531bda392c43293a71cd137b671f8e4b24de37b225ed0d50fde059425e53c98db217029e3c031006e372a14bc6bb052d1abe2ba86ae9bd321948d88de8852f0a5c3745113a226034a6e4c035006237229cbc053272d254e13586e892a3254c2e58950a78b36dc2778db4a787202404753c18bb2139a9dfc3ab031144f637b913ca77b09cc04a51d383ce07a48e953bb8e8a1b429dbd3b7045d4ee60cd84bea76f21644078006a76b12fc89980929c7738ec02b804b1b5d38ee6da80491c754ece3059376a76316641dc805f23a94ebe35d8264a75b16d41f553ab88ce122a9d4c5190a2e0aca885c6a5225d22ce22c910a8d5f167c45986aea3b71b1c04191daa74f0e9412053a584aa102415b53a38ba22c3a9d0c22304420c9a9cfd0cf009a4d1a0dac1b1036a00b29cec7152737130c29b53998c121eec0ee860111214e5e1d59360a72b0b2c196470b8e221c2c33953938f321e74339539188fe18640db90c4a71f198432a87a0a71b18049b7538b88fe0694105420d8c32069c10653898c32069c862538788fe06cc1055385a6f614da9c1c45f0e2a1f2c87f853691ab18049b788d50c514e06300936f11aa18aa9bfc62d0266209641288f2a6fb023409b537b8d322c24267937981da07f29bbc20705c7211431442df85c6106416f5369867e4da29bac5d926a14dce83d907f08ea4cbc103872101ea15429b8c6170aa145ee3d1818b22f54dbe22580cd03e14db6304860b17f54dae23d87e8a0ab140c2808ebc9d5b413c756850f20a94da612a832aa6cf0cf40a4536588be1f1a9b1c0ab06aa052a9b0c69b048d4d7e204825b055d0cbe30b84e30aa10cae197843306554d760be81f6a6b705c40af532988ae4ca29acc0c702854d5e38a8536a6ab09541f653538f0615ba9a8c17d0b254d3e9238328a69b1f648bb534b8356075a9a4c0e7219d4d1e22f8490a68b1b1413153438ad6057a85fc479217d4d06271854aa67f114c3e4533d8676127a99dc44d081a128a99cc07b04c14cde15e824b06154cd68f6854ca66716ec49683e8a6631c94997c4750c221f52996c407265711e41a0849ea65305ec0fe53278d2e090a984c479261146663309198a64b1f9c8bb50eb81ea43aa991c88f10da0b72990d31b06194c7e223836707ee08a41c7887105c54c7634b8240a637213443d5319884a0e4298bc25506514c5622884a2a6271f941a984a6a6230904987c69b0d2e1f2a986c0e721994c2e19d84a4a6130d0483b5307857a0b82982c45f0f914c0e22f81f890e3220c43852fd90de220497e530182c215f297fc4e50a994bf6170842507254bee3f191768e2709748ad470d8e261c3433952f98146052a97bc4690fa54bd61fd91229e3311dc78c52f387ce0fa40d686bca5b7101424f40e188ba)))) (q (q (ReplayFast.packedGroup 6 0x3cee16282fc8e7313642e147358e6a1ce4339419580d60652794c50f24e1026627580989e4b0a2492e4e6b8f7642ea46cc6b311b139a603393f29ccb1a9c9f54e6383c617f2730c1e32705397e03093bc9cbb00ec9db4e5b8d8e499272bc06923cd395627a900c851b0a3492f48db8a023ca2282c50511b5394e27790009bef11cc9774db58c0e36d24a9c6a112a5237e6fb88de915b1a1c4564e51813e4d7a727c56326e922be45793c49c9b184495f4e4b88ba4b52003c031000d392622a92d09c8b14447a24e43807649b20f0c04123dd054e0f0815286db08741b642c384360b0a43ec4af10f914ce257853290d712bc4354de98c2237a26f0c46f1bc138fe021926c8dd70a4c3754e3d8d364e9a71dc6b9239538de28391b090cb01044324e35809e477a6ffc29b24b537f604092769bf711ec80e4df983c642ca1cfc45103f1084e30d821285f31a5c17c4157873e055a6fbc4b5280137d602b91a8925b020c4964df380ae459a6f8c1e308be1f2c38d870f0bfa15a43394ded88ea41fc83d8dec9bdf11ec9c44ded8c2237a410287a3031617026f5d31905b518de30a85e30c6d37a623a87d29bcf11640c1879f0761378e12a915a9bc3183495a4ddf82c207b26eec443090d376e301936e9bab184483f907b040a0f0c3e942138902048c1094dd38fbe18243144dd1a26214e2444c45b1111373e47486289b9b039c9ae4dcb8c0e180431441b7836e3c921e3d07b0faa1f442f983c7111d37161fc848e826b081c94f81349b87115c0fc4dc18c161eec3ed862b217623a4390907f218203d41034dbf8fca43726dec61b1b77044c8444db98c5236de78e87d29b6b172c8514db388fa4a926d8c1a508fe0f9a6d7c437085608cc17e4dab86520cb405f92c695132a242a74da980aa45949734da78e3e1f226d2c7190a792a268aa807d0a9129ae03a82910165278e024829d28150be602782f9048d267601a867d1221055e0ab928692ef01847ab49538cee48ea491d0150c2e1a3c87a85c491bf1a3c28b8083099e483449548db84ea3cea46cc8c5233649422fdc1e703d217ea457c4fd0a123932456c38d046109461df825090b7104415747cd8166073415847aba1aa445233ac06f0ce9008601091488ceb1acc33a478d8d124a5a3bdc68924a51a8e4288831033117ee10f804f00590f7629a8e1e87b719ec25f40898112382a129c04f11b5080634593d48113387c04482530bf20f6c35c915d04010f6e3b5868b12a5094e3b5868b04d64702100c26b04a60f6c100868b222e09ac7228e3f1cc239ac137827328160bc41ec8e4b1bda00bc1208e53274e0df42838e69115e4f2a1edc26b0d161dac9e642018ed61a2c13593cd09f208046d58db1222e36e43b5868b04d617e421a84390bf647042e083f11b820f2c2d18d36840313e41358201037a38d4029940a840313e488b8db904d610bc21c85fb1b5208041ec8daf07b60ed46df85950aee0e3468243db84d617e493393ce87b3015ca05420189f236a488b8db90ed617ec2c98db50aea080427c8db90d1609ac2fc85fb2382370437482530d7236f46db85bd0f7a167c6e187cd1b01080610084f9222e36e46d4857500821dac345826b1b7e1a1489388ad123a47046e0877b0f19080627c91171b7209ac27484ed24d636da044ce1f222e13e413581e703ca36cc46f82270d2e502c1788053274e0044017824106fa02249f78e3b1b7636e46d48dbf0cf614148f78575115a20b446c891d23f247f46d5877b1b820f7442d81b88113387c46f869704d60bc4120837d1b664e9c88b940b00ae014c2cb802f0022013c11384f90bf217ec1ec93e907b6170453586a30112377c6ee8dd51bc2376c9f0820123611a8e6fd8df71bc637e46ff8dfd0cf64a3c2ba877b23d5022602e80891cbe393c6e68e6327c204a48e28de8811302242d18e651cae37c433d928f0403435c8fc408983b6078c0f28089043608744f18977133a2a2422582010f764c8a044c6a31be202246e946a380ba165c0f289231bd637bc6f38dc527c21a8c8d885730f5612ac05b88b1180e06343fd49238112373c6e88dcb27c246c4457c77b115d022602e8129016e248c7288e5527c247dc044809094d717e42fd85c1005e38ec6dc8da91b4a36ac6d38dc1095647e42ba814d016e01942d1882914d61faa46fc8df2821376603d8df291bf13e47218e371c92004403d8dd91bea049c09488df1b9d37d613591171b6613e472183d91bea38dc72f8e490106396c2d084fb1c7a00d402f91f09c9309ac88b8db309f2390c1ec8df51c6e38f401a8e5f00be17e42fd83db1cca17047248e5d100e024427484fb125a396a72ec5a300be09ac88e881b1062473c72d925923da0c0c18b83b91bb2002e00581989c9313e47218e37024e37cc6ec812d1cb90f660f385f90bf6079403f83e507b2434c2de81b89c6f09f47014db389f238dc6d993c91c9136ce6d993d31b7538de27c826b281638dc13580112829445e13591172816013c02b85389c6f38dc6dd8db104ea36ca88bd11709f209ac2fc8e3527d24ffc6d993d327a236ea9ffc26b09f2445c71a93e90bf24ffc9e88e48a7ff09ac27c91171c6a4fa42fc93c927a31bac28d854a9c6b38d46d78db104da36ca88bc4f904d617e49e893ff222e1a2ca0d53ff84d610bc34b82f1274e) (ReplayFast.packedGroup 6 0x34ec5f58d3f28bb11c49f4545ba8b609e41398f4ea8b739d41368e72a8b3516413a82731d0551667b9827f1ce946e623583c1060a46e2a2ac36f287b0694a1e8db0a897186c862944b2111510613d8f4ea87b0fac362826500f6082a6eccdd91bad3b9e03d807f1dcd50de02282faa8631e8c3eb53b781f647dc39293b7109541f61628327126203d4390907d27e150a619683270d82506e03a90f2a8230d1c25353e98e4a47dc83ed07d265d4f2e0d992e2a70712e42be534586ca0ed2990c60d1bed410619c82c509024102953d2e121be4ce49b850e581e214f2859d17f0b7d40e69a290df04c201fc2e1463f82c218fa0cbd09d032d4036439884a9f0f0cc4143832c98cb062c1024c098e4a4c8239cc89b091d0c3e67091f71831065e22c8d9f032e1f64a0c8f2a832f065c6cf830f07e6103c0938739173f1fa48d4473988d2506c44e883b08b21c543e5879f1f0d0c3e6cf819720721ce46968469024e3cac246889b20fe41ec1878b9f16fe0dbc23e92b527d22ce25cfd07b20fe37845cf93cb0c2e2ce43088dd51bd208149b98e0f1ef6062c1e585b106c6075c1488f6a861f367c81c8f2b1b3e065c696903908d2123444e883b0fd222cca1b830e8e7334b42348f2b091a1ce444d889d06de41fc83d8875107621bc8068c0916be2d448fb8725057a2ce418582491b6130261b78de718ca47dc3928c090fa2069423f92a68e7334b423487bb091a226c44e8875201a1ce45af8b5116fe1c9415e83c6a073065c81c8d9ea0831cec87250399a5a116423494190e2a1f2c3ec879f091a227441d8f86a0671e8c6f44f87a8622e9a771c7d9283130265e28ddb18111ce6234848d113a21bc41d8739113534b6222844316a11ce6a148c648e13047c84447078f46062c39c419788b250f438b819708b2369c856879f07e61f64247889d1076510429e80c71dc5156e3909410832f367c0cb818302c211642348da70fb25104246889d1076156a31fc0c703d9156e5d38d850c0607ba0cbc459032e0dbc1d68de7287a1c5c3a182d10a7a0bbc29b8f871f0249cc274855b11922414384863f0e0d065e22c9457032e0b1422c8d2d04660ccc38f82fc9a5b065c96890b30fd23e720cbc459032e08cc1d68d2d287d3cae3ee8d9a9a5b1c5c9c1419788b2515ca2a92d11b3e049c247889d107640e40cb8b7f088a07c430190ad0f3e34b20cbd2d1091e226c83f846919c247dc968848f113a20eca20819707661e7c771cba7061f504c6c24197844e4b44247889b20f6378444f886918aa092c14182810d960234187812d1dc60bbc795902323da4b849a2826100fe40cc82081971e950c3e234889b18aa092c38b88750a7a0c3c17787211e59515622c945528af1f646d35455a5a2049ca2a90398fd20d8481c54558e2e465aa29c617125951460c183b2a89f20e46ed544d8f461c843eb544b833a047a97fc73f005a483c97f5449891a110c65154478f964e4ca22c2cd0df9510e26c852aa88311145d3543f88b250f63f48da6a87742949c95439819a3b2aa1bc0cd194550d611c83aca85b08e41d9500d90de20ec22c8ca1174a50b4066879f03064032a19c6ff0f9150c6651942f9bb63612a16cca11bb6360aa14c1dd1946376c9b782bd1b0a17b4a144c6588b231940668ddb03da333c0b0879f201b1f2c1d986ff201950a6a14888ea8571e7c8cd542986ca379aa13c2bb0611509607d9082a8470bf41d287caa84305fc1d6541f88b25062a0dc4871bba11145a854198e2a1f22a0ac79f0f95504e30181f0a82303d42a7540180e201e40e853ff859610f29fdc4d90a994fce2a691ed06614fbe6f493eba0fa08129f4c611255337a49548204a7ab186c39d93d4a7c3089c1d953d58246153a9e9c22507894f4619c93c8a79f0fe451950eba65e43ac9f853cb834e084a9e4ce0b21414f16164843c8407077c83f88750406223a8fbc61123ed0f1e1e3830aa48b068c92253bd80e202ca9dbc879061d4a5e94b8cdea74f03c40fe50aba156212a8afc19d25b9047e08f915ea7070d246d7537586ca223a9afc471040d483e090920ea4e3177c0eb411d823a49c29aecf112672408a9a8c0fb08e2452298ccef326723daa977c24b1ed54b56439883ea5a331541fc8d3ca58f01fc1324f578dca3d5a95fd0a909194ad60d28212a103420424651678dca0cfc8b352a5876637d42cb529fa102081a0dac1b521894a5e07d8c16a4ef10dc216843b125d49c608b802ca4db05cc016478986e61e22933c3af07622a3e0298242951b2a345478672878b0dc4016420386120f141015265a7f614f292fceef1dda09c477d492fa16224bc21e525d88ce118c5f5525b809e487292bd0a9091d494e1258f68a4773b2c7c0812b1de147f60978ecaa3f30dcc21e51f781f6081a8f7c193040547ae67080fb1831428e85183b4a3cf241c42a51df887a42c41648672a39f420424351cb88aa0e5c92b51c580ea09828d8c35f1f1d46a61b18f8ea337130c2f28596a32f031c29e50d98bca130c86c516784aa02c415b51658aca16428aec5e526a145263078206a263119c1035117861a03d484450f586663e3a86ec8a30919435e23f843ca1a70b2437e50c1809e465a85dc1930c1e0812859c3391ef5428e21b8300a01b089c16f50018e661cdc3394f57869202c47a2c2330571)) (q (ReplayFast.packedGroup 6 0x65a3c7d4691f2d065e3c78403024e376498384590f1e0dbc23e9435280a42fc6f19421032e06a40cf8a4d1496534c0168dc727fd50160938dd9260e11643c7836f08fa50d4a1192a1280a541aa11cdd92846049c1b1819729a63b2aa1ad51301e650d40f4950aaa27013c02683aca8474c1c3ca94228f1f4c1c108878eaa2334f4a87cd9f2a1b1ea46c854d3990203345c554b9825a39daa27c7e9295a3e729f9d4b9113536fe295853109b61ba23cac479068636fa3c7d3f3284519063ca86410f1d4fce22c93071bb211e420690bf20ee54343e5950708720dc49f98183241a0ecca058049002206e40e753f39a7a4c1c23c933b0fb210349f9909d1bb2328c60c8d9f29a653345d38d85289e3b32a86d30708f24cec9f994058f7a14f29f9d423213a11649838dd9024e103485f93f303d210e4a0253f3a60e11e42068459217e049c84e8dd92a160dc4a8693f3002205fc02281d9039e16bc0dc550d824e37649838459213a11e420690bf2a160dcc85894ff2a1a1f2c38d94d6aa1b376409394ff260e1e74a6b53f3824e37649838459213a11e420690bf2a160dcc21b90b101e6006c8b0833121e619549f9550ba7fe5012a84c44305b9541e22c92670f95541602a83acaa07116400c93930762014c1d75405a80a24a2a80c5650bf953fe013801901e550d6a1a80f303d210f2a10c239284153f60d98838a9f7184423a8204a82b1164a0a54f981ea51e2a27cdd5289d53de23a8dd4a9eb011453553f188ea4fc29f9d16101e64fcc01394d6a9e71b6c26d852ca9e3537402483aca9df1cec2a74e9b84ea3a6aa76d1f90ce553ae16580dd018953a6348868d0765539e26c90b38c2e42caa72c72101ea0caa99ad3350655538e26185928f6f1b143db54e185960312a6fc22304420ca2a6ad20f29a90f3642483cca9bb0eb4a5e8242a9b7511433954d98f521f5aa6bc73d0e7e19ca0d9d07b03661c8499741b38f7611b40ef907f20f64fc41e480f5111e0aec19641af836606bc01654d586564e5412e802c879311bc3088de907920812a69cd9f08de34f2a1ac437059603cc0269434a9a33a0c73a82711ce5533e38a853ca4fb0e9c9f040c3818649f2a66cca3019a2e9aa65c7210a9d1dde3728776a99320ec9b75307a60e1034a115307a13a4c1aa63c56b0bf91c2630d90a50e115316221848ca9330af474a9499183124a6a5e89290759530e07a94c18e424612a5fc4971de10c3e1878d9ea553184423a907f20f64aa2a5ec3ad0d360ec2a4ac54f0e6652529e5c47f2795435e1b790d6a93303ec6cf94ab263647da604c0fb181247daa4bc84d084d499e1d7869724cd3ba6774843ca22f21e488b5307a60e2e9aa17c46909194f8638a87caa60f077422c942f19c2525c22580cd057a4f84a4c836506de527c44785ed26de20fc439930729771bfc3e554b9a0f637a2a5bd2d505c152d612483e8878f11cc43a83c6a85b05fca1653e1889620e443681ed27c20b6aa4cc44b075e0ec41138161293152ce15e82daa93352640f653e182c24f82a58c53d0a6e01448b054af9f1e52b6a488d5ca94b1fa43e4542fa85e508aa4dd15500224582a17d42f174d057626c815ca85f526c3cf844d1bb23384a528ca324a650bc15e883910ea52ae6cf8d9b295311cc392830ca94f11ec84454a588f6243aa2fd45f05b5528e92c854ca943186c2a7549f88d611cc69f549d8c36425a487c0f5121d526ea4b8ce10f3e113474a925318322e9c07d82bd08960334a4d8d9d1b0e180c6ed88f9107220fc43a8873061a1d24170549ba3ee211c41d942e8fe31fc404a5499a5aa0b6aa4bcdd919453a6613d90249d2b11c42398c1a9d173a54745827b1d3152562a787370ce61c2ca49c6990a6d5166a2c8e791ed609dc7cb4e4b9c963e3aa48cf2b1b3d523e854848aa91b0b1419982fca9171bf49c95413888a504aa44d347074e1f2aa43c1a3158d520e86782f50f9551a61388f6aa8bf089ca34542780e201d41934dd99bb2508e0cb8d5ca76f06a4389439d886e0e7417e4dd988aa37641a3840b093e102c1a38455086210cc96984a6a0531154a114dd9881a3762750cea1205209bc7fd4dd9905e3762970c47b094539c636087409bb311546ec847b093e0d3462a8e7128aa34f2738d38919c2092c6cd83b90f6a367c6c887250f523ddc9708fde9bb339c41a693b7290e1f6424b945f1bb230629e2c6c1278a1d026eccd9f06de1f6422a812708ea520c1248ce101f647dc6ec884b087a21e4a135487a76e11549508d3ca76f4edc60c5485a5c23e629dbcc551b3e39c41a693b69ce339c460c54818fca129a738ce71290249fc25387d928bd520e308847506de0fa4a3a93ef8f46062c9f7548188aa494e3f294189ce331541dc92530492098c99c91c50d7639c407d8ce0a76f11b46cd8ce104964edaa3fcba50e4a2d7aa3ec73b065551ee08f8ac6a8f3136c2a6470d8e1a51de37e8672a4a731549298ce0a7d711d430893eb265d41f623a907ca8eb0dbc1f354739ed23bc41838f88a6bb0794107820a9e27047c1054e719ce24d7413f8f12a8e31b74339510da21a455417f51b9877646e2a37c4d928db185c2a44e419c8236b2a35c07b04c951a60b083aca8cf01c405980130249517ea2f8cb2a8cb15bc2fe546387963daaa30c60f08ea37840c993eaa8bf) (q (ReplayFast.packedGroup 6 0x117ca5a4a07940e0af46514d11832e344469d83670f76065c6508cdf252e344460b8447057a3a549f881df292d3ba61878d5d260a4d9422f81e308f64b848679347094a10140ab833b068e3ba26f1c47d04aa11d43088de327de0fa2a5ac477080a128a853c84710961fd443c8365296a0c226fcc61b03c642c46fc90a70e111c7611a871caa1b0fd48e754db88ba10f2a6cc255081236c2a38c6990f414c2e11b82b0a0fb1b84a38439388920e4ca024da7804a007c092471d81de0bea187c30f1b3d0de622e871f1f2e42b2187cc551b4e0c3c0cb83790e3a515c83e91171aba344c23484410916226c44e883b174e0ccc1629405183217ec21a930aa0fb41f460c51179aba549c69e50eb86ee0fa283ec33304aa11f483e49318666095423e8930a173543469e471d8422369a1bccda7061e42e4227890f0fb211e41bc45fba0fe41ec875437986660b1438e871f215e523407780df183241f412b8259152e087c2fd802d087a0de4a6b94da9b4f367c5d38ce1222e0c3c0cb8e9529b254ac689844923ee41fc44d845d1b4e1f642468d5caa5754aca96c7170fca4cfaa95ce9508ba369c3ec93e91b35536688b8c18a5b711dc96d533d8f160e528f5c60d29b1445e99e830f222e367c0f281971aba344c65994570882123444d889d10762e9c83d940523d5515e22e9456a3d734f46c28de123d5445e670933d28921f6488b8d5d061e065c689847f03ca11748588ba70882123444e883b280a11fc0d78d84aa5313642975449861e4f2e22e8da6a78b087c11082b0a34b11fc1dc81e50e4a3f8430d90c5211215147db8fc30aae46947bc83df27894cf662a90b9861e3c4e1a3844f21710e4e0b58392835f079430d85fd214a42b438f85670b0a14fc07780df035e3c4a85cc47b217130261ba83ea8d371c543e1430f99462e9c62a869b267a0c3c9e58c092891549e1fa8d12a893112c3ec8d5d24ba123444d889d20fe20ec6ed87e9067e382ca9394491836361c85d920d1b25549ea248d3eaa4b118c2348d3ea797112c34d87d9267a0c3c6049525067e4f2c204847d1832367c233946904994f2e19f847d04aa2fdc9e58d5f1c9a4fc43d1884d12764cbc39083290812491aa92c69b267a1fa2a91c19717c634447908d14a93f41fc83d93f1265e03d4a4f55218162075234dcc550d362e9aa8fc7a31e4d52be27d86b312351a6e99e830f0d36513ca57469b8d364cf41878c09067e52b47188d9f289335742349449113a20ec6ed930aa8fb0c642a753cb81ea51f234dc30f0d364f2ca27c71528454f2e99e94af0d371a6c6cf50838c1e364a34dcc09061e0cfc12a844b267a065c34d8cf317c63444790c4690c221f74841848d01ea226c83f907b040a37a4997818b0f461c84793469ba67a049c604830f067e11f412a80cd032e52b476f8409289e3064790838b070e3f9434d8f669e4311d476f87bb089607740f68f2110724f2c026907b05764584997949f8e420cc299ecc55061e104499e469b8d36013c123533d88f2114c99e530b983234f46c2946123d748346c84cc78dfe4cfa604c211061d243e23c930a861f328c1878ce087031fa47c7430f974e243c18781971812344c88b82bd0702527c6af884723ed302688b819717c60e045fb430f88a6494c487830f16722d7c5d282bd140e2ea2187c90f032e0c3c5f18d11195e0af468a8a0788e23022187c30f19be243c5e98ce323d6033423a8611140e28142258207108e212c41d88231bb607b40988133199e05840428557198e130c2f294e3233614dc29585310aca1e6c38786b90ce50c3e15e890f1d2a527c423830e921f243c65155198e2a52c2487cba719c24d7448791171aba0e0615e949f113a033422581dd090e0e049e587bb1b3d52ae3ec87c2a93f033441d951f0bda4dba1c0c0cd089607749b781ed0bda0e02700c42921110e061c383811c020b6a9e5c4472a31445e23284731abd243e4878ca29a131e049c787b2921f114c9298ba708f6065c0668d091856309c62b8c53057a1eec23987252a3e21dc4874d099a12445c659d49f196611bc6715117a22e4d72487c90f06194d760cb8d12a22f3384066847b121e367c15e87bb2a3e21dca554d099a1233842398d9e9a1311ec0cb95210fb24e449ae8d111a2a32bc6848725057a4c8449c861b222d4d76670840508f6367c15e80cd0896077409387bb2a3e24d49ae936f0bd637dc6cd535d907220fc447887306ca545c9e58ecd034a4d72a90c47b080a114c251551f8896077441d886f0fea07b4a8ec38305b54d3e23a8611067611e412a84052a3a4d3c42687d912761284215842d07d25134194534f88fa095419d84052a3a213449d8de9265e1e8c390934eaa3b101419d84750c224fc410280f50316546e6d984371bc50c8e1ba8de281870c8c0615519907220fc44788732a2f10941bf82daa2a711bc3d491531bc154560b181670ff5544e1ba843caa171a441224ee19dc245c47fd5469a0fe41ec954843721d550d60d691938c2e464aa11c73b0ee95016224860302d607ba9ffc463091543ae23a90eaa17711b485d4849907607ba1c7c83d11060e3a1e8c1930c1e0f444248204a18f031c29d4ce9a18e33a41fd8d20a18f0fdc1fc8cf28727431c1c9530782ae10f27cbc2ff05fa3766027924e949b4f843f44197a13a) (ReplayFast.packedGroup 6 0x428c08d831b06720c4c18b91611c3e0f12851c4590eda01f42a184b506b251a491a81e502324f4c85183ad075e1e0c93c50a383ca1164aa9927d03a1132626d84b50a6e005c22c80510992015c851835906360c4c18b94451c3e53b2851c45900a2428c18082c9272527064e689c1130e51844dc544788ae55443b684d909b6150c25a87e526a61f2c0149393288e1bf41648358aaa704649228209216155469dc8769239214daa32c37128c94ee638a87729f4747249dc80371f454ee63a1876923923f1c7d18681277151961b99464a6a7078c73193530f95553e1aa8148aa9b062c171554b843e088415a5003843e400aaa4c5cf1fd9551e071802caa8b100c84c55438d2e4a72917c371245d5506233848c8f1f1e3c7a9553f80260044092553da266397a8efc45523bd52e60ec81d702e606e2532ca650ba229ca936cba121762e028fecfc51ee209d47ca502b809a49b2801c221055d3ca67e28e8123fa09dc7b84e1f9c3e388c70c8e1d1c0e36b46e3867700c209dc7944f2397f23c8c5da4feb9fd6400c8158ed2a05f064c171502b825239fa801c12b025a39b27f8c077009202ca7f7c84504093fae77b8ebf025e39ba75ccef129723e02171c60b05c60812751c467253d2bd663c8af511aa2dda74bd53b091e226c83f906328fd3a3603582509d173a5c7518e8d04e209f47454ea39d2e09fc13a8e8a9d1b3a3413b8fea9d2f3a5c751826d04f23a2a751d02b04de3a8a74bd0031fe209cc7484e8f9d723a3c138827d1d2d3a3e74782771fdd3ae680b8eb904de40ba851c45500a2015485151fd9daa3f147dc8fc91ee23f1c740867700c23ca2812c437085a0ed274fcf8123fa39da74ece9d2046409413f8e929d3b54f474f82751d3954f613b8273206954ee6c18d568e7341fc39c466189ce19842b7553982e605fc9075537834e177c2df553584da3d421e2d0b1078a10f2a99d52709b254be9d18b14aa4f18747a0547f9826172c606537781ce07ea9b3d4c517914ade3158845040d464e9d18ac4a2a3213410350f59aa617446a54f2387f22fb2790c471276536763568834879f11ac1e74d838b96354a69dc60b08ce4dda66fc1130419331e0559366996711fc6de4ca188d2119c60d4b5196a24c34a954c5388de111c3dd90f496a32d446894ba58e4a4cda5a8cd9f174e366c5a891a52a4e54bc5d284a7256e338469e836707e61c9412591511b22305e9538f68974b54bc6cd91a52a5636ec59c8ca308a64ae460b8ce096ff08a47914b519b3e549ca958dbb234a0d2c1a08cb316721eec62a8ba516fe2d445af947f088e3c825d2d52b06823384a93952b1b7646941a58341174a315459c8ca3182f1c9422487bb19660af44138d3c974b32cc59c8d9d174a314c60b8ca119be34ec3dd84490c220af41fb83671a22223c4238887107242ec10283cf280a363c0c587a32326360a044ccc7011154c688387c6aa5f549c62a438f82d60e3ca0255278822549a6ddc61b08f636eaa95c2dd1639549ea9384a68faf1c9430881df06ce11bc3dd8d11057a24d442388770fae08141e5830aaa4f0b741a88b1caa470d9c68854d3835209741f654cd87c2438a0fec17d03f933a60fc87a0804f369c0138672987737cc12386970a6d05e66748c3518560fd461d40eb81d605e40fe549985e251a6177853c8047008c00e8124804f00840138124a8930ac415780b10dcd47ae2078239014e0aba1e8c46d07a1454623787a923d645441e752b388924aca3e8d34702e21f449c552b38c064acaa08c41128214e9e1148c54967307740ef8b38a3ef11ec25184a5082247da191c19f06454d768478de0a627064c8a941b58c3206d2983c45b274d47de108835ca3530fec6ae4ee188e64fa460c42dda7960b72503c171268d04d607d8134917311cc8fb430f87ee4bba16ec30f140e0b7409384852351221623e946890e34c741c8d1711be614fa187d35d05ba0c3c6ae8ca3140e065c62a82290722031c866430f85ba281c0cb8127061e22145038871194522161b18c8129a608a47704871861e065c11484531ece1f16956931d0f890e4676f91711ecd0b760cb88711a264c1437f8a0726ca1e2ca56845118aa078c6518447045222e423c93131a7a0d9c1fb8391110a21cc16f82dd018e0aec98381fca627114495048b99946281c093835d19c222e4a4c52fd84523d42438c1971a2652b4229830f234a34f41b383f7174e5334651844904524cfc3e386ff0f160b7c4388390a34b114c95050f58e4a3c8615e882687270d9c1c94a079b3e09ac503949128924bf479090f504d6281c97e94491e42065c6cd8485222e11a4a569313061e116c8d28ce09e43065c242911707e652b4a9382551e4253640d2939108560ddc1f681f90f624e3c3e34f21890a065c6cd91171e4231c422195229e43065c242911708823c8460c5527890a049c8d8531398324fa467052fda6261214a56830f1c96065c689931308821214a56848f113a0c3c98286ff26ca1e2c8679347018e058497e8ca2a96b226ca624ded8c2e37b23e8d39f02391ac635686b10fa1525e17a835ea90f15a42fe53ef823e521c0165313940e3574187845128314a5e20893129dd311b423a8d3e9a230af422387f49173114445c4a079dd2357418793cb08be243c94b8d9f1a2233845038c18a52f))))) (q (q (q (ReplayFast.packedGroup 6 0x100c0a5845901860bf4814843708760baca1d83b481871d8422c873b09061d9c3998737018649e429b84b31c160f124e0c02325d605743b3831312661d8c74e802302261ccc39b87610fb21164a0a853727c24d4c25992790f32177c9c987b115062702189c15d0ece0c4a532c5370966428a189c1490045057601187d90e860df43f2845902ba1db43b78355068a0d3ca0a853727c214f407184b31bea1e743cc813b099e15342a7918509d251e492c85150c361ec4a3b83130806491c4948e8b0dfa29947e343138a9a4964a0a837d06260fcc1d381d103163a5c747415d804605740a58149017e043c79484032a8a07640eb81ad0e2a14dc259902b14e63e0a794c0230292043c08980f50fca052c0ae87d90e2a14dc0718773282a1a3c267946f29720fcc7948f829e5b523c0f84f29aa76511ca3f8f218e724fc2740c173245d05768c187150a6e14f43b9815d0d1e554a0aec7730a4214da060c6090c16181c60a402382ba1d9c011854d0eda030430e94150a6e461428a85e882bb42740ae87610e661cdc22c94150a6e4d4c25984c70a7a428c01282fd01e5386e07d8f209b7318243058aca9893119c88f415d82ba4ee21ccc60b08ea36e2104c0fb26bd057606080230c3a3a048c0851b02ba073c0c191850bd1057606080231d02146c35c87692ac903060ae80c100461d0c1be82090ece1db43b783490672153425a9259213207640eb817f02e60204163945907321bf4532c4b528f60eac70d8a65189213848514e1b896a136c26c8a7321450e6679482ef1d1d08260ae802304121d8c84c8eb91f0654bca99852e841303040118f2d08aa1da48698e8082bb03040ae80230e8608243b3876d0ede0d341a483390a9a4964201848328d251ec70d83992a663fac9ec82f29c370df470d91cb1d1d0826011956304123e8caad556380461534104d5670412556e3b0955b01810826ab380c10ec21ccc39b9563041214c2ab3d5631e5a0302ab2c40f230e51eaab1c0c108aa1da4869c2fd0ec61ae43b484b521a6428a7d1c52f1d031d8c2a64e638c2e16fa189c52f09b21374a5c40c19cc60304189876121324d4a731c31301821ccc39b87611d0242647314c49925a3122060c02306263a040ec80c127721db4a3d8b090a6d03062a684b503b205ec0bf947927721db4a3d80c1299d3a0601187630a9a1ae418981d701021dbc84c8eb9291213a437295331d023e8c7dc55618bee1542aafc08109cd557600d801101e5522e7f7862aa8ef0894a3b4c49856a3122731c52f0a82398aa44d18509cd51de21b837328ed0f961f285bc86270c4c8c1c71528290c4e1898763230614bc3b09352a3070c4c2a087330e6e1d849a98e6388b2136493293e10bfa398c3cc91828627008c189876d0ede51ec3ce94890a6e554c29e5489a8f611642a684b528f214c4a4484c70a7a030607980250182522a189c0230a9a1c54aae87730a6e14f40288312aabb1dcc28b8536aab751a49a94c49989231042e58c42989317442e78c488e1b19cc164870caab3182488250d7888a44120aec15d21ae1d84a0a55578caa139a0aec0230c3605743b0854ea943112c0f7549384220d62a3dc4590f9536de6db862aa5bf4b7c4744e6388b2398a0aed0d726a6008c30d8ac708b207942a5815d27c14d4e22c87330e6e4f8429b949324f2133a8c1c0290add435e01194a09cc750ec3e542e78c5a4404247402385ce1d9c011876108aa0bf42a387330e6e1cec731879d0f3250ec0f280269cc711549f042fd843e0bf2104c45509664f841d282fd2725008e1738761282a555c17385470ece1ccc39b85450e761d8c3b082090046369ca5884591cc64d4c8c185692ab1082622c80c30a8e435c19282b71d3a52c422c8e63268e4e7c6fc84b702b208244e4947aaab314b425984c50ce5555e173876108b25224a8c42e785ce51a41738dc32a31452e226914aaaab39dc7c282771ed1435e0f290d6a8d31c5ca0a4e8f9d1e51a293ed27305de14ea173d27d08aa0b9c38b93e10a6e14f43ce955380a2133aaa8c0c729db11140f842fd84460bf2a35c8d5166151a67dc8e811f8a143c7e3527d85ce460a91ac0631ca548be2b5922ea3bf06b4a3a518388b254649f08715270941b63468691075d0c4e3b485370d1e133a173c2e70dca0c4c1a48f2c87a711bc1e94e1f8f52355a1e9d06d07a50c4e17386e5062614b484e84c728d51b26222844316a90c4e189876d1c3e1b22872d4c519391b261738313067e1b9420781d90d920e6c1b790df05693f1e7e28e811f8e3dc47ad86771cca00d48c146c9881e1164a1094ec86270b9c37293b885cf1f9493e8455062603d43ec87170f961e743cc91df0a5e1dcca6794690b920ce417390e50dfa1524a3786050c3648d4013807900f61b243d187b506de100c1f3917308c2554430085ff167d55469d98db9176d477e22a87170f961e643ce876f0db60e7429b8455096615242fc91df08660bf410f870c873b11541ce527da4fa53b684e946ba2c2533a541c36f29ba06fc1f583ed08fa51aa539ca730b962a0aa23cd990b96363293ec31324fa131c296527d86261da436d927d288a49e293ed22b2a7d49e600b8019214711649c987ca86271f94aa8876d0626387e28a8536899318246dc4313896a01f4aa8876d0ede511c26c84590992) (ReplayFast.packedGroup 6 0x156409387db0c12562491784b30a72031c29b86ff129a26644c5891710de42f420f841505c1266625985370dfe1d62073c6630cd21d043aa872101cd25ce3ed897281cf25844a285c9096a12cc08a854b0a72184c0738a97155626bc4c187db08ea180421d497388ea10ea4b2d0551d59254625a84b32b01253625980f10a71251625a861b0246152a3aad111152e19a433184b509661d044a6903b0eaa1f64724934708be185c29581bb2b0a2a944a28965257229723e7c3351d551d5639086690cc61d044a6903b0422444454b84b5096614ac29485370a721b2c37f80e71c924d1c302861703761d5482889450f9e4cbc3d189a91342167c2ac8fb8928b444454b84b5154a2a2c2ac8fad1f7216847994755927220044a28951154a1d544b2494593521d544a24951896612dc23a897322ba25442ff8a7092e724e44008756929b19a433187410422444454b8ea70e4212cc53f8a6914c226644b987db08ea4cbc3008e6b126a253441d85392472031c0ae89dc94ff198c32d84b5096614ac2948a7f2b1312cca7f95878e3e14daa7fc4b329fe14e2ac2c7db1541254673589510875560e228849eab0314ac331865b096a12cc29480b10dd155fe2339047888a1232757ceaf096a12cc7d090471f5925d63008445209d256630085ff12e925364a689590aaa29824a6c5590aa62532abed101091555ee30088f8908b2114313413588e204d2abcd3650eda1f2aabbc45f28314b1622e92c49feb08a47fa48d1a80a23442bf5575913a3772ab9c4b301ce14e279dc7171e7555c63f288b2aadf11641d8556d89e23a0aab5c7e905b948e6259871f247154de30c9536aacb02b40ec4e4983c642926d7cdaf1c914eee85481eea5170dbc1ff847707cd452e239843aa2570ed40e583ae9f973a241378f789f2b3f2c7ca83891eb54326a2d8f6a89ab182426a4f1d9e3a189282ec4b50966559282bc4b326ad41464a2932f12c9413619a90c8a0933a5c44d503b9d4e299a75ac47b25153ac6206914a9d5711e4895491386ae129a40fc913103e0402753cea71d5612d427684ff1f593aae25a84b31d4e3e842798f9e9d4f3a9c2598eb120763aac1558eb4a07b1a849dd503b896a3eba758c4b51d623eba75ad03d09d640ea758c4e90cc6196c37684b31d573aac82684ef20b93aae27a84eb20a129763f08a5c9d4f3a9c7554a5d8fb62972755c4b5096641247558eb109d63ad2824c4b50966415c27b85032091415e25a84b3209a13c482b548b8c1611b4a4553d78c264f5aab4c6130bf9411e2778fba9d5f12d42598eaf1f3e13d47d24eaf89d614047d84ea98cc6196c3734ea7a08e12d42598eaf1d4e13cc7544eaf89fe13b475750478a0e411a8efc40323bd559e10d821d0fe95596056852aaac71134252555b88d2122a53fc0af0dd12546aad895114fd556e2e58a7112a315640568950a08f12d4259850d09f6411aaa9d22b004d35b66b6850115ed48de1eb9236aa9f0174096850f0125551602f9544aa9719f43695545806a09e404a55338f3e4b2a01ec68100793cc6a7a8bb48b3f167c79885a31f69167e2d0859f1e6d53d63668c1ca9c3114c24f48a989d622a471f48e38a4a1a3c471543b98aa366c3668d74a24f010c26050c3a876435447e861e9117449c861888a80d301a40958098a42701a4909403d807a12fa000c8fd11f6435488e8000a423018c90843a380a60e8a8a6c27322991c1637987450e094eb68f693ad125952e602f9444a22b00dc88a548f91ae0252a44c6c50f61520e90391bca77f015c9df5477806204bc04954458a1249ea9ddc677277550ee33f8573097513563ef92f6800313ac34084d5000212faa16c691053e0bc412053cf8e921bcc16c8704a0d31274834505fa9a209f413b8f4ea0b71f7c6e9910127fd4166055954ea0a71c94735504f88ce182c8824dd98c2a11ec86248d9874a37623c8c26d11b1191e323879090bb21748d64eb39d66413c82d84f720bd413e27d850d20b13ace75d8eb709e63aca825d04f20b2412c27f905aa09f413c82984eb20bd413e26884f3209d292e4e193cf1495496e14f925aa7ef00d49fb542b85de37d292dc2ef24b5450e3599142a09f413c2769058a7b30ee4a0d4f6b9ea63dac1378e78a7734afc83253738c161f6c3158f1d1bd136de3048db6836b11ec0da535fa36e0812965c36f08064b2a9a9c347089e3c62999c60115714b7e2e7862ca5a74404316525388a6494a93cc2291eb1491e36e8772a45f4cbc78e862ca4331c3c37e51ef8e361e6c3e548978f760af444b8df6a3c711240f751cb80f64eba8c1d4890a99459e23984c8a2bf1174a41511f830650aa795c7df1e55434e2049166933b09f44ce50a388da47ba191c409064540ae09f94f49f8f103ca164fa382ea457a456c03f11590a5e34682968237046ca704f2d8e7a5112794c0351eb122de9d088b69d3b09dc90c4dc188ea370225ec4ab0979209e23588269b57537c6d54deb888e37aa74bc61126e53a3e22a92d2950712ac8f149c181024cca2a3c4451e5910ee30492df0c510c4e2db955e82bb112c0f8402382ba1d84a0a80230ec60c4c2a2852f26a50bae41d94ec818718243058bb68047057439987370ec61d84011840f2a962992011c15d0626151c0118109021e044c3b387330e6e1d844e0840d0396)) (q (ReplayFast.packedGroup 6 0x11f42338441090e226c83f873b066203d49f889f09efb11fc0f2826b024e42c424c94928b4308847b4821f1ea2088488d826b002e007c1378e7703820734059916b20363cbc7c184e9038e3dfc7be806b0b423c6c3448a82aa63088410f95351ed1535e06390cf29ad53fe4d980cd12d1535e4bf80cd13d50e4e1fa8392a9ab11041fd8486a10f1e7c843432d865a41f419354c988da3512a5bc67327261ad429442b1856226a44d954958c2e13642a553e3a7c60812a39c36f08060ec290cc2cd243151c62e7944b8aaa18b2a22c113158d5026240811104154ffe390854ca16742cc2a6818b0e424faa6ecc45103f637642484dfb8c0e4c020d8c56b036217026eccdd927a637ea9bcc60b0411489e06694b7271916168f781e50c3617f42b2854f0a96489c9c985850f95061622f818526f1489e2a7854b272614da6fcc47b1bf12a863ef93fe8c4f136473142fb8b96158431392270afd039e1628aa1066e0c9c85780e705f5207e40f872ca77711149dd8708a7ff11a426448d18c0605ac46853fd8a06289a9fbc3c3077e409a1e0cf4d07823d224aac2dd12a94fd69fe816ca7df02a4050802ca7af1a9433d84ef0d9d33e6135827519f14a4633d806104ee4a44a2253b5806e140c03093b4a7a702fc0268018a4af141c04b5127a4ae4dba80ec61508be12440fd939f203a431405f80188aeb1a242ba9126a7271bdc35f867290433f04781812d1d0d04c6098882103e14c062ff8628a573184495c52ff818e4bc637f853ca57311d483f907b27e21f5407a8721239949de0cf81a9096d3fbe3058fef0c4d0ea63f082e285ef013c17b83a926c1422e3608319246e098a00cc019211506d600c81b48e1b0064386524580324f4a91cc0192a710f1600c83c4a43f0064a98520f80324fba8eec01924891f4600c87d0a3b70064a6a51a18032535a89ec0192929400600c9000a2670064a2551078032483a08fc019023d432e00c92fe823b006408e492f803224ba850c01924ed36ae00c8daaa0fb006489e4889803222226f8c0191be11cd600c8734830300640c0470b80321c2a82ec0192725035600c80d481af006406b48b7803222da163c019058d416e00c9106895300642544673803219ca016c019005941462818e3ea0771a9c0308279006a025433e91a09e671dac90f4f1780c23a745074ea9868a0caa753c0770a32139c90685c48c8f19e4323921a9caf04b48974dcd80a647726d4c28723b52aaea04928e952f01b472a4a87806a017c04a4a778e9635b2533c3f527fd29761998337016528ee00c900320f9289e721913328ed283e03093f693df144462349dd862e4fd24d7cd111139262e35b87b0930719543d8496188ce111430092bf03e1256629e8da90a7125362ac91048cdb0b1423e86639c1610f232dc0b71cad0b7e11482de896f006406c9546896b14d4a3887ca81cf006434b913c804f0fec2474019804e00642e4903a80330064331909d096d006633690510cb600645558a5d152e1f7c07384b512b234ec07a93708cdb196c013866c8cc7414400c8aab14ba2a5c3ef8662896f196c01384b70cdb176481d44b78f4612dc5558a5d152e006451d8a77144e17fc22083f520b512de32d84b5096e06b475446698806493232dcf17135e00645558a5d152e1f7c32d86639e66393232dca8713ba009c52e8a9700322aac3ef8a671d4e173c2f4865b12c23ccc69d86011b9a260a32dc02714ce0064555846914ba2a5c3ef84b50aaa18b447488f320fe3a5c45188b90bf2432c4c58a0e804f0064555846914ba2a5c3ef8f1701ce19a4331865b096a19b4a37854d0a9203d42fc894d004e41449f88e4d20fe277444d90cb131727bc24690a10882289a4a6c4b501ce153407a80191556297454b87df20ba262c2f2894d1a764142917c5a71f5d43e622092f0a19700642348a5d152e1f7ca6250a5919a4c049a3505382224e2a173c55905cd414678b89ae9e3b1c7ca0a4a598fd24f2a00cc01914b137062ac862c95430b1419b832c92a318242a98f1d1bed2536ab989588e131114aad467180461fa2259c0f528e5006600c92390965006600c896080571f6c8294019803212cc4a68950803311ec0f28671005600643844a698fb641424a8ca5d152e29a42598aa1130626bc2ac8601155625446e0847520a6283a755c4771d55415e1ff90f8a0ab18246fb505188e6414a81acf771fbe0c1c7814fcb889e42fa799c0f501ce12d42a64f1781ce12d49154a6989660d34073871714d13abe0b081ee9d570ffc4464ea98c2e171a74ccfcb1ecd399ea6488ea93533c5c4d4826d1d312a9676c8f6105b23f5a44bc473112d254655087db155512ce9298aa512a202b425984b50a56198c32d852d0dd20d442ef866d08a63c643d889dd1f19254655280e70cd2198c32d84b50cda12cc92994ff08a212444a881c90a5a1ba485f8e49aaa61532552ca6724a63aa47574a8b8272153253fc4790686127a538c4511e3129a63f2877494c311e48654a5d81ce4f5a457c8af1ccd277651d8aab0f522a1a4d4d02304e240d24d0c13d00092666203882e9317172482e4945881a244a48bc40d25c1039e82b80e68eab119ca62441588ca1232073caa10cc619a43a084b501ce184c2a5831f1c164292073c0e70cc619a43a089450eaa17243908a971556) (q (ReplayFast.packedGroup 6 0x17f2768c7e328313b3e3928aa6805715640154ecda7d22a6253ec5590a9e185c53e4941803e00940928221131a26944a089a30ab23bdc7b783071f793b169bc80fb215526162148223043e3b14074830092f73f5c7de874f1fa125b64b6897b0e4a2612764c221043e3dd47b082711fa13b1617a8ec50cd619944658665086a19742a681431d4e14e2763c1c1039a1702762c42902763b0e111821f1d831c7c18045ad805219bc29c8613222217f42a485830b5a15ba75fc5cf1b95265ea2486e9132d3a4e2b088d093eb077444d889d111e20ec169815c92df226c83f907b1c91251e00b802501e625bc4a3943913a926462318465132204444fa4e6d8fbe2a9a724d3f129ca4cba6d8c60b0c02122c2a3889b018e41fc10380f50289264623384631321044611082230902044267cc6090fa928f63ef8aa290b703340f648278dce0aca1e0c827081a19bc33184770cca1ecc42d882708f210a41108225043e0eb451e89c9200606ec67c8db107823d2a6d8c3cb27ee408a67cd03727ee3d3251ec221043e28341258fe9204e408c1e182791e9206ec749485b8cc611dc51b48278cc6209c23d89aa904f198c23c847708f6088400f821f004a209c51489f1147a284467c89cd10b610446d8812512c603ec7848f0f1e220efc775838703763b9267cc221043e092c1148fe8904f209c4ae8663104e33e423c801f004a11ec092909099f333e433148278cc6209c67cc4791419209e413866308ee33e451b4db18156216a67cc66308c2288c0ef8cf8904f288c11086630c2224d42308847040e36c43ec87bb03be11dc51b92af09661c844f589c9057a111c4134db188c21f5439084b299f31eec1b38d1113d528062c185fc8cc7088c11284530cc50ac6110821f056127ee13589f38cca1974374411182220c9a4cfc5012025265e4d489c890b7088410f885a931f088c112844f0cc5217638f845d05f919b623d8453216116ee82f94d11ee609bc7ae458d8156400a1e8c7a907a114162338469136113ce00b8025279603ca260c7f527bd1266199866c83f30ce479d41f5844a087c67c81f90f1607d422c83ae83eb288c24c81f5016233e4112822103f212646d884f3038606b4260822108fa33e411283e90cca19bc3d844c1843e1e2c7ca81271b4e130428280fb132e267c2e79111134514164fd8a010b9e444450244f399f2088411281271b6207e410f915b1b4e1304a9c89aa89833bcc1c48eec893333e40fa81270442089424c83e722b611dc23f8da7131d126610f81f5044233e40fc826b29ae0ee424c8ec71d923b347368687071200d4118885110b2424c40791ad229a3b4476e85bb09d2397a24cc12703ea33e410f8221056a0abc00b802501e6130437281e308be1264a9a90b08983087c11082b5055e049c332865d003e0894373833f0eca13041f4847f1b4e460a260c1270cd6199432e866f0b7639221f7c4fb09e639fa0fcccf903ea535c1dc89f307de11dc23f847d024e369c21484c10b1a21742c78127131e088400b802503f2141242ec1271b4e10a4260858d0cba088400b866f004a1e8442e84cf131e05ec282c1bb01e63b147648ecd1daa3b3c03585051d960aac76b498f824e088400b821f004a0abc15a835f0ed61dbc7f5930501e521760938221043e02c415782b50dca0d7a2c6c1270cba005c33780250b1a1e8442e909d01e521760e48fea8983049c6d38017044a087c01283ad268e03cc7638ecd1d7e3b041c3898e87df27cc67c81f504d6535c093865d0442005c111866f044a087c01283b907d20f9c76980f31d8e3b246e38ecd242e15c41f7858d0b123b047678ec30d121dec4288859212643bc8d684c11da213a42dd43efa9ae049c00b802513e63b4c0798dc7044619bc32e83b903ea33e4112822107d20f9c90b8ecd1d92087c763826b1daa3b6c7608387035a18bc0ec83ef10ba3b4276dc5710b1e3b3c0dd80430d1239b4283953d23790ff61c383fd221d3b4e0f18223044a117c21e49f39f16049c00b802529ae3b6c07984991c4e117c85893e12a69263e4c780fb13e533e620481f493a7369c3a091cc936f1844a1241f5824e535c0fa89b707e626cc1dc85a11efa3dfc4c449b79366088400b801f043e00944db80f313a61e3c7b58f7b0932406c799853693a7005c01280f3136612644ec909d07f6274a0fac9c903ea535c0938017004a26dc07981e31c12524c67c4e09aa623dea67cc221003e089410f835906c611f48ad83e91c123d4ca2d8cf91eba406c3b585369c13005c01280f30452427451149b78442087c7638ec904da3b320fad4d7024e088400b801f043e07d47638ec9139209c41378ed71cda45ac80d8ed11d9e22a476941f5824e005c01280f308be049c00b802501e612640f186650cba19bc11283b903ea16844db835883eb078c0fa86650cba19bc11289b5136f11f4497449983c6524a0fad4d7024e005c1118225004a0c0c24c80f303c607d423b8451087907d60938017004a535c181849901e6078c15e83f3044608941dc83590b42382470689bb088611946ee889b20fe223c0fa843d08fe273445c898683eb087c7a881f508ae3c6c1c189b68933371c765849906b154e607d8a0caa6b11f41af549388ee1144858449988ee12648584f7f824e08841118403080e274c1ac836313b2) (ReplayFast.packedGroup 6 0x245416a8419091a293c4ec83af0dfe1c0416c8aa5027e4ddc7de897b1d0a25c43e5826f276a05743978fa70c06130c52143af9c4a388410f8f611fc20ac47eb875705c21d643de8271018e00ec7ee89bb075e3e641538e850286018428780f51d3a024a1d7c225043e0fcc1c483af142d106617e848308322764225937712e110662419377104d0b5648a889b0832123452789d9057a0b544fb8757067a09c44dd49418cd619941108f7911963dd2413c443088a25aa3b1c2fd14a91ac61b39312855b185415686348207212c17e84830cd6199408181110e82044c8e687e8896718fc0e844938d124ed2081c2fd02062952156c6650cba088410f80ab0bce209a081c2211ed2124c33684830966040c1f982ad0d621d8c4da46b1844211f408a832b0e4225044dc89cd077e4faa156c3f30ec6261a081c66d096608847b4849308c2120c158848f113641ec156898d136204543588ef100ce040a156c66d091e226c83d907f1ef612cc249848312aa3e0450489b514224fc499780f50e9605241568f8492ab088408a8e49029202ac4e644b38606124c33684830cd61994110874109663e2476789a515462714790894187e61d8a425c66d1f1d124e10f822104d627cc88d42fd8cca1974110821f09260bf413586e91096125c24a89a890971994249865d05fa09ac37484530442088c112821f087a198c24e8de51c390bf622984830cd61994111822505fa10f4331834106a21d044e289b5139a1c9471142fd8926114c24b83c10e3e0bf23b1c6650cba4f1480180af0dcd124e229866d044608942498e310879124e3368221043e1d8c7bc8f6704da3e3c2498f9c8ec7120c33692c10cd619943a087631fc2212c39289cd06a23e3a425d2af13691d8e24192c108ee282451a876304964abc4e247638cda08847bc466d953a19b43ed8aa68cdb4d3454945db88ce543485d44f3a6ee120e4ae82b185621f64279845f0cda176ca0c8f32856319b452a82b110950c7638b82fc856313cc76990cf056207fc18e934708be19b4837871528324f840fa84830ec61d9c18d8eea8ec71cec91f853723562c242618f8328de29ca158caa7063a13cc22f894128321c549f0906f1da611849a3866f0c12255439087670ec61f5429b893d2386228ca6282b092ab13cc769866d20de07d4241871503c6197400b80290cde186c29b922b0bfa398426784d90add25062798ed3090226aa18ec4f320de25542798ed308c2078c0fa831d131227544f3855913e251844f2920d13be17fc84e8a12863b07d44aa84f31da611843368127298a226c83f896d1f1e3f0c4a0831b063a156453e8967134925b633685db0fd1259e85d8a3492ab13cc769866d0bb6049c240936b12833e3c725835e89e72504108866d0bb613cc799897f12da212c279896712c225524b3c96d1096088c10f80c7019a259c4c7c44508ce182c4ba848d02564a7a4b6c66d14a9259e760898892ab26944b389b10ab2180422289969283212c093866d09e628f44a093cb236125062ed866d09e61fa2425c5db152513ce279821f03f2049c00b802501e6533a0fcc45d03f113ce33685db024e088400b8223044a009442581e5299e03cc279894108ba1c5c42e90ad087a1d9c23f8955140a065c51989c31496104c977495583ca199432e866f0a6e186c91590ff1d4e008c3d0484b824e212ca678941802e0094079834910b9212e0938da7002e009442580f309e6117442e87671dd5212e0938da70cda212c1ac923a9097088c10f845d0e2e0c02336d25312823b4c23c8a0d0bb619b44a08ed312aa433c063896d26f203ec42588230266156454e496d8cd6199423c87411362269439287db1f12125c7f04955824e11e46d3866b0cca1d0432e866f140a268c4aa8a8d153203ec24b87251e2925064a0896d07820cec0938017004a03cc22984792162199432e8221043e380c6e394ff0dd250324b6c479066a263a4a0c66d0bb6049c33586650cba19bc4a08a051346255454684710fb23b324a0c66d0bb6049c33586650e8225043368dd508c2274c33586650e82049c6d3937901f6211c77f883b12da4e34a5f8f051e761f6c9e589f09e774f2c4f349d3942228243ed89d29bab19b40938da708a619ac332822121621d045068e071bae0c1c7114a29888a4ee2509c60b0c5623cc45188e9220a123c2208a291baa284a799c7d9147a0b72788c44328493bae38a85372832176c332865d003e19bc8c1854d2736171425a8023032d28f67758a3d149d3bae3f087db14b53b4622f9578932f11a44cb4ce98c0241aa4cbc7df2ab1176e2ed845f1da2265a4e9ca9d13562a9c9f48a0c932f274c24285db08be3b4c09386650cba088410f8ce9268e3bac2408f11132e072c8a74f11a2be0d7a775c9d30bb63b5484e8eeb144626ac5538a0d088226da775c5db13a63b5484e8ed308c211f47758a2313562a9c22084871e1f4ae444d49d394aa176c22f8ed3024e19ac332866d08f23b444e94633839618ca674c65d0cde42746744f0988b2500a775ca3707ea288a772c46908ca284276dc60310053b5e2c191389d83117476045db8bb6444432e80170bc6179c26785388cdb07943364ed5954e1f7454e45db824e005c01280f30e3e42b442e865d002e007c014866f0c26444429b8589099e176c28a856f27ea)))) (q (q (ReplayFast.packedGroup 6 0x3c7c584851715191a0e0378fd31f1a29cc1548f9b11f63a1c01a806104de0254403880921da0e1c11886831fb21dac8df8a8da0123ed253ecf8d11f63a1c01a826f00c20254403911d212638ac2cc91431f6a15142a18fdf0d5a494479b85b98b7217f2539cf8d00de3f4c47d8e8704de00d4539806114fa3e340378fd311f63a1c54685171f6a29cc8044a8d80de3f4c7c688fb1d0e09bc539803500c21a3c7158acf137a04bc76e8051017e133c01685670bfa185c4958fb5201229f6403809494e71a3c27b850d1f6a49847e648fb80e204f4155901a80df3e340378edd00a204ec29a8fd90e9e29f4743807111f613a428580b31f9a0a9c8c681c303922a347cd48fb80e23e3409d805104e21a9c33e86d311fa23ec876909320123ed428c80b3054e3e6c887925114e529f60378edd0a6a3f643a7827100c200d428791891cc901be07a8e291c5a01bc74380610a1e04bc525d3dd1e2d01be138867d1f1a01c409e8a4b1f6a01bc72a84f51fbe0c7c54c85231f9a09c47da806f0cfa39547ef84f51f1a02c453e8f9b038223c42e1859f1fce18ec3118c4c9533012c7c680b3054e3e6c53e8fcd231a070c0e48a8d9fc63cdc4318f1e94fb09c43538791231629ca525c04b1f1a04f403882710d4e19f471585450a323f7c0598327054e3f647cd869514963f34285918b1d1a29ce78f8a4f83763cda525d1352409290e2a28f02947b3b7429a8fd8946b140c7e04a339f52285e2758fc09427435471f4a118b6e3f324a9c6a10e9609ac280920b11fa435433d899f1c7e00dc7b28e87120b0a747c6470584fe3a1a000cabf1fbe1a847cd827b1eca278c7ec87450e0a148c28e8fa91f6a3f0400093d68e0b09ec7b289e31fb213a455f8fdf052214a46fa895305a223f448287048a533f343658fa90a5213a47e08a111eee1a9c13882751eca3e6c4f182a11fb2430c7f14a118cf609ac55f92591fbe0c0c3a586a11ada1b3c76e88fd11f6435448588a50e5a3c7c37981c71fb23e6c129827b1ec928360dd8f1e940b38fc7c688ab21fa230c410855c93e301e403e859e8c7f17dc884863f29c5279e301816b0afd279619c90ae93bf117c3e549d98d1a1a2c3e149d5806e520a283c0370a0e4a524e9c14d0786066219bc6b50d220a7c8ff43278d0608bc8f393ce81cf11f419b93a1064d035e23e842b06ea0ddc06b80e6864f11f4162832704ba11744e980d703ce544a4e9c45d08fa0b1470590fb01cd273e222910293974404a62425184fe4a02035c06b04a125ae23e896a938f176484349b584fe52e2382c6770e0926c622e8ec293531f6c82a41b18c3206c24d2ced32039268e23b905693131164a99497b89ea484a4b8c433214125be18391b8840711ac10143c78f760f1a25ec041097925b62cc9548835f11fc0d7425184ea09424b5d4df23b51c36800870c92cf10e4a32495585e249f24a0c46b174924fe18b947c922b005ca814417882e545a42ac66521951e3613c878c8ec7103ca104757a41a05b40f481e709c612dc0168701899a14e224cc3050c022d1422f937715a90ebe62c87db18b50c762aa855918890c6e2b185d70c4d0c161d78305189e0c6c18e81e32419106630b94ee875f17fc62587d90c022d1422f839f283230f43f08c58860b17fc1828c4a863b17fc6254305856217ac182871524a6505418d845f061a4f848f78797187a30946168c5b08ce110c2ed9425298a30dc614889b0e6a3cb483f907b20b6418c1038de904be062c07a951e863718045a243058c020c141cf8b44860b18041828b45061b05f49834305824e18041b18b4508be06140be91ef03ee090c063830d0c4215542ac8305188a130c2f285370f7a40fa186c30d187a1d54612430d9136227c450907f1046226431689c7139630f42e79063026604dc0c8818f01ee3ca43f843058aaa15645a190d918890b5eabe862885ab0dd40cf915a85a7117418e421588ba12620a7c96f2755040e3358665020645140a7826b13e63b220a7c483020619b47f0898505a63a1409f8ed9027a3bfc05b821f1ec200ec4a0806708320b547128e21056211842148215044a0c1418687bd1fba0c6c16b8763091a223c44e87010efa0e1441d885510ae216440b891d01a21e4c30181ef02c2053c1da893f0fed0c6e01d8914861b087c55289e713660aac4bd42d38cda3f8410f8f610906040c4a082b10852199418683af0ec6031c8678483020619b44a0821f1ec23f844c2830d04de0c1416a8e251c421184169430d843e3d8401a81030cda25041378fe10832120c1588eff02763b6405c848302063bfc09d90cf06360b5443a866d1fc226147128e2105fa118418689f705a71d5c413888e81730b4c05c8915a22644623abc21f1ec200d4081866d128209bc7f0841905aa21d4241898508c210a42128417091a227c40089151dfe0c3418d813b1412273c76c82d90e021d5c428909312ed245610f8f610cda3f8424182b10cca24541d7ced91f7a00d41378419075e4ed43e58fd71f4e25547e8897b0a1e553c9048e6492ab1cbc8df84e923763eca48ac0f5010a4d6424144198d061a1c20c8fd6860b0b4c18289b3067a273a380c22f04623f5c1c284198f7a3f721d7c13f0a6a3a147d3826f27690b56241866d1fc2261410f8f6112820bf415884610852199441c886d1136) (ReplayFast.packedGroup 6 0xc4c2afc29d011e3f4c33e86791eca157c7f14313807e3ed40948f9b053a023c7e98f1f04a2070c743403f8c7a04a47cd829d1f1a023c7e98f1f1c56145401f8f651b5249cc7bb85890b0609d47f1867910c63cdc18986bf240a3f7c81a8f0300ce3f04127874b120500fe14e85150c7a04a47cd8f8d011e3f4c78f803f0cfa443c13d90ed11fa1a8c743918d1fc61b444568f3710c63ddc94c86c705224f62456c3130d7e3672351c1291f36023c7e986a31eee2a9481d46a382523e6c78f808f1fa6443c42c880f053a37f479b83272a8918f60948f9b053a3e340478fd31e3e38ac35286a70d423ed47bb8fdf0a2a36a46fe892d157e0c647b28f370b323a1c86f910f00be05341dc86a282533e340478fd302520ff63528a7d1f6904a614e8f8d011e3f4c78f8e2b07fa3ddc14781cd1d0e22b40198f6500ae1a746ff8da91e4a43041218fb500f63b7417284fd1e06422c094863c915b0a741fe8f771f1a0a3c0e68e87011e3f4c33e827d13ba3c2c7ef8b43115a14547da8fc100c63952456cf8d07fa3ddc147829d039a3a1c4ee8f0b1fbe023c7e9827d133a3b7429a8fd90de61d1433e8f1f007e085c4df954b11fa43b447b88ad04621de47f1837d0d32500a4eec08f1fa609f478f803f00f6020c7818fb510563f024cecf8d07fa3ddc147829d1b4e3f8c8c68e87154a267454392151e6e3c0c77389dc9b4f3e341fe8f77053a023c7e98f1f115a21444188da70aee13a414784fd1f6a48948f6892d27623cda6d3cf1f115a43b447e808f200e3f4a1fec08f1fa63c7c1fe8f6504e22d0c6d38e8700c237540288edd1c4a388c7f14e259baa014476e83fd1eca023c7e982711686369c74380611c4226760478fd30cfa202440790ed120208bc4ce86d29c4722b442c880f1c4351dc7e04dd587fa3d940478fd304e22d0c6d38e870cfa3c7c6ea8fe321e222b26eac08f1fa609c478f803f053a1a642c484cf0a2a3f047da806f10563c0a6d3c1cd05392d0e14e8577154b023c1938fd287fb0a740478fd307fa0734551c3271d0d0ff614e808f1fa60ff413b857687fb3e3402b869d0536430476e92751fc60a740478fd31e3e0ff42bbc1cd1d0d0ff633c80610072462436a429d9f1a023c7e98f1f1c563f3414e8e870a2215dc7da83fd1f3629f45518f6500ae49d46d48fe31eee19e413b92229547023c7e98f8d0aee3ed41fe8f9b14fa3f3414e8e870a223c7c33e827d1546488c7bb4aa3811e3f4c14e8e8704fa19f47c685771f6a0ff47cd8a7d1e3e3f342888033244a020c1478f371e16496402f8fdf062e3f04410915694fb1a9c3508f771fbe020c2d9c28f1e150ff62bb8fb5011e3f4c7e6829d1d0e14447c68f1f04fe16cc7b2903b23160ff47bb86a107723f7c18c90de8b67023c7e98fcd053a3a1c13f85771f6a14447c68f1f1c5636a47bb86a71c8a203c480921b0b661b5c7f1899d9fb23f043f6c7530f7a3f9a2bbcf1f1f9a0a74743808f1fa6144403185771f3609fc367c7ed242115de0478fd30d4a3c7c7e6829d1d0e14440198f8d1c5626747b2805724ea3f8c33c85771222465413b8f371eee01fc792429d9f9a0a747b28aa31f6a023c7e986a514fa19f47c68f1f154a3e6c5a188bb12021b5436782711eee2afc6cecfdf174b1d2c7e04b43811e3f4c3528aa7918a070479b4aa584f6462a551cfcd053a3d9453e8f8d011e3f4c78f8aa304d60a441538f77231e3e6a551cfcd053a3d940478fd31f1a012c53e851915463e6c13d8c46954701dc059813d188e09c47bb8abf28a624b414c8ec694fb023c7e98a738a163f0214ecf8d13c61a7414e90c10a7927c68a38f768abf162493943278a1e3f020cad20d1259023e7c683270d1e38ac2af8521011e3a1c4918ff2811f3c7c193855f1f823c0c04781951ffe49a231ed2551fbd06563479260811f04b4019805d04d60aa414f82931f363d947bb8387011e20240ca90ed1e6e08c48c0863d1f6a20ae27b8e568abf0c9c2af8e870cff38ac491868f0a4a3fca2afcfcd064e3c7c04280330cfe157c15481d88abf3c0c02e80851f82208428680911016230c3a38fb51c761d0c3b7855f0c463f9a3a3c05d0122201c88e914724aa3ddc8d18fde8cff3c7c7e68033064e3c0c02e80850cfe3cdc040807f1f6a3ddc27d8821234d19fe042818b03a10cde781805d010a020c7da859f104213ec8f843279e3e0c9c03c807100fa01ec79b8e871f6a3ddc0a6803314e63d947c683371f9a27c427d8a7d225a450a19bc011053e542c1be921d05a2502c7ec8521233e42dc93983371fc63f9c2b88fdf0cfe1d1c0b791d9120e20aa193c3271eca015c7c6829f2816496c29e4a7da4b63b740308a11812204bc7e048358a2e24ac9069272864f3c7c1938f770d0743f47c643279f1a23ec743826f15463ed428b892b0a8a16647ef8fc10d5a1a0c09d8edd064e3f6493582a91f3629f441a850d14223cda551c03f1f822a663598f8d11f63a1c137868309ee4a4a539cf8d11f63a1c13780350d1e004403c807d1e6e3ed472c8fcd0a4246ac8cf84cf1e3e3f8c2b8814d20411a0e7c6806f1fa623ec743826f14e60aa47cd868309d213dc2868fb51f9a24ac2a291ab0b6e16647ef8f1f1b3a3cda341c06f1fa63e3447d8e8714e60aa47cd826f006a018404a8809100e43b43988fe30d06)) (q (ReplayFast.packedGroup 6 0x38ac13c8f651f1a014c90e950b062a0e6c84f403f9d0e018c0038fa9006e208446b8092803306ec03a93af0d76506c23e8e2b054a3d9479b924d07d60064274851f1f6a01b40038fa909a6284c45a4019808e088403a86bb28360dd40168437275e11f471582a51eca07247e680071f523cf408380d700323ed480a943501aa4bb200cc4d109da170c6218cfb04523222003c0191fa6001c7438f8d11f619fa01dc2ab1f1900660038e87007e06ec0038e87003200ec7c6806b233a3dda035c0071d0e3cdc04088bd10ce00fc2ce81c71f3500ee0358f6500323ed40038e8700763f047c6867d007e01bc7bb81bb157e071c79b8fdf00022a5a040c0071d0e00ec2918fcd09d200647da86a5007e2314527406b8076001c743803f00d63f8c058928280d700ec27480191f6a1a940038e870a463f340358f37118a22ec4808fc111ca187c1358fd907b23e32035c0071d0e06ec01f4019800e3a1c71589230a3200ec7e940079c5601ac7e980871eca023c79b80071f6a020441a4007807e01ac7e980871eca49bc7cd8e2b00aa023c79b828d1eee09cc030821923563f3410f81611c5238b425684fb012e3c0c9e980191dba02d401880070fe252bc26b8809100e166c40a9093235a0ef41dd81531f8204bc06880d308960af42134097810e3d940358fd31c5600fc02a808f1e6e0a347bb86b324de3e6c1398f8d24b63b747e080311055023e01f806b1fa646ac0438f6524de02140c581d6810f00fc0358fd30d1e015471580871f6a145c2678587240a3c0c7e0803f00aa01ac7e980871f6a237c7bb8f8d00c209bc28b8b091fc600d48d58fcd0a1a498c04a8fdf10121d948768e3b0e620aa47cd4087806a00fc0358fd323563f3404284fb010e09bc13c8f8d1eee3e6c87e880d1e06208419b8746810f00fc0358fd323563f3427d806309a200d4043859f291d021e0438f77007e01ac7e991ab1f9a13ec01a808500fe1a0c78188210e8e3e32043cfc1006a00fc0358fd323563f3472c86b31e6e20ac7818079153101ae0358f77011e3ed401d84e9010a00fc2628fc1010e3d940df826900f63e6c781882112f644b49fc408780d63ddc0478fb50d4a09f401a882b1e0601ec0df406b80761314035803f010e025c7b240879f820914403909312ee0c0c4078901101243b403582770d4e00ec2748085006a021caa5806f1f1a0b443a187530e9e3f9c7ec849d0a6a050c1af4245807613a404282451eca283c7e0806f104109160358245007d025e14d83a280d709dc01d84e9007e3e6c81d8f8d1eca087c14482871dba0bbc9cb8fe30cf201ac79b93d309d20214410809685131a9c01d84e9007e201c40790931202167490d8f371fc605549cb906f277d0a1e03084e91c41023e041808e837f06fc7c6426985120e8a0dfc03f00aa38ac0df827f04fa3e6c7928f64837f023c7da86a5044200ec274803f1c5606fc7ef86c106323c2c1438f65006a3f044158f03051e049c0978edd27a6083c1349154851f00d488541bf811e3ed40318fc11caa1aac33b8a3c811f088401d84e9007e38ac7e0808f1fbe1a843a58f8d1b523d9413e80352a962404407954f1e060c5c92c828f1f3655140038f3727a63b72047c08f025309ac7858f8c811f023c7cd85b31f19023e01d8fc1044213a401f8e2b1f1a36a418c8f6521be19f401a83b925323f8c0478fd90e9e397436b8edd11fa2404876880f046255141be8f3702aa4a12047c69920fa15043c1403b807e01545848fe302520a7401d8e87011e3d9401a873121da23f40df92e71fb20c9c36b822f8e9e3f020dfc08f1eca0a7401f8b091fc604a401d8e87006a1cc487688fd10ae24741c485710b16191c2888fcc811f00ec74381bf044200fc5848fe3025219e402a8e2b24e615c42c581951f9a3ed428886a5232a244479b803102ea060c03f8edd005a037c6f9403b837e00fc02a803b1eca1a74939828b011d00ee1538fcd037e0a74094803f16123f8c1c4822f0ae200ec42b90ed123a23f45398646807700fc5848fe30e6200ec189422f807e06fc094805525ce3f64176822f06273b748158f8c85db00fc02a92e71fb206fc09490ed11fa40f47ef8abf1f190a9e0e4803e837f00fc153858b24e63d947bb829d02522c247f182ed1d0e00d439881bf10a23cdc849859c85db00fc0e482a79f9a29cc14e86cb007e2c247bb86a71fc604a433c921b00d6240479b880f054e06ec74342a787e600fc6238085056a0adc00392731dba060c1778df2853b00fc7cd829d1eca0916122829b85363e3214ecf9b053a0a9c7bb828f1f190a9e7cd82ed053a04a401f8b091fc619e47c682a71d0e00d4030918923650bb614e8f8d054e2a8a14ec29d1d0e0c9c0948c46853b071c01f4129807e09ac0948f9b048a3d9413e8251838e3a1a122c69d074504a6135803f00aa09ec7b2869d24e6023e0c18244807f023c7e98f8d053a04a47cd8583007e09ac13f827b04ea3a1c7b28f770096463434e92730486091403a82ed14ba4b2c8e2403f807e3ed42c183131e6e01b42af81291f363e340478fd31e3e18f47f1825110c63a1c7bb8abf1fbe39547e0463d8b0600fc7da81291f360a740478fd31e3e46342c48e8724e613f490888531ec9160e01f8fb502523e6c14e808f1fa63c7c27485231d0e09fc03186ce8627) (q (ReplayFast.packedGroup 6 0x6ec037408f81023d9400c8f771f3609b40268e8700b600ec29381c300df30bc79b405f80323ddc0408f6500b600ec0268e87000e3ea402f8f9b04da1dec90088511f9a4474293806f00c5017e00c8f7701023d9402d804d1d0e001c7d4805f1f9a15d4453911d011e147c031408f80b602047b280071f52017c7e685751156241c0408f651f1a001c7d4868900761bbc3a187650ed63f7c7ec86f30e0502060268e8701023f340e6808e80e701cc7ef408f809a3a1c0408fcd03863cdc293805b00323ddc7cd83ed077e34a2043c1c91f99020604380811e3d021e0268e87007649247da805b00323ddc0038fa9124a451a040c0191eee0134743803b24923ed4359805b000e3ea49418fe30ae64654527405b8076001c7d4805b1f9a13fc7e0403b809a00ec743405b89d2016c7b286910102490c7da4081800e28ca02dc05f1f3613a40038fa900b601be0038fa9008600647bb826d009a3a1c35c91810392461c79b8f1f1fc605342bc902080bf01342bb405b942e3ed2026c0071f5228d40268f9b00323ddc0038fa900b6017c0378f1f01023d9434882a30ba63e32040c0610d1209bc555406f80be016c0268f9b00323ddc9378f651f1a01bc154868d0ba501be13780071f520184040405f80b601347cd80191eee01840038fa91f1a01bc02f926f0d1a3d947f1826f0a0d017e0038fa900323ddc02d804d1f360184037926f1eca09bc02f80818a0e3f8a02fc0191eee01347cd806f24de3d941378fdf00be3f6437980071f521a043568061043212ac040877911ea229c8288fc081030e9c3d0857113a901be00c8f7700b6001c7d4805f1fb21a0478f928f00c22aac1378f6524b63b7401b88b11022284202fc04d1f3600647bb8061000e3ea401b805f04d609bc7b28f8d24de1daca1682f11e3e0e947f18865116220440488127081a0d8a02fc05b009a3e6c00c8f7700c2001c7d4805f1eca49bc78f8aab0d0a3f8c1d2942d1f19017e7ef8fc100323ddc03080071f523e343b5804d1f360aa43568037144e498c76e8f0305ea04ec02f940706b9016e0268f9b00323ddc0038fa91f9a016c7b28f8d05523f040378fdf010249844548fb48103001c7d486890d163f6482887490de64342037cfcd009a3e6c00c8f7700b63d947c68fc10552001c7d487650dde414428d8a8d114d016e0268f9b1f9a1a4415192611f6a3e340268f9b24de3c7c151869100323ddc03080071f52496c76e8fc1025e174c7ef9147013222d43a4874d21aa3f647f388650f7a3f8a026c0191eee01840038fa9006e09cc026917d00323ddc1398061000e3ea401b920700323ddc13980071f5200dc02d8f3711c212fa02dc0071f5201bc7da805b1eca46047e68e371fc602042ea8f1e81034a0c14f8f8c80df00647bb827300c2001c7d4803700de22f4408809480df00644f8405b809a016c404806ba1aa017a031d1471f69017e0038e3f1f51016e00c8f7700c2001c7d4804d04e649ea026c007146a3ea200cc01905263e3200ccf8d00323c7c0038fa9009a3a1c7e0850300be016c7cd878d1eca010487e925b1e063b7402e80b70122202486a8815097e034432184bc80bf1a0c410405b809a3a1c4068f3700be001c7d4850300323c7c0208091101243544328fe3052e016c76e88d920a23d9202dc0071f52390c01e8f651fb21c5c71e404d800e3ea400c8f1f008238ac15280751eca4ebc181804d1dba1a0c78180b71f8204ac7c68abf1fbe016c06982d91fb21bac274851f0cb63ed202dc6891032205c48488ab279e390c7ec84e90dd501360038fa91c560a947b2868900ea4ebc35d941b08fa0ee400c8f1f008a013487e8933064204e46d5916b1e7a3ed42748527033e3f3479b806d00c50136781804500ea4ebc35d941b08fa00647e0804d00b63ed428f902b1e0e22da02dcf3700ca001c7d48e2b054a3d9434486bb28360ee400c8f1f09a213ac0318fcd039a016a031c59f1505016e00c8f1f0d76074c02d8527230e3f8a026c0071f5238ac1528f650d121aeca0d80191e3e4a6c7da84eb03863f3402681e080b7001c7d484eb10ca0136453911d1f1a474401fcabf1fbd006600c8599007e3a1c0e490151f9a06ec2cf403f9f82001c7d48e2b010a00dc281804d1e6e017c01f8f651b9a4a0c03d8fe310421a140438090807f013479b80071f523f0428180850d7638ac02d8f9b1f1a43f4781882100de098c1eb83d50d5e3f6401f8a051fbe1d447f3906923ea23c202dc0071f521a242818037010e5512026cfc10d7608847158155101a01fc9638f9b1b9a0c0c0358f65011e001c7d48503006e017409693fd012a3b74403804d103647ec0164019800e3ea400c926f1eca3f0404093af24b2016c03a8fb51d0e13c426980631169020600c8251003249bc7b28081011f1a0c7814087a01e2022040cfc11f1a01be09680071f52140c18c8fdf007e1abc7ec403f9c7e1d240cd4019800e3ea47cd80191d0e00fc3418f031f822084281806f00d62b3c0a483450dd60c646228fd90e923f7a037c0071f52140c02e803724b247c47da403f80323a1c7cd8e2b007e3ed428d808324b23f346e6806b1eca1a0c0038fa91d0e3f0441092571012018e86a9050807f13a40038fa900323a1c01b8063007e472c41091f0807f1a0c7cd80191d0e01ac274803e80d7) (ReplayFast.packedGroup 6 0x381c7018e191b5a283c404880b21aa230c71f855d1c260f7428b874f1c3901a652a86650cd601a4465843500be16b43f440698906020419e853d0f7a1efc29c807300d6018c76990b1104e07946d68069003e37240ed8483024e19741108017043e12346e38e271c0e380c6d1889b0d0e02e444783850efa08c442b8859123a203c3c98a0f0ae213a42674081890601cc035805f283901ce07489b080d7120c09f813d00c6017c093866b0cca088403585f90a72153c7038dd71b8e238c03380b71c3a1a9c3a08303202101ae0358483027e04f404080730a71020633586650a9a232c3df90b080e7199432e8ea680d701ac241406d80be0bf2031c05f05fa01cc241806d027a018c1358221043e02042fc842f1bca13e42a787cb23d23872040c05f04d6018c241806d027e199432e866f044a02041ad8083125e1efc29e4083890604f4335866511961fa42a68665003e444428e92cd09cd02062418223044a2614a6d407380c61274036805f0fd201be0e6911080db017c110821f13f616ea031c26b00be088410f89f31ece3f541388f7880bf533c0318483027e017a035c13f0a7901a623284671319018e24183551391017e110821f1d321dbc2dd402b88e600aa020d07b20fe1844020820480b7178c31a404d8bce4442021d07f20f653ec020d2e51bd100fe11b948c807b37d40298596807747b41f24019829a01943f5400780ca02dc3f9400180323f4c0038fa9000214047e04001800e3ea400c8fd300763a1c7e080011012435488a4001807e3e6c00c8007007601342968fc11f1a3ea4743803700023f4caa789b51e063cdc02080611eee1b1c18b92c7007a254c7ef4041800e00ec7438fa9006e000404a403f8032001c01d8fa91d0e00dc7e9805b0032001c7c6805f1f5200047a38fd2807b0174521403b9f1a00040038fa900323f4c33d803b1fb23f043a7803d0da6267c46d88fd0082010c76e90d51e3e3d9417784bb272e3f8c2b98086807b00647e986a70d4200fc7bb403b9f82278c7b2803d1fbe2afc7bb803b00323f4c35380071f52010c000804d00d23f8c4458fcd0a3a018a034c0071f52010c00c8fd30fda00040038fa900323f4c33d9012807b001c7d489e31eca010c00080191fa619ec350901300322e947e9400180023f64034803d1d0d01a60348f7704d600647e98e2b04fe09f47c68f9b01023d9201ec04d00323f4c003806b1eca09ec01e8f8c80d700040358fd880d300647e9827704e201bc74340019f1a013400380191fa600047bb827704ea3a1c01ec0691f350006026800700323f4c000803d1eca09f47438069839a14a201ec04d000209ac0038fa900323f4c33d8e2b00d23c2c7ef86a10e8a3c940278edd15ee00f2000c0191fa63e6c000870480d309ac00c8fd3000e3ea4715801b002201ec03a80831e063a1c7da827f1f3637fc03482ef05ca3b748458073007901a66ff823f04860e5c32a865721c6098c1679236809b0134743806900da3f02040c69705e2502c120801300220e841cb826721c6197c167923704c101b600c8fd304fa3d9413b8f771f1a09ac036874b0e9e3f7c7ec81290022502a036c06d1f6a00647e980071f5200dc9eb87ab11f901b600c8fd304fe3e6c7c6805f04fa3d9413b8f7704d6001c7d4867b1c56020c72d81291c6a3f7c53b8edc80d3001c7d480191fa619ec034806d1f6a020436a8a7d1f1902060038fa9009a3a1c01b80191fa6016e02d88fc80db001c7d4804d1d0e006491a8fd280d3013474380191fa6001c7d4806d00d248d47da406d800e3ea40268e87006e00647e9805b101101a67e08f9b000e3ea40268e87006e00647e9867b2a9e26d47818f370a8a3f7c350874b0daa35b447e8edd21aa01a47e6928f1cbe3c7c7bb822127a501a60268e8700323f4c0038fa90b6e24b49488f7680bf00641fe8fd2809b01340348c46809b01a400c8fd300be3ed4352804d1eee0a2c14a8f651f3601b48c58a0c80db3cdc03680191fa6001c7298fa880d300647e980691eca09ec7cd808100323f4c0348f6504f63e6c0e38f1f00be3ed435280071f522294453911d154d01a602f8fb5009a3ddc7c6804900323f4c0038fa9157e40ac4738fdf1dba3c0c7e0874b00d1017e7c6804d1eee24b42cc86c728a601d411080071f5200647e9867b052240ac92091ed24b23c0c1dc811b00be3f340478f1f114a22c43fe809100923d948878f9b21d23cdc0328a82812301d4110802d035a0dd49a1408f808e06ec01681590b81017e815829124b2046c18a91ed07721b1c9208f03125a166403a822100323f4c0e485b71e3e3cdc0a68065039a3e6c9d68375033200b4419804921da443c7b2404d80323f4c0038fa90d4e01347b2805f04ea3e6c7c682a113c63f8c7ec8fc1039a430c7e64081839a3f3202fc05f1fb20134037cf6500d7278c7c6405f809a3d9400c8fd30d4e001c7d4867b00be1b4c47e90d5007a3b740358fb5120a3fc409f8f8c80d7001c7d480191fa61a9c33d900b00bf00641178fd2809b00647e9827100d623f4026405ba1aa0f6a026c0071ec63ea201dc0071f5200647e982711ff900660268e8700be3c7c0e3805f1e3e02047b2805b009a3a1c00c8f771f36023c7e6803b0a3e3ed43c88a4e807702047b280191eee3e6c136805f1e3e016c01d804d1d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a216cc10b270d0b4e4ca930d24a6250c2ac89a6856701dcaab85c4856307fc54a42ad85ba255a0ffd32503fe295a155d20d0ac607a40f382a90356138c96742a98106005c266859283ff44440ff804d0bc61c543f194cf0a6e1f0c0289094854f0a3c152c5a31bd10a860f286130426048c8e6854b0e7e16e4aaf41ff95520a940ff82a122210a9654f89ad15521f7495c889b0eaa55fc4f6906f13010a561dc829485471ed400042a18bba26b430a90970f6a000454287a914710a7e460857c853b1bfc14dc78b13bd03a60b880e8852f1eec25884af0c1a224c6f042958f6a1ea4000429389864e6c016871b22ca04f2147c1df096212bc2fa884f04090a3623386510c9224d4423889d1bd208148f093aa851702b40a54289815a050a143c4d9216509f62fb94e284f7113489f427388d21eec15e8443098109be8228ebd04e640c2134c47d04aa0ca40a7843707e6378a131c7e112e9094622f91ef030a078c2fe950101a248642b38025012e53ac2a884e5002d093e1b7956e848b12bc25888908487130c2f2915d273614e42b3856500da03740aa86db0a6108c63878024845f1d6c48c932e844b35c42e88d7e844701f449542218886122210fc6090c16303a100c62b0c12182c61041f583c6186c22f93d502461fa43e493650e361e0c068854e83c311446fc41dba0f641fc39d93d518064fc4a7d8de901ea062c3d194ef0a9a4614a298f271fd906fe17588ea836b110c4cb41af886242d20cdc6130a9106062ac93808007000c3ab416d80064f4a0acc0030b09055600193ee82a7000c93b413d80064e4a095c003296d04a60018dd8823f000c25b411d800606d208dc0030e1904460018a648207000c91c40f38006487a074c003241d035e00191dc81ab000c0d740d380061f42068c003234102e6001913c816b000c8004099800644ca04bc003220d0256001811e8127000c08e4091800637c2047c0030e69021e00193c68107000c0c0406d80061c2a035c00320b9019e0018888806b000c46e402d8006416a014c003095100960018672802f00b4001c0030052382401a802904d6000c332865d002e088c10f802500ce01ac10086ed20ea020c04380f300da149429d40878cca1974014826b00d61bb4056806c81074274033c08300ce2952041c0350006125433140818d9a3fe2033c06700db00a40018221043e3d447b4826f1ced019e242802904d6000c20983b900ce168201ac0350006212a01ac03505622574033c02904d6000c332865d0442087c05686ed223500d60338029043e088400182d3078200d4750406b8052087c1108003223501a6220899680c711cc84640298052000c031885d0781019e32e866f0fc64b6438a94190f863c2429b406380c627240348a5500ce01ac241406780062174413865d0442005c10f8025018e03cc2c680ab07e60acc0a4897f01ea019c03687d91daa18ec38a86e50bc601ce267853680db151c24585eb113641fc10389aa80cf000c033406994aa018c4e4800300d21634241406992fe01a420783f314460d9c5498601088a000c10f885d13d63d4470689f5090d01ae00180ab029501a62048a3680cf0184156406380c6000c033806908c626444a3406980060f04516846f14b5019e00183c103ea000c03384690a0a3b94088896280cf000c4a48a5b08ea11cc4c9811113ed018e001885c80c318548b6405f88ae4dda02ec2bd295100c622085da8007120c018835700ba000c01ac03514a901769a68002806b39b454940318cda000a00fcead12ca41842848eb68007000c031805f0442088c10f806d22ee4f2c014801f1376270c1ad89b312d2209c30082111ece38cc4e68505130e123444d89f520fe41eca4f83c908fa26e200fc00300be120c031866b0cca088410f833d1ef23d9c7e180311e0a007c02e8fdb006a1d047f0401f8062120c02f833d0cd6199400f80af0e82460a02ecfc3024e050c744853509263eaa018c0030906017c7e18e2f1c66087c7b382211ef245dc031812701ea04f409d8e890a7a3b7c29c806100623e741548fd50a1e292a018c2211ef23a240308031043e3d9c1f982b500ba1f1c7f284590e620e2442c8a1d143e203c2a9809280bb38c432e80170f8242c408186ab1f6e150c28b90ff099d00d63a48307141100a622f84f28007017c17e848300d6018c02f81270cd61994110801f043e01a409d8029119615348c184e9020601cc0018e731cea39bc3568067060e093c42f886121aa230c71f855d010239ea001c4e90442087c0018f4f1dde00d402e80931012202c86a88c31c7e15747b680818e921d2c29a85171f9d000e27480811dda498c0018e68810313a401a8a0f0926498c4058ef5118614d428b855d1dfa1d3c77d40738442087c7ac8e7f1dee3dbc50780670d5a0c1c89d4029890601a409d806b00c6017c093866b0cca19741108017003e087c6de807321621efc29b80292306133c0408721241a3d6473f8f6f09ce00d42a58fad0c261acc3a0912f067a0fbc4e28987138612644b989cc805300a43379495273615bc8a085fc8103120c031805f0cd6199432e8017003e460c267920d09ce152c3098741067a27144e18553137901ce3328221043e10bc0b68e071c0638646d680730926384c1ee85350f961cbc70e874f153901ce2748221043e) (ReplayFast.packedGroup 6 0x147c6ab45298bca538a293c89d25d220ecaa8452583320ede1db800e8a471fa47e141778ace05da28fc7e10fbe365a28ec0ef25d112466cb92bb1a690f8e1f187870f6d03ae0b8849081d311240f840678bce18d200dc0eb08b6019c248801b01d1145e68f87b51c3e0002288d1c90a991436370833f077a4e9222bc46908ad141e263853a81d7116c07545058fb213fe392806289f710441ae44f981da4332279c3351d6113c643584b089db12bc25844e586924c2a26fc27f1d3512a6254889a89af360495c8c06898b131429b44d382464732260c46908ce30521edc5eb079100661ed84ce8013002400c40078012001a25fc0090fe112f60049514801f002400744bb80121fea25bc0090fd512c60048652895f00243fb44ad80121fba255c46708ca2f42254cc132572366224ac53d25ce14e2249d2b91071122685593f089070a642b3809688af119466e44358b8a008a049c09329d5109e69987b52a1e0002211c5591b2910864c78960883b41ec6f487a320fe53ec0c583ed04ba4aa41ba80ec88372f440158c10880311d40ef87bb117203ec15e8e4d0f46429a130d33904c201fc5ff43fd91fe10f21f7d4eb002d0f769a3816d219d0f6e00a856e879311a48398df687471c5c30d81e5215a533c29b87830d3243fc07780b50236133c26d922a870b11d43dd81df20fe41ec1e4888e807b08fc956803c85fb0dbc2008de282ef05dca7142b188664aa2153c847126a37a4a7d82978f46062c75540d381560512004caa905fa034c158860103ba12c425787bb0c1230cc00482a7150a12c425782b101a64e6449a82fd00120a3642383a0801300241468def13590a36146800901a60ac430084b1095e0bf43dd81dd0c1230cc2e483dd108626b454282971472101c0d2898903a60f6c512428d80120ac430482fd01a6180425884af27321eec0ee8c33108e24d41d18def074226b2004c38507de26b415884b1095e034c9cc893509aa180417e87bb03ba18246198445054e002441b828c87df0ac430482fd01a6180425884af27321eec0ee8c33108e24d44ca932f054e4fc43908a4907d703d48c2438587d632cc1f582b10c120bf40698601096212bc9cc88eb0c561eec0ee8c3307ba210c49a83ef129615642aa938d14a228fc4ed92b50e3227e49cd8473062a0e121f7c2b105fa034c25884af273222741fe43eb87d60ac417e80d3096212bc9cc889d07de0ff6222942e87df0ac430482fd01a6180425884af273223ac31581dd126a28bc4a5846f052e15545248315147d0fae158860905fa034c25884af273224d430d81131b7a11841f2d4cb0fa90bf61f2925315520bf415843e58562295c3ef8aa887bb034c158860103ba12c425787bb0c1217d21edc16123c50f6630d81130a9d0f5e2b18dec87ab031ca6743c3888a064c30793e283ff176415540d383fe034c54a43bd814e0c8c04f8016848b158ca4a94e302da4422069c98101a64c0c12283a2851f5314189889a848b034c98182450c420a3c2569347219e05c407684df1f590a3e25584ad06524d1c8678f9f02e2138c076424581a64c0c554828f065212ac2569347219e4e7c0b88245041a02fc00b807d1f3d091630487bb135a077c12283bd126a211c3ec83a1a65e530c9f8428f81a64c0c554845f0b9212ac25690cf213a13641d087d9051e26b4a9b8569096a3e7a147c6090f76077c23a828f048a062c49a90330b850f0635b83bf874a1ba21ded0cf260a14d42558fab0c463e821d0d305095612b486785351f3d0ca622f83a126f60ca40fb43bb83560e9a050c0a1074f03b4867409183c617f42b5856908be136427084e301224dec07681f70a7e05ec34987a081db03740768016874b1a3434589de801b138c7314009801a002425884af03be119c44a828f113606641e1848a87472a142e58a74854f12c425781df11260a9a1cbc4db00d90a9e23a82a6870b29242e58a44864302fc0e89401008a005a146c4b1095e077c448828c862b1f54390946e85a70af403140d381a62a1455482b113020c5419089ad03c6483492982d305fb1f6c54f42d38f760bf4169431595520ac4304898108be0e5c0b08a570fbe0c549bb81e3241a253c83783848743015458492e713bd0e5e9a38980870b278422184690fbe1824246889b114241ec44c87d50c5a1c842aa946f14bd0c5625584b106290cde1aa8e50865314d44ef43278e3e42ba190c6191d6a11ec867934702da4312169c4b1095e077c3058c32855b0454001429f8fc23702069c9812692034a04cc47b0131082e24080930415034e0ff80d30fb255dc15687d92aee181c14f8a570fc22a7a14fc7d9260a12ac1cf9347219e058429a8e111c2a0a7a069c4ab0962034c242839f268e0584158860706421eec1938a750bfe15f446688eb0c4a0bb41694327a68e05840ef829f94ea12ac25884af0bfe0a7a190c39f268e05841588607095612c453d83158bfe15f4466912081a707fc0698a9486272214020825506c50bb69a390cf273e0bb2069ca5701a64c0c30384ab09620c4c53785ff0c524294475431388be12ac25893e10f1629d42ff857b0c51034e9818607062612c425784210846118c2338465186617fc518899b01a627f2189c95f0c0e12c425785590c5a23a447988a3091a107420d889505fb17fc53a42ed81ba)) (q (ReplayFast.packedGroup 6 0x4de2324d15500f20bd2323c44f05ca4a32272c6e109c9189e2ef86268c8735943ed8d60806b4f2c7aa803528d200d47aa80231d021c5ca6790ad0a6e03bc06f8155212918f639d93348c77161404b4623a31a14da310c4450c1603d484082068c3f037c0aa45f58c3a1fa445945e188d2118c5f745db818e4ba22ebc3150bab2e4c2e88b9a8b8b18042ff8b868b831334077853a8b7b355467b9405171d16e60b593ba8b3b346c2ce8d8c8b67351c5c2940519d9161e34886e68a3f3acc025904a848b175c2b182450c4d00d601a85750c2e1c5c22e87cb0f361e5c08d80b509c2152201ac5750c2e1c642d6858709b251bca4a873b0e661cdc22e94cf215a14dc8aa84b5006a01e428f45878aea1c642c345ad874615d22d0cb150b3f501455c459da80a2eba2add07f20f64fc42ad932e8557176430b82aa8b37383c906458d8aa62c822c3d0ad0a3a161a2c5c58b0b1a13bcab6458d9f62142473e458b9f3e3e9427e8e7a8b0f425429b458583ce531a2c1c04b00aa07422bccd01172a05ac6b545778ab230722bac61d14b115ce37d8e70858f0b1c06f80168abf103c7ab45438a864c1a183c3071ee1151630592b68a87078c07889588a83177c37280b12a5108ce119834920e90b1e163801689bf137c137451f8ad2171a26bc62d104a04da163c2c70189011e02381f689a706b433444a98ad245e2248c44114cd0bce0d582f2884f1c5c4f2442386ea536a20dc6171cc645ec2de4405a6ca277c38b87e887b70d34a4042f589c6170a179c1a1002d0bbe2ef801702aa4d2a109c0752795056e305880526f101d600c87e71b222c6c01087d900321f9403a8ba1193a108c9c086091b3101d600c87e71b22006403a833502b649fc162882f080a0de20adc075058a0064417833508f21f943ec802108a62c6c0ad871f2051056e162821303ca056c21e407580321f9c58d80211b221f9417993531742366421186090c021f94203847707721f6403a862b05de527420d4075a8aa26241b780c100ea106a179c7b517421804000849119b615645348d98842703041628ba10c021c7c85780c70426108c31542138c0223a4475883b182607c42fd84491a1d056e856928702b6084a177c60111d223ac83f883b09ae4de407c80f713fe337465694fb23c605340cc8167076d01d631584d311d24aa4a2340218032494c010801909522c6c8bb9365267e1a4c1cf909d271e4d1c22992a1219a14d416e807508f242fc25186e9038e072c298851f09b63f0a03ac0c70a81008600c845309524274866802100ea11dc20382ef217e4e7c1ed934702e2304c07687d903521c4ca69825d086e0ddc3d19231066203d40388e4d21923142177c01900ea29c42038477219a4e7c84e802107b61f949a3817106ba03b404f81a904b60f9c1f682b501b70ddc4c54075804200642548b1b0fca427486680c70fce15043da939f07b6109c0008c13092232742ac8075093a3e0203ad34708a642fc23c87d902c242740f180750f16055c21e82bb1a1a366469b8c4f088e0d9c1c283f710fd01d67ac8f931f7e0e24686402180324d1c0b8939f219a42741cf81e301b6005c2a18477080e29c49a981a922be0bd417982ef271e419c3c280210f620e941f6807522e6313a2a1c019273e4d1c0b890cd01b6005c3f287e7018e12a458d854108f20cd41629427012e3ae22a0cd910f6a00046098cdb09221564762451f8ab215546b744db9b2a1f6c6cc44d7a6f24fc466e44d38c5a23a483f92a926f23372254c1e100310f6e9b082f913bd07d63f195768247095420490ea803307d497d8d950a8a355c0fa80190a8613049e590ad0e3e1f6429e80c702461e7c28f84a90919048e5d084c1088a123444d889d09ae20eca09401983ea184c2af801909a6048c15084db0e7a15042a540199aae2c6c0fa85451b321f74234801921ca227441d87dd1742327466d844507b64dba2afcb1b1aae15140fa80191b3211a43ee8ba1193a3b6c6bf40198c2607942fe90ad0e3e1e0c29b869921fe013400c45459aae07d483782ed0a87304c6cc8c9d0fba12a43aa44db89b61cfc0cd45418bc20a4a29fc4811349145e00e84e689db145c6ac41f583ea364222bc7d9258907d627681f50fb25064217843f0e2a1f0cabb93cb163614f429b80c700a2458421a861b08ae1ceca11854d0ee20cfc8e444578a7e1f7c5d18c1519ba180422b94ec8a7f2e245fa8cb90c0207c422bd1b726f110d63c180b883eb355c0fa84350a7e2c6a21ac1f50a8213b46ab84350c1211a438a853d0c3614dc02891610a9e1c8439b87330faa044449e851f21b910d60fa85411aae13b458d93d519ba2e8c6748c9e83eb07d458d84ed1aae150421a8d990e2a277c29b86990a7a3cb4063873b08d2327460994c51136227c83f907b10464fc483180f50316153422b81db125a15549be8e49067e313a22bc54d053251e426e802501da1e149ad41f583ea10d658d8d570a8213b422b8609086a327466d8f11182510d638a89df2aee117c0f1853d0c3614dc3c190ff0d3202d425a84352455115e22b8cdd193e531444d907f26f20bb460a454189da355c58d906f074614fe5d084211825148e437844108ca0af4a8e8d1089db13b46c8451f888a11045b644ed8a3e365458d85590a4508b6115822d09d9106e20d8c148a3f) (q (ReplayFast.packedGroup 6 0xb267a282c90f3228ea1f8c0ad24e109968f9826507e11d7e9c791f2865b10dc1b9832c879f42745d3430984961fd443b888706120f3c07a820d2a1d07ce0ee889b113a223c41d886f06ca07ca3adc10501561cd40e74757857a11043ec874700a6227443793a705b5198e331830a8e670cf4399475388d24d723a8c7bd24cd1c1622287048e9f0f24670474b8e4a410a158c437056118be207862e8e8f46a462a414181560cf40a04745895a4f0a39ac17302fe005a399c4092a351cc62ef94e686db344c0b58d84843b086c10e888e847b08f400b400f86da003a397c5350b121f0a38ed1990add07cea2f81f2813b043c04e42238446153a389d2d505bd1c3623492be8e170b7c1fd886f2ae90f461b383d08e0b50141fd92208e0711941fa8367135e1b8a37dc0f527fd09ce1fa836704e51bde84792f68de70cf46d9439d873a3e5a378c6110791108e162847d08451bb629886b90a550d1ea7d834727e11bae44d887522d11b8e2218465090d19fe33f8bae8daf092c7a746d58e7625aa369c62911d241fc85d8d228d2f0b2c34b43b1886e10b41d846d1882e3442367cde115f91b2e0158c1c8d831ea426446bf9c3e348a359cde117d91ab62a9862c8d57399c316423984720ae2353c16702c6001a205c40b14c11a9665587df19051a8e65587db194d1a7623494c4856b095415a469788fa44fa348c345022a4cd2346c2551e1a36ca1f5d07b265e1c8483f83eb27e1190e30e86431e561f846d046898eaa2d1a343c44316511a0e5da8229179118f608a863c8d0311ac99b467f8fb62eaa33ecce50fb6339a33dc0b50ee919e60ee884126dd19de23987bb2a4519ce26c8664813b02740a443079df20c1c7e4466f86a241e2336c8e90ccb185c74b45e180d61e222a8c7330aa10b9e3f082e687931f741e443c388da0f0a17dc60705f504768cc811c824711f409143bb8b9637ea0d0c1a1077509ee23b827a852b166414a451988ce1782213c45d084d084e01a82128567146415946638f7625ba17dc5ff05f504ae37b812a8cbf119c9f1465d8896489a1d4c4670751018e07a80628c8f117438b87ca8c471194234846717ad187e300844505ad0a3649a828c8b8f11d42e345518e6e15422e3c4d90c2e41fc83d8207040a03d40c593fb22fe1c84a1885c68b0f116403587c68aa300b43b089de868f053400342c7905a003a13ac7df19cd08d63f08ce483ff1194a6240538886448a027c24700a6013c0fb4047808a011a09ec617241a4af208ed159027901e67a98df31f2100d601a82c700f254b401a4079a796185c0ff861700f2047426c85df0e3e42b4a3791e90b0a14f430f852e823b01e408e8035089e1bbca978275068e4a9c78c82350a3a29aa1a3c11d215a1c7c03c82750dde00d41a394590c4647f213ac27520de4cca1a3c49d1f060734aaa42e5964a1f6c5904235a54e4e4424b849d089e45cc17882e51c82191c13d82352a7e493c3e542778e4a452a13acacf15a62b3456b807b8aa629a203cd3cb00f609dc01a8275068e113c24f8431086611ec38f91c71d1e01e203dc03526a609dc01a8347089e01ec0388275093e11ec332407b84ee00d41a3827500f509dea4a8035068e113c96d827721be48ca13bc035068e113c96d8275006a0d1c2278617093e10cc38e8663006a0d1c13a86170b0e09dc2a8465b8f5a43aa324cabd280a2ab231dc3a50dcd047608e93ca8c4f30743ed8c2089bf137c2e142719ee209c47ad45d385e6189a257c6f70d6a1d7c3a044a188ee101c25043e188ee43ea1efc0f901ee12ba11ad2a724b20f841ef8234823b00d408e82c7858e13cc19a82c5089e0de438e831d8c2e18ea163c3350f9e13cc16286170a3a0de42c28257058d09fe12f865e846b4a9c9b8888d1e164564944411d806a1f9432d811d00e200d46f7915525d1047611a865b063a174c01a827f0cba555408e85212b0d047674f9443023a192434791c08cd71364329c5df0a5e194ca21465d8cba3e022e9c23504fe136430b85df0a5e510c34785d30a910c7630b831c8cbb156462c465ba92a09fa329c68f224a51ba13fc61704fe1c7c97490ad0a6e03bc84a8e0b21fd0c7692c89330a910c6e32c86f0860b18041828b2684ff08d401a834d0dde12743ec831b01ea0c74a3386531f263eec73f827f0bb64dfa329c617006a0d3437781ff0cb909fe13f89ee863b37bc01a431b8c2e08d401a834d0dde1274a53831b0fb248cc92c865318b63164614945d17690c6e30b8035069a1bbc2ac8555063a300466481ff0a9603ec4aa925924bd08d613a823507b600d211ac235006a0d1c2278275093e11ec21984311d1e19ac03c871f238d01e68aa80790cb61b8c18d946f215a46643d0466ba92a08d601a8275046a0f6c01a8347089e127c23d847700f601c4332c71f221908d630b8035068e113c13a849f08663ae411a8663813e16141634235846a50da32fc7af07d9137e2b487b280f7185c2c384df00f609dc2a444df8b0e137c2a486c104ed161e86f858689bf439c26f458789be1ae415b44df856e161c1574277856e0abc3488f4284eb104401a411d9d6a3a7c05f811d00a2510a136c78f04da09d4a20426d9eba09b47b9426f84de137c75282772059197618e895522e5196e03d8071056d194e7dd8f9304ea3dba328c60b108a) (ReplayFast.packedGroup 6 0x1f64548833719c1053e071805508b24f843cc879d28321f6438a8345011e48643b981110dba1aec968814e866f112c15e81ff11360e141e741f39b3e0154071845928321f6438a9415080606b429281f3066e333a0f9c05501c6100c0d68525077216646cf845928321f6430181f30a41149622c93e10f321e7438a808f04fe4864088452188d2112c50183eb891a0f3e301844b1136227483f883b27e253eca7681ef00ca033c06585248723367c1b6805501c61164a0c87d918320e4485c8de9127621343c2439181c6100c02a80e30e2a50546c28d9f08d20154071845928321f6430181f319c20d1444294b483e711a422587bb08b250643ec82bd03fe0f540f9436d879e038a19bc1ff06130fac44d413f8fca2512085ccb319be0a9a082c1cf015653c2071cca31a2601549298d5d06da0cdc88b813f2606015438a80e308260e441558105068a50242908ff503161f6461a866918ae454c62641058f6a549408290b9274e4012082c44719c634fc5d48c57057a0d9c0ee82291c720c22071c715015641649b181050216038c04186f101ae3e8c0e8842b27c2162429b436d9aba0cdc88b813f2606015438a836d068a2e9c29087d91832367c13482ab21710db609f833726062ce469e8ce104e6367a19bccb300aa04fc22383371aba30646708d9f0c220d1438a836d0a421e0c3ec865f029e062c12e81750ef914863e187750f361e5c0474393820e4e521b6c3450156102412a8323274a0abc3be86e10022091a19bc36d03ba015409f84471aba533c06380e302a630ec2918175113a047c37183370f0505d61ba817525b90db609f9303174d04fe02a9253027e344a134d3f30e1104fe6ae813f222e4d2402a8ba71a7a36146cf836d0c060e4c9dd878b0e2a52aa09fc13f1a25099623e83450156102412a93a504d2196c370808e827f04fc132905319c1099609f934900aa35742238ca11b3e2e9c60c8d8519c20db43088603068a478c41c883b0d1a22743c18486827f015418185210e7e4e2c0d2847f27220b6438a94190a7a14dc3e1842b05ee04e409d938f027e099239fd34900aa3a546cf8d5d0f762ce415e8447174e3614a028839107e20eca67888f10e622740638417090d148602a873f271606949c887150a7a14dc0638139027637cc09f87571ab904fe204813f057214842f4473fa6923a546cf873f1ab91d9630b874f8b0a047a39fcb3918321f643dd82bd088e123444d889d20fe41ec447886f2ace4fc4997836b06d203fc07e87290e4e08b40ac473d8e1a5012378c7150ef91a3623a907f20f64fc4a7d80f503164da4a26868c80ab01546cd466998560d9c61a43ff87fe0dbc83686e9279a1adc4d146058cee24d209fc0ab2135015609f8dbb00a915ce1a892da854f19a46cf413f994630642b9813f2612015209fc5730c0a04fc6cf86691d0218447748ce11a7a31543c8894101ea454443d413f80aa103422c909d06de49fc95087d90ea21f2c3ce813f054e20ec1b78ba7089614f40638ddf125104fe62b85370a7a50ac09f90c9235e45ca302c57300aa02ac1a8927f1b3e1814334c7b521720002302ce81013b052c04e811e8ae730642b9805508a60d0485f93110c0a344a2b9c5730cd2367a2b9c05508a6077c23b84071e324a841a887d92622367c6898ce118aa184422382290e4a225c7018f6106ca10f42b992f2815f02bc0a246699a2634f43eb8ce08c0b4bf462a40559aba366c02a8ca2828315a4068405580aa08440a045ef88b252920acd50925fe0b6a02ac055183207946de81130c36337ca22854f085217f40ce919902b215ba0a0cc1900ab015424285ef028204548c2873d0e7e1fa42c344e3829a05a400341418bde015423393490cd218143088ba91a2a045415685850a96361c2718705023e050462b46698bde119c33487dd298a226c83f907b040e530c3ea46698bde015423393491a5a2ea468a86f11a7e19a407a8765040d1bc623383f5090e227441d94050f1919a668a934917521d3c3c645ef80aa119c3c385ef2922531444d907f20f6081c10280f503161e243e987a30cd21bc23c4cd93217634fc23e840306de19a439994752a0e097c8f947878c22420a3a7c467280a1c1441c8c5720fe319439945ef8f0e015423381150bde1bc6a4894c5113641ec6cf90b90fa517be9a48d2d08ce5244a62889b113a41fc83d883b040a344c0c594051b0a367c3ea87d30e421e8c2a7854d1e4e514c2f2863e8b0303d4101c6170b0a1e4202ac74f08ce4d2469687890c2e16143c880f50212043c00b811f0a7a14e437f84b9099a01542c080570de21164a4894c5113641fc9f8820719c617c415e82031a7e100c585458188ce1e3c2f585ef0c22338c6c382bd280a05ac41f883d107621cc467889d2a1216041c484868f1f119c1038847107650143c78cce8f23185c8c2854b023a138c3be478f87921e361558d868f132ea430887888ef702ac9ac4765a0fe226c3bd4523907605740f685ed0a451d3e9a48d2d0eca183c3a78d9e8f132ea41e48b5e8a4b059429244cb899614da3c1c4850f051e1e9a48ba68f0b34f485d8d908f071d1c689477d823e14f23bdd49129891de638d81108ed70af40ff93db2a111d963b28cd68de332bc6388d1508861bc2346c47d0d19013e22f930f009d1d966c986f11b1d)))) (q (q (ReplayFast.packedGroup 6 0x136405684af0a5d160630084710b024eca375c0450dd6304a335c0ad0cd51bae02284e30a8e1bac3d74233966a303c10f82328dd74bac2328e810c3a1fa42f787910e1e03d42c384e128da1c845e486eb03fd1ebe0228bf88eaf185c9a045478c3a006401a838089c702f4658411b82c2046a11ac60108ce182c47488eb20fe20ec11a4297898e005a11ad063040e419427194ec817b011405e8bd50c16427411a8297027e55c45758cd30b96174466d821319961fbc2a38ce6852f1ebc33e8ce5213a2d8c67387570b92103474089c719a6174414b8cca8eaf18043058aeb0ab24dcc315938111d2319c83f82130b4653ea14bd56502fe13641778109216508d6929867d046a427466d8b6319ce51843008475099232d414b82e284eb47cc3e542358cfa42744e386c70c16103431488e920fe339c23a84c929f61e8c0c586651d56437c65a94f728c5046e206844d040a081c0c580f5039e041404d80a3086e031492240bd808a08d405e8bd5023609d43ec88b30eae336a13accdb0b96334c4c48ce728c232d208dccbf04ea271c30585c919a6339c2e88ccb0ffa42740568b63023632d420181ad03aa058483285478b8e20e208dd09d16c6049c66985ff19ce282c311818d11363124a6283f918ce046c614418d8c1641fca7b9063040e151c9dd818d0ff51ff630587fd100b171c44d40bd846a01144028bd5017a1cb613a8cbe817b187465f8cdb017a17fc3ba8cd2817b119c30581df0e8634ec1718193196a26246738cd30f76132421d85610f4e30cc05e86f58dea1cb443e890c900b01145ea860b0b32271c5058cbf19a6339c23385ff0fbe13243148d3b05c623ac032883b213a2d8c30f906529da05344e98169016e0eda3fec0350ff91b1e30085ff16b508d636382350f5f336c2e785cb1996447c6694235808a2f5465f8467213a182c11a88048d8f01145ea8cbf0c3a1fa422c8235287e1f243e3870f00d6339c63387550c2e138482445c3880606b43d783ed0d8e170a402c3d316c51ff63aa8c668ff700e40034235846a32fa3fbc4430a4d1fd6305846707a5149e2ff916e808b149c0228cbf1bde52743b747ef96c64e34633476f99b61ed40008ce70f5232d2169c72505a501160228dbb0edd1fb63da8763800214ee3d48cea808b011429d87631a362bc468b802b0c022dca3d6cd1b0fb6345a3b7c0450a4e33d23b1c0450a4e078467a453b808a149c9298cf486a723ac1dd42f18ab255ea130d21d2191011629380451b7609846b242d99aae173c6a5426185b2337c3f740458a4e1d8c3d68261164a0984022847b267637bc03a9077081a2c844d4893712721ffc43c861b293a43148448afd031603d43d4805d1b6a2b8c1788b14808b11ec99d90770eda0264011804b008a14ea130c51d08f64cec6f7807504c218043f686070fb241dc206835d013205fc05381d90b92235465542618c021fb423d933b20ee10341a9876f28aa098462d945904da012404c47ed80560a543f6949d1a811fb623d933b20ee10341a9876f28aa30dc13080990046012413647ad960a1eb43b18d650c021fb23f8c8d519051eb63d687638fe21d8c28ec51d01310bc63cf941505e251423f9c5cb17351d8e23d933b1bde41dc22687e506ba026430d87631f8e1e7c4b347f1a13a2e323f7c7b50d7e00023f6c02b1ac11fae4d48baa8fa31f6422c941905c91f3e3ec845927965064351465b8cb61a8a3e0c55526f91efe37f865c8f5b07ac3d647b78aaa4e023adc5cb1a09149e0d185268e6f031c88444cb8e6e540405a806d09950b6623f836f2716100c0d2943d05b21d6a356c5d10d59141e08f85068f67110ca594787886a4f82144cb7d07f22d020d1ccdf0226186ca22819d0346152c08f854f0512480a293c5271962149c57585270f0e319c3d9909d16c51ece3718ce68eaf172c66945278eae149c3c6c7df1a350e061af83808a4f1d5c29382ed16e5149e5788601088a41ac20a852718e91d5e242861d0eae4f9c3ab878d090a00d400c8607213a1ecc23283d315711ece24280190c3a173c7a087aba23e2c3a3c6c4850f1a0d7c3d5478d83ca186c84e878c8f634ccc1e9910308862aba3d6c61b03ca0e8c3c647578eae1e1e1d1861d090a50fa3abc757090a11643c347ab890a1e3e30e83808eaf42743648415113a20ec0f2861b0eae1e143c6878f00561c223c9cc970ba232323c7cbab20d6329a3c6c4592832533c9f08023086a1e2602291608eaf1164242861d0ead1e1e3ec94190c851e1630085ff17351dd622c87578f3e2934459473f97364e6c5c947099b1a2ebc6ed8caa8de31ea46f088d31b691b8e30087df08d2200a334c8990775196e15e865c8b132d5c6f08b488a4b2c5c6f08af88a43110c1e4442b82c24c1a1e9c601139d0f3e30881930f520f4a1e6d37525510e460a98175023d0e3e233870486db064c1e690a2869f067c604433786ce092c85d81930799057e215815e8593005400881b880ab4bac02a4233888a0f220f9c6b90a99074e219843708120f9a0a7c1d3039e02b42f4411b869e1c5c11980ab081e0b246d7410b86ce0e3a071c7170216191c3cd80e282171e5c32340e3823602d492340098012204a02acca3021601549298d5d06da0e4460c859900aa038c38a941503e636146cf844b029e038c02a84592832) (ReplayFast.packedGroup 6 0x22740c5883b03a205848328ab8837300bc1f98403006642740bd81ab138e10842ea85c909b2195c05c946f224a14ba0d5c4670c161ec43058467138e0b9c0bf80b90f5d05fe30f862905ae23cc22188a3184a37145a4417b8066271c84e802f081a0fcc108854702f500ce0178403081a0fcc108801908b2427401985c902fe06ac0c188b3282a1e7c0e888ef0b2e16546fa86950ace0ed40dc843128020cb20d5c5cb0fe654ec1e18d3082ff2cec300817a80674274206801908060fcc09788b3282a23bc3cf81830ae20df47c58f831e3639dc0e280331e5e05340b787f9123e1902097c60702e604bc2e286d2825f181c233812f091e187c450866916f505ce2a3862911e6228c247817282f72cec5648bf9224e2f220b9cbbd28d62b020b6cd1d1a4a17fc35f8398825f1ce485d40c39a4651846b2403b8326197a017c211005e075c0ec817302fe00ec22c82c904c206ac3e890f30caa1aec5479172807700bc0ec817b2132075c1088459059200ec1ff8e89060a2b54096812f1e0a05b476f403b88b205ec0bf821108f241dc0618103176a0eac179803b03d20b2c8fc83310cae03421ffc61d0ce10c1618283ff04010eaea238c4f0b9651846184305860a4cca1cdd44728fe172ca308d3080770c6430b91ed062e558401d42c986de4edc34b873484c306e440a807f04c100be108861d0b92205c0178459213a0c440618b9f08f241dc25182c902fe040c1cd921d21920c64377851b0a990e6e8b983ab0736541a164c1cf0592177c2db86ef28b20c6418b854c85930b2440a94e9243a46bc86440c381861a7c98083ff91d620ec4094311938e060ca0a879f039e0ecc1649326805f205c30e847d06de4edc22c89890d2e1cd41278b0b29ba1e646fa81cf035a17a4274802f20ee0ffc25187510622268c8f986c30a591a7e5688b3f11aa308a188c36f04be0c6418886fd122900be1b793b70d2e1cd4a6e802f297a11f4181861d06c6382c497869f04be1fa47448f9d12363de240bc023283d204e4098c248d2f07a434b4815a2e6516403f81b921e600549254813968a4e3456a48118bbe02a40ea457b8bfe0eec2b0857a901f006430e94472a761fcc2e584690c023d044018c968eeb494c3ba46918e761a42406cb81175e0bf45a2480b88ce53145aa4809967a2b2c9b78bca900f058436f45e18aa618aa2b6cb9d28c22dea1e2cb770dbe31e215bc51929890316165810701b20312052c2b704ae382c05282b7002e49141e28259236a25c42b685e08ef30454a4a46578caa195c3bc47fd88f2558a18fd495063e51ba1f7c31704ba0fba3e8c26128b11e763cc80d08dbb15940364239909223aa052c0a50471044622c871527c21e743cc808f24321dcc36e81108dbf112c30081ee8b7f096436f82b689bf137c2df440b889a102a3dfc70916491c061a284590e2a4f843ce8799011e486475487730d7601aa372c10f0212047c38080168b5f1874a1f411b9aa24c846aa405f8b5e017c975821280bf0114271805f00ae304c26d8c9d1b2a1034238860b089a1b9430084c71636046c314862b0aa60414a23911f1ae5041622586010c16077c39289a9112e4fac49a8365031620ec75781048dcb2e84986802080c71364372852e80af017c271806324a6015c84e87d9089a1f3c3e887c9057a1efc33f47fb8292051c04d811e80c7018c2d7d25300bd018e02f805700c50eb62e88d76823723ac41d88e920fe112c0ae81ef018e046a031c3ad09c642744e380630c0217fc9998b9d28ba2e62031c03500c62eac590860b0412211c41d938d194d018e01a860b098e16bc5928ae32a5e1c9415e8063292916be2638277164910e6238860b040e4ecc42686010bfe24ec5ce9331173110ce30b854915121384036853c875b017c2718045075902761a8809c875b1fec2068e81089a015c4a28357093e10cc01180a30136005c08f92ec80af10342268e810406043c084811f002e1cd429c80a300ae073c0ec83ad087216ba3fdd2530ff6427415586cb8a8e1b2c56447fb806a42743138c1f15962f2c59e85590c024e3441d879191d60802375cc2104ee307205fc4710c161ec202fc0bf00be006430e8459283e1c543ba93e10f3a1e64a6780230a6e02d41598a8a8ca315543284681a6361a02343cd8d0ba235ea05fc05f0173185c22c941f0e2a533c29b93e1004616140288799017201c405f8016813b02ac04e42978bbe0a5a2c0d10307a61a1a2a3c6010bfe2cd2290cba30a422d3a263c55902b5017e32184c71b2a138c2a3805f0dd6131c6ab84710c1616045d08601088a098c514848d0aa6226c44e907f1076081c83194ed01ea062c06381610b9235c405681d5028a14f4207871f06b516066ab84710c160f4c5d0451f8b9243d4740829789b202b4a4a852b021e042414b44c78dd6182c271854700be18742c087910ff6172430b8471040650fc07a810f02121fa42f78585040e047c00b870f20fe14e42c3889b098e13840ff851f19151fee30e820301ea1dd469d87af8c0217fc5cc479188b2138c238860b0c3a1e442e48617040650fc07a810f02121fa42f78585040e047c00b87c70e1e41fc426853900d6226c49d84c709c207fc4d4851f191d1e4630e820301ea1dd43c28d3a8b03138c375854700be18745c685810b921dd42f790f528de)) (q (ReplayFast.packedGroup 6 0x23ac1b78403276e0b2434b8b0b04be20ec16a815d21ee431a0eac62911e6228c0bf41ab84ae2fe2024c103009205061088b3a82231744605821f0aa64412024c2110206151c30e8111090a01242e4947f183a1fa42f7870f0b0e170c28c82b71006228456488990402154c18440498222121410881030a8e116430e87e9028206ac1b7840308fa0b24a398697161652f43cc81d50092097c718892e80930dbc20193b708fa0fa416a87a31e72005c5508049210a09bc5db41d588b2100c16494730f320dbca5e8b0b0d2e4edc23e82111d0200cc0d684d3002e43dc94e91e504fe07543d18811125e16d455088af180906ae1d98bee8283151c1dc8463183a303415b880311420ecc1e9889915960304356877918090446108810317f24c2456481110c12060460e41118422307c108854717f64c244048acb107615643c841038282040c0d583990baa1164088880d170209ac1b78403059206b4166411187720994017833f022109962ea8345015a1cec31e802380461dda0d5c1031736050408187f704ae2e32081c1ab0206119c2258d8d04ca34c41b7840308fa4aa41264265828206ac6c69461017235fa0d5c10308ce112c0a08303068e120c2e485cb0ba2146c0d58a8107d506ae21082fd089611642838403035a099416481ab03a9141e74085071a510bf601782fd15f9146e225821106060ee40c6889b02fd120e3dd842108ce112c300860b03be18a4475956704690d1e21083ff288e1a1c28d8b2482070d1c0a082570906172487a953b0a362c14017862f067e02c40818eb88a373a04283c7150e0203140868507002d120e23a860104ae182c46a93b301ea1c0458243478282359412bc459081a29fa0a0c14104ae0d1a1d6cba30e622e521a3cb9b05cf119c30585ff0a3617541cc8baf100a53120c6c6010842119c0c6821b0709095e0a0830306fa095c12cc4210c02119c30594c51452226c44e907f1076418c103815d00ca053406780cb02de040440d882884af050422c825707fe172c1d68da11b2a09646a0836f080611f40d6803305920b3640894dc84b32a6c210860108ce110c181818d0499095e233860b060625d41e985530b96120a0a0c141173605045c69309081a11e4017833b17562ae401785ff0422156410088e9175e06ce83d907f0bf6392416582cd04b2095c0358735076105060a0844b0c020d1c1738d511b164c2423c8b13005e4dbc17e833b107206cc69742e78c1606041738b14868f1804305830311aa18a447488eb20fe20ec0ae94a1019e2c549848d5514820d1a0a0c44b0c02147c0a08d611b424c2423c802f16420bf419d936f29fa35020a0c60b03020504173d30905cd05062e4861d164a3d049d1865709b251bc0a0841a8a3f1804305862911d620eca50816502ba033c474907f11aa0c0c28f93091aca294c054451f964a256c054451b888645ba241c42108ce180430594c51452226c44e816902ca41fc41d9063040e05740c5800701ea298c3988a8087ff112c300916e876b2b8c9848c82876718242348580801f182c31488eb11d2077c17193b32ace223c032800e87571eecab343098ef2300a173c51f2a750b5e30b828d0a9613646a642878b9243d41438d6484c30c243aa417f8a321232097c1b3170100ce12a91de805f00bc22c81ab0066060c45994150f3e550c1d99025076a0734477843106e2165ca14804b012d00ce017861d00664274097952f05ce3d02097c033005e11640d5821106064ccc564860b0c5223ac41d8b151572256c5718afd0dbe0574236816502d20b5a054d4fb000e4fc2019d09d025e00bc22c81ab0066182c130840d14fe0eac74083c302fe4e042aa8559015235da1e1c0a90f250eae179833107331fcc5d043318c164e349c088390ab241fc6ca90bb1a810bce1798c9c82ff3a040bf4261825e00cc0b98e81005e098405490f484c300bc097803302e63a04210817f815217520b9d53b003210843f94033825e11640178085042251fc5e48b3b1d0200cc066938d17f220fc2068a7f1046098409b412fa13a00bc22c8085025e3a040b9860b02fe103453f832d11d223b445f839911aa2d145d5855901522e4c1988bae873305cc305817f081a116453f832d11da22fc475883b11d204bc740802f010a30946538559015232343df83318d9a144c268866482ff05cc305802f08b206ac19888d50f0a2e045a28b8d08da0fe40bf433182e606e65aa8421190505ce0978e81005e11640d582110a8e05cc2068a7f03720984182c62d11d620ec9b78b3a84c315542ac80a9180105ce2a38f2302e618245e58bfb224e2cf2097c02f08b206ac10882610c160c1446a812f081a29fc19688e920fe49b2196c62d0c5215643d7412f803204bc5c08b4507f22e32182c261005e11640d5878518fa3274236902e83570dbc20181aa84c311640178085042206e4182840d14fe098459b8c11019a156426b430580320986303826085e7172c64b42e79d0202a6054809729290b5e171800727650b0e24194e284c3235459d41b984222f220d5c2c929e105ee1ef82c280672cec5e486e3184100be017840d0066271c0d5817b21ea136405c865282f700bc20681ab160a00bc206909d035605ec30587f1171906ae0bd860b00664274017840307e6119c0d585c903722b8c221848b0cbe) (q (ReplayFast.packedGroup 6 0x2be4302852482db1fa43e387c90d2604f20a7c16b126a20ec46692b30afa031c25c8538827f16245a7410d8f522e02082c2110089005e06287fb021a047c97c8016817f2ebc5c0802f83261bc2007c47105c6063c9d980fd0f76003c8b34023805e370c0828601017e0df4011804516750416017879f017e0df40c1802300be011408285c90b9e165c2618c02820b04fc1be80bf0046017c3038045017a18a447988a3020a07fc5fc413f86fa02fc10f410586fa008c02280bf005e02f4ab886ea817f0df401180bd005e017c4c48105027e02fc2e7814f02da07fc44d907f2176447c694416d8b3207620a7c37d0046017c09f80bf0b9e00bc88f8c8c827f0df40178dc3020a505437f879f08b2008c05e847103be060c2f68601171a2d5415e81ff08861dac44d888f044e4d1205fc37d005e370c0828989004602f4238857100be181c2cc93b30c520b8c07e88e911d623cc0c9907f1076228c05f81ff16ee0f140ae80cf03a902fe0178dc3131202fc5a4410586fa00bc4c494150f3e008c022840d1bce5144218810529c219bc4f18310820b0df4206802f2ae20e7c4c4879f004602f4238818300be181c08285c90b9e4a940d98205108e41fc426883b11d224ec09f86010fd62eba09fc02f2ae20df41cf802300be181c0a0862b03561eaa082c1050c024ccc9a8907f109a23a449d862d0fd615645d6410588e2181c2cc8e1b05c62c640c98277017302e463e402f86fa008c0228105005e427459d4105a13a1e141be802300be1664017909d0732041405e86070c5223cc451813f03fe2e3209fc02f213a2d5208dc1ff27b61eca082c37d004602f42388459005e017c84e8105027e041c2b9878506fa017c05e8471020e16641cc843901ea0b8c0c58eab25161af4a5141078b320e643c282e303262e02082c37d0046017c2cc802f213a0e6405e81052666494c07d8438820b0df401180bd00be00bc84e85990732386c55c402f86fa008c02f8599008a0414a3f8dcb11e6228c05e823503fe2fe41be802300be1664022810528fe180401780bd027e1baa082c37d004602f4238805f0b32116408382bd089605b4201811b020a54ec0ff8a29113a05844378b0b044e0562082c37d0046017c08d85cb02da100c0838459005e166405e813f1b120414a23411b820e0df4011860100be372c475883b02ba031ca67811a801f1e94007411b86fa05b420181070c02008c02f8dcb11d620eca508161049e1e2c30e8599005e02f423882e30316053c0ae80c711e6228c0ff88e920f6046c29c84b90af505ce13b8d6082db0df4011805f0b3201141cd810706fa008c05e8471005e180402f85990c3a372c17188eb11e6062c0c9883b114652840ff816102da053e206814e820f0df4017802300be166417980bf017a11c430082e30316181c08383d31905041e201836f08b24a84755928b0ae61b143a88274817f0df4011805f017a11c430082e3032631f2017c37d0046017c3038599008a02fca3f802f179102fe0f5837d0046017c2cc80bd020e05cc40780bf1609041e1be8023017a017c300810704ae100c1b7826e820f18040f5837d0046017c2cc8045020e51fc6e588e911d641ec41d86b31011041e30081eb06fa008c02f86070b3202f42388107037205cca938dcb05c623cc0c988a303fe2bd20b9c60103d605cc70d41b9a4a618040f5837d0046017c2cc8045017a08ec01181b904cb0d7c3c741b984ca0df401180bd0372100c1b7805f04df11dc22585990c3a09bca2384011e8109be3008dcb1c3623a49548b2484cb0df401180bd0c02017c12bc59905e6386c57141b98c0207ac1be802300be166402280bd037208eea3f86cb1b9623ac41d8808846b0df410fc023008a2f220dcc6010b3211c408381b906622bf20dcc6010b3218740c982e306623d02083c4710b320bcc70d82e303262b6a052c243180500be46a8ac88047008c4c480a5005e1a4410f40a5804600bc10f81b9020e02ac207834508b222cca0a8de70ec21da438887b508620e4c052421f804600bc98485f483b3447c16c41d5840e0814032814d02de20a425b8a2b0326291a083c33d081e0dbc12a8323276e47ac00b810705961bca0dcc9c7004506ce2e4818b2a4225b20d5d38d0ab22eaa0c3c2ab05b10506315806b994e1564571402f80461e7c0c1802f081e061c6f39451076210c41b98371047601aa081c5cf172502e66a18aff03022e0a035c0d1012e3e1a024c1d9039e1724aa64023a13a08440248023179100ce26c866c804701240358b5505e61e4c05c8257006606e46418c7d15c6119c2228345015a36c41fc8c250e76008a05cc04900d61e4c22c8e8101720dbc20193b705921a5c0d68811002d02e6300804900d61e4c05c84210ef22b8a05cc04900d631f42368e810f2617243058c83076a4c2420683c3005e0cec30b84d90b7e137c0c58205291621342ac893b062a32a2035c04916aa182c300862900d601241818421192e27a411a406b8092182c300862911d2320c6559309081a11e4017833b036501260818141009208440818547035601ac10881ab28fe3a04019851910062b2438a8701021a1df2019c45908060b24a39879906de52f423e8033035a00bc13f83451c1624ba035c2110896116438a865727c21e64047921900d602e4060862903aa) (ReplayFast.packedGroup 6 0xda40cc40bb80ca1d0c093855d118e242c40d84430016040411a80bb070a191211ad07b265e2eba0a2c111001e051411a827505960adc64c844508ce0934233860b20fe41ec83184d50faa168c390918519210b2e0888145001e09d415b844508ce077c09382cb1b161eec17382cf19a10b9e53684450c02119c30583030eaa226c44e907f1076418c10381ef0d4e07c2165c111028a003c11a8275056e111430084670c16077c093875511362274514907f1076059c0b19063040e07c4165800706060f24101944685970eac53c42b788ce05ac514400b80ca1574463881b1062002a13ac235004609d463685cb0ba231bca4a8c6a84eb1114305802304ea341c68183c904b109d63058235088a119c09380230b96174413a825714520f242bc94951a1d09d62e885cb004633f4a4a8d0a84af111430084670c161d5444d889d145241fc41d816502d2418c10381f1000e2864a4a8a1a846b111430084670c16187c171862907e6062c475883b247a07ba0a2c111028a08d45a685cb0ba22d3ca4a8b4a846b04440a284670c1608d45ce8755113641fc83d906309aa1f542d18721230a2e5a11ac2e70221082e0118b6b0b9617445b6949516d105160098257028904460098023022208d410581dd088a09d461087bb08d20adc5e082cb179e0b3e0ff82bd11362274514888f10de0e0c0ac42cba9de185ca3f42b788d21824a0285cb107241ec3ea8721230a304a088c111046908ce3118a2902d6302c1198bce8223004c15b84410a8e082c1658c0f08d204445fe82cda92a51fa165c013280a172c2e8883b113a4d9c23484c1292a3012105cb350b96174410542b7804609d65ef85cb0ba22f84a4a8bdc84172ccca4a8b3683b323cc4518754801f17240098023041607642e2936d0c5223a4475883b0b7a003c5c683d501d1003e83d907f0b8a049c0118bdb19de2d9c6348a15265e4fc4a7d86df02ba112c390814d02d2001c8c282bd19e20e1400741d98b92076412b826484df23cc451806284cb004c2a3823b1842374c475883b280a303211dc0131675082e2e481270026008c105823b0b8a4db431488e911d641fc41d85bd01721eec0ef8475171a1124a0291e301d208746a8803902c609dc054423b8476172412bc785049f11048b7423b8b9208d6009854707663082113c3b31679082e0118cf503b3172400981450c0211148b781038046040a0a2c02316d62d1c3fb8b2c820b02ac1aa814482070ecc5f440b9966250145f940638882550202cc0592546162a009c0130346018c0f2920d003201d4929845323ed004e009930300c5004e00980630172040c08285550e2a4e6c64641058026494c08286010206008c63a84491956265c641410596aa040e00992530172004c03181030aaa076408286e3273a352a082c55500c607940828b9283b3004c05c81030aaa018c38a939b1af5041630d9501099615241cb939a8207004c05c81050c0e4e045c686072702018c23494c511421c5444c939b020618b20dbcb8d033b06e45c041058c0e4e045d740b98172068c57140b983462c9408281a3157202e40ee81a31bc224d433b821115d502e6a4e8afc80270bb400986070b32068c0ce8601036e11ec30d8211293a422405c80f503b21dbc0158d4083b32b6c57d82d315cd06de0d1861d04220e020cec0130c0e067400986070c36084484b804517062d246a08b7716b2111c1e4419d88f6186c108949d21122e0c5a48d4116b203d416940998b9e2c3a009c3b900c6068c0f280230c360844a80826508f602640098015099a0dec229843d059e1be429b418380462dca0afc4a309f6129209fc46507a503ae2e78d7681af0f246474093a73e03ac0ce809301ad03ae240820b218a05c407585f702bd018e1768063027e18040c18def0422011422481d9036e18241138c7f196e4e349c084731072155483d83151a8d089e304860108d21b8c63084151136435c83d8555062a321a0dbc2271aa9060e09f80630346060c11a8609047632440db93808477527411d829518f508ee9c6883920f6378469842359b023264303944711a9060e1088045027e077403181a315d22c6c0c18ade844f32648358cd483b3018c0d18b14827f2e6c031c1a30bfe04fc11380630c120414a028839107641ec47583bb260218ac10881b71bde076418a8473197d07666f790f4836f006403a8b1b08a61564a0c8d9480c717fc01181d9107e20ec411887311d60eec11a8449042208ec1278def036e33045838c8501ea0af406682f1026604c416d8d630aaa02141148d4d187e177c031424f803201d48d2423b8046076441d88eb077608d42ff823b1bde359211dc449193e337403a8b1b1a720af4719836708d619e211accf71bde343a113c13f042201140b5822708d228a2113c045280a20ec44e8445082a339a10fc46913950766a028af31bb631da09fd49d03b204fc6f78b8c827f084402285ff03462ebc30483990c5223a4475907b027e087c03a8b5d16fa38bc33b421f9bc22e020ecc61b212e084402281d90be217cc3048b5717061c0c5b241d98422011410f8441090a068c246889d1076226c83d8227003217fc0ec85d70f7d089e2ff86070b96076210fc46508d22d920ecc44122050756204935483733784838849083670fd45c041ab821a2eba0c1d49d162e))))) (q (q (q (ReplayFast.packedGroup 6 0x112c36f815d00723594a7d811f829a02a206bc44901d2478c0b38163190a02a683f81df0f7611d410e80a880cb000c5c6400f80262fe4001c0d7194e002c007806502ca035c5d58023023e000c66c8d0b0196365a08fc5c90b9e345c08f816f815a130c884939b0a56036408e829903e1047e6bc80cb1991035e0b28065001e002c0b78199088a182c08f80d7292a327c1e48c6281af111430580d70aa6098a08fc4450c1617242e780d7015a130c295910909ba036408f856703e1035e06b8c5e8333002c007806502ca05bc3008755113a20eca7680c712ea154c22281992212182c1e48d7a82df2d543aa889b0c1617240b781d9040614820eccb6507ae2d720b7c755113641fc831907b02dd05a6222816882cb059400781d9001503ae0758d9483b307641568d9483b3173c06285c91aee02b4261939b0dda14ac38d870f044e07c20b4c65f0b4609a20b2c065001e002c0b2830303320ab464e83030b92008c2e78c751956063463e8c8d015a130c0b491088333111430084670c1615c409382590eaa28a444d889d02ce058c83f883b10de418c10394ed000e086c10b815882cb2d540628065001e1724005802308861d5444d889f20fe41ec434906303160594156816f1746066499784d5209e1c843d1854f053215342fc81f1032a2e447248f27067a2df424c8289079608a4366828282df168c26a8bae82cb0ab45ba8b6d0b461352032c00f0016004c0328c1d0476004c10180b7178612ac5e894c5113641ec4d48c14816f11140ee80130046173c5e48be70c462f5460194c522122274063852280cb004c60e800f0016004c0328105016e11a40098c20820b004c5e440b7888a1804a62889d107653b406382ab018244142a9910918050196009806508d22cf2032c01300462cb4220848d113641ec59e80c50b9218243ea8721055a0a642a68b3703e2173c599400f8016049c0118105001e077c3058467016e05942f6860116c225e45a98b71057a1c0c22194c51a82226c44e907f111e21bc831820706d2019407e8159045608a41bf84990e8a02ac2048e7882cb002c082800f02ca02de2338571016e18040ec844104de1234316889b0aa641fc83d9063031605bc9988b6283b315c405b86010c16008c5a384e308860f245ba40b78c1634ec1d4862911d623cc41d88a3016d0416005800f020a076410f42278aca009210fc60117550766082860116aa0414300818308ce53140ec889b0c5a41fc2a99063031605bc0ccc467298a226c83f90630316154c83d80c509aa4cbc3d187210a9e461414c854d033208662f281f083332e44018819883e3538c26e80828333514c7938b7882df0eb45ca8031015a130c2f29109170605a629584dd072104162b8810482cb093c0118b7107fe31ca082c60b0c5223cc45188eb1076119c1718d3b016f1d54127806500461a244e8906529da00e40a6816f016e0b1a007c013001e040e3008b3a801f002c009800f0766004c60280ad098617949cd86ed0a561c3c149802d0532164205dc73729d9003e009800f0aa63072007c00f0c0208ea007c62d11e6228c475883b0026008c081822720ca53b406385391be63d641c3848e8017002c00780bb1b06353c08294951a8d041627490f48177003c00580ff0b960a1c6ab400f801602ec07f860b0b8a003c011862911d620ec0b28cef170e31fc07480c7020a30e4438822925e21c5480c4165801602ec07f860b0b8a18a4475883b00462e34a028c6902030f540ae40ff80262fe205dc0bb0016004c07f82032a7503fe2e28bf91aa6182c31488eb1076008c5c6940519e902ee00585c5002602ec07f8bf31aa2355423a81011a8e5254a9d4145a0fe41ec088c2a529f504062e785531a9e530473540ff8176002c00980230ba2172c07f8101292a355a080c5b31a9220ec16b40ff97e21de45fa40bb8606002c2e281270026008c05d8bf90c1618a447488eb20fe20ec0808cef148231fc07491e3019e058c07f410180161714011801317f2182c31488eb107623a483f80bb0606049ca028c69142a1b7c0ae816502d203fe05485bc81772e34005c111028a02ec00580d3056e325a069c02318e9002e05d800b0fea0adc0cc80d319a6032e08087bb088a1804233860b03be07fc386889b145207c483f907b043a059c0b180cb20c6081c3e985a301fe0edc8ea410183be09cc0c640d3888a18040938345020220e444d81f1004e031c0698c4a82031114233860b20fe41ec83187d30b46119c305907f040e418c1818743020106362228491031a226a0ccc2b71b19002e05d80231a0a11143a184670c16049c3fa85d10b96002c0ff82bd113625d4514855d20fe21d40b281691192231c83182071062242c03280fd23aa12b41c282190c9e192c395830a80171fd42e585d10c021d0c233860b024e066410f862b296a111483f818d001506660118d1a80770fd401d4101a0f601940ef87bb0faa1f4c3548199111e04041c2836b124d066615f82c1103d02ee5aa87851736182c0ec862b0c52060c3a18467024e0eec2e8855d118e242c49080bb113607fc2488baf0016213449d87d50fa61aa4326400b88ce182c831800b040d02ee30581d90c5217443a181270c56157446388310776060c221846720fe418c103818b00ca02ec15e83ad0203077c3dd8385111e) (ReplayFast.packedGroup 6 0x182c83f907b0082081c67c81950df502be088829e814b001c001801300462b2405785590aaa02ec60e80a5181902ee22f81e3183a15c438a93e10a6e1e2c25c8699027a0064a3f857a815f2f9c22180af08be078c065871527c214dc34c813d0032308460684690486123405d92d28197117c0f1861d0fd205b49829365003203043878c1d184230341e481b902fa06140168bd517da07dc05b80dd10a902ee2e78c02815f17fc0da8c20815305f4727853503ed009e0e58ff6800f4d24001c0a9004e001c00180bb1aca03d438a860127e2211c641883b232e0572054c0071ac2009c3008007000603d400980cb015e2ef40548add0ab2151423a8c848177001c07f40af804e000c07a82f101961804003801326da02bc58280a9855603d408a80a901760b649d940af81ea2b0408a80ae8197001c6418027000e000c07a82f1160a008c0098003000e009c07a8cf5022a2fe430580cb107241fc05d8206819750146a940bb88ea11c466040af979a0b4c5fd40a98212043c3728083098617942b38592802f0cf4191801680cb075c0e785e5031100e62c28296804f2e34003c007015e182c00180f508ce081c83f889b208d001e00380af0026009c06c8aba804f001c0018013004e526c05794cf0071009e0828007015e18040098023004e2274450883b113253b49b78649018e2b148848ac305563afc00c402780ca004c00380af000603d401180bb004e032c054846915962edc28c855521a63012054c6010151032e30080cb11d618ac31680c10e760aaca37957b2325032e300883b26de2b2205dc4450c022af4066936f298a449c098883f083e118cabd887305b62f642aa827917ba434c5d840a990062b22032c013000e02bc01cc0cb1591001e0578003000e119c310400780262f2405d80130c46019405780030152043c01c801304ca51fc30b80068153180427180a903fd02de0cf817480cb02bc2228003002604540328bc717721194246889b20f626a45e54065822a180400980230c46531444d889d114241ec41d889929da031c080823322120aac06080650c52307405b89a917a104065f28be91352138a05dc115000502be00180f50476182c233820720fe226c40540078e9e533a001c0071906004c003936d015e18040018bf901764dbc46a9381107220ec2aa907f20f60b5c00c81111ac902ee0018007160902be5c68007815e001c21080130006008c080813f179611a42108023177611143008997145212342aa816b113a2efc5e0883b017504fe21086011006449c37186230a322fa439d936907f62eda080c013019603662108bc88197108430080cd26de200c893883f1076118c1f9882311d630740c08559053e181c09b85c9003202140eb81ad17d9001e06c80af000e119c2228601091a02a644e883b02a1001e00180af01b2008c0038ae515b22b8430584450792119c3008a29091a059c0b1889b113a02a417540078046040409f87bb08ce182c222860103ba45bc514848d0196059c0b1889b113a41fc10e883b20c6081c00394ec827f119c3008b230eaa22744ba8a291076154c0b594ed16221cdc58b41018c1611145798aef0792035c12c85cb0ba2095a06cc01300062b22057cb5501b208ec05780030eaa226c450907f20f6226483181010bfe2ebc2ad84d50c2e00642d1862d0aaa1c5439f41018476000c5d7860b0886119c8818755113641fc831907b09aa098408040d98476119c0578003004603645a98b4716ae1564220848d209e226c45085ff20fe41ec44c8b4d20c6135414f82ab0201036611d860b015e187400187551136228483f907b1132418c0c580d90fd246c47c78363175e13543d181d5033a006415594950baa0cb2080c5a30031036644d907f20c6228444c907b00462dc45ba829f09aa172410585a307ae0062057c0031571003e0098ac880171c9c11640038026003c9b68003001602bc1558c8300da180416c862911d620ec08040af971a003e001800b001e02bc0a3813f00db02b426185e522124e6ca79852b01b201b42b28218827f1114300814d027e1c340a8c3d529d904fe155860b1b3204fc2e78d7a829b0aac009862319ce336c271818d0c02182c6658cb51d7e173c474861f0876156c1f987210bf201040ca854c828f002c00780af0556004c3118baf16c62e840118b550f76182c0ef8443057a07fc44d889d20fe41ec10e888f10de418c103932f09aa05443bf8159032203f43948727045a2dca057c013001e188c001800b047600e605782ab0182304c5ea8039180501960608065182902be05684c30bca1bb4514816127361b74a71406597ae301401cc5cf027d003e001800b00130d146638149028e026c1c8863c800700240578003001617240b78186801302bc0078003024e01943008009029a32f40b98d628013182c300862911d620ec01189d718d2317407491e308e200e49d982e301fa00220a6c127001e019406b80031ac9035e30586010c5209dc06740c3853204748bf40af81ae003c001800b0b9218743f482ab05b2030c05684c30a621bb44ec86e9067a1ccc0a980ae8187030c276411f8bc2033e474907f29f623ac41d860108961b7c0ae80cf023d035e001800f00ca1804305862911d620ec4748303024e008c0a680d718d10536475883b11d241fc3008303024e)) (q (ReplayFast.packedGroup 6 0x28e0138013004617fc6dc8ac90c5223ac41d859f15e62bbc06b8ab080932da467e8aed17ba182c0c04039811a1b3428940278006494c001930d01fa03cc05d8039004e000c0828049080e10443358d890d0e180422980232622028c0678d270fae330a067c55314d2334a051c6010c16049c1818341019e4bf431585531881012608280f30176009c2e480a3015a0fc402481ad08ea5322051c00308a64cac079810501fa02ec01385c900461a1c23a80490156028c08484771c2e05840c486df06ea4aa441c40498c02182c02481d702c2062c9af86de8213172481c86ef262209b4625410581fa2e6a080c62b14d2033a07ec0270ba203cc05d8039000603fc080810501fa0fc2082c4110cd503f6a02883920fe062c0d680fd29f65322080c039017603cc01385d101fe2eac5d7800308a6182c0ef8101080e10445c08b4518a62d8c1a092fd0006077c5c08b4518a62d8c1a0802322e20a2a080c44726560fc45b181ad112e0d9c5c040ff9726501441d828d1af503f6305935f280903ce0098c0d0006114c11d81dd017600e401380130ba2307460180fd1842182407940fd888e0fcc203841117da1a0c08540f3888e4cac1f88bd5035a225c1b38bec817702ec01c80270006004c1cc80f31afe173c6b485c9288e0e6c0a284071072201cab240f38ba2172ca028d711b2a20e4056907f20f6511c9f889a901ea336c1a081488177009c009947e815f2cdc2e58b348073008c01380af1a0a174401c8cfe815f008c3ad8d0c8103182c11c862880c717ec6e740278006494c001930d004e049c01180f300c602bc5d5406380c6009c079812700461e140578baf0006008c05d8453068242fc9888b4504523fdc2ef8b930dde0202079c027024e008c03c402780064c34009800308a6018c0138547080e06b499583f101b3308460e8bd512a2300a013c0230026000c5f3844708a6308459d8c0d183a2fb430481dd02d60d9c44b8bd5068242fc9959311176a1a0c0138b7e8073185c01c40bf98421acc609409198b600bc61b406380064c3400192530006114c011806301221e1409380af17562ebc0548407265602ee13b8b62815f182c3c2862911d620ec2ce940501ae3622054cb9b017e2e82048c12700f3345c5b980d71a35018e3c2800308a6004c0118be7181a304c60e8b3b184215840a793211bc22f549968bec80170eec47588cd0ac2008c2bd857d07160e3403c40078b963622001c0030016320a001c0230006001c0058063160a078c04880af241a02a2057c0190776354c1218d4b05b2512a048c0910006018c009800700162c149b688e920fe41ec10480af27e24cbc07a8721230a41ec99787211bd21e8c83f94fb03164fc407a871508be078c35f8cbf299e15349b4847d1e4e14dc20e91c904ba097c1338772815f002c6b240a988be4f8438a81e3027a13149c240638c3a1fa404880630026002c9b680070006008c98293650152358438d86ff03c615643168d6508ea517485e8721015e17242cc953b05b232fc0be8185058502a60058d6100c60244009800b26da23a483f820911da2004001861d0fd24c1438d86ff26ca117c011804f000e078c2ac875d0eb21a843908d6527e21c8c07b80f9015e41ec6f487a320fe53ec0c593f101ea11d42cc818f0d7e1e9467a8a53197e08b4793831324523fea052c40905690246009800b17f1018e00580071609002e0098003000e002c052809100c62f24233860b0152090c0698441284a550444d907f040e03d46338c8d0832155496f80188153004c00180070016029404880631792119c30580230c3a1fa498280a900320364a12848d113641fc83d9063040e42ec0c580bb02220a7c65340a58046002c03180d90026001c0488bc908ce182c00181e308be0294aa0889b20fe081c07a87870c2e00641dd8c96814b008c06c81e30c3a1fa4aa0930526ca226c38d80a481b3110463a40a5804641fc83d80a5015f04f400c40a5877632540578c9880c7002c00988f311462f24005802300c631d2048c00b000e2b8a005c0a5000e000c0f180230016024490680230006001c052800b0122182c2338755113641fc10380f51142226483d8443284a0364a608cf881b30364a4a868681b30a7c9808d8b08323352048c60b08ce1d5444d907f040e03d4831818b1142226483d8443284a006485d809102fa02ec0888cf9053e18b43908555053214a466581db1aed02ee0be80bb0b92173c6738d7b04fa094205dc0f50c3a0a7c3168555025a02ec12185e502ee1fa40508eba817735e46668d2b299e53ac05b80bb01d902463aa88a111320eec44d907f2176182c233820701ea418c0c5889f10d241ec22194250122044426a8cf9053e18b46828cd31b1234c43d18721025a4da47938c4b049208a41fd828081230eec6c6400b8006078c048920d014a119c221824d0046001c0528019000602440be84670c16077c221861d20fe41ec8318207031606440c780f501b21eec36784d519f2087457880b70f4e1e940fb80ed018e037405d8aeb01fa002c08d40d9800e2c9205dc18508be215412e80bb0fd215449f091f31e4d02ee22f93050e1e03ca048c0a5000e000c05d80910eaa226c83f907b01960e8458b40cb8c164c04a9785c7164902464748b250cca185c04840bb8886549c2938b148083) (q (ReplayFast.packedGroup 6 0x4cac00e400f80060194005802308a64c4403f80790c021bbc093860b0102316462d800f188d02061148f6725fa12748b982ab134101e6093839f00f233fc2e782ab1a1901fe377839f16e62d141cf822917562ebc5c986cd0aa63fe411783410e4a2d8a032c00324a6004c60e80650006002c1cf801318421824564818116750196032806b800610441a8800b073e008ca70845308ee11e400ec06b0039019603280030016114c01c40658046004c0018be708a64c443778bb518061a0ca7a8f5c803b02ac15c82af0d76439c00e801100fe01948f786e680d7114c8f78247002a027201cc0ad0bca47bc2618dbe8067300c3778f311ff1002e0058c970006494c017c00b194e025c01785ff0016004c01c8ae30f260bcc2ac8cab0066080201cc0130006020404b90cf018e1144017860b03be17fc0058ae300d627a465584c704021eec23a897318ce23a47f793b30e4642fc83f80f7184a135c046808b191a19cc0108561031e00e4619409781024c340014081801600bc069809701021124a0280a310721e4c33982f2812f002c655408180162d5201cd3f10a6603e425d40378892028a017c0131792002e0058027a4a6000a005c027001600bc2ac8d88805f00e40138037005e000c8678023009e002c0638ec508a2334c85f9279189500e600580231a0900de0058013181900be00192530026002c60680270c1600bc0408b99271a235401b80391071020630581811735009e013800b162900e60a286731af900de0c093810aaa359a017cb9d0302362a007c5530201002e00192530072009c00180130046003c005802f006e30749a38171219e114c6d080810b92172c01084d9083615a425a80a1288502062ff860b219e031c9a3816108a6386c3148ce511d223ac85f867310de233462c802105be158437f829b0afd00de00780b10ab2000c00590cf018e17fc0098023004e00e410088ed104604cc07c80f7026e23ac46688e9098e013c017934702c2114c01b85cb004219cc6738081012d00de83f81df088e13a42ff9279012e1eec23a94fb043a02a42b0818f0afa00dc25f40b1801e156401180130006009c01c800b005e17fc6108609017618942e4947f0196104405881a103ad032e0098023009e1a0c7ac40bb888e433c063934702c2114c47488eb20f621bc4408df717aa42fc5da868305be0b6c37f8425267a277a017cd17219e031c9a3816108a617fc2ac8be7098e080427188e911d623b485f88cd104604dc0178132815319cc010402fa0f641fc2ac85ff1a362884616937329f64cbc04586730d521c8c01085cb0ac2063c17d87a50afa0f7c34284b08017003c0098023005e002c60e84470bfe2eac9b780a31076172c6ca828d1b41002e00785590176182c2ff862b11d620ec474907f030200e4384800b26e653ec2e487070731002e00785ff01761564305862b11d620ec474907f0302008c0098039005e1c249f880f70ce6182c2ff862b11d225cc39193730d521eec4be88ed1002077c0018ba1015215843d28407112a002c86d84f08177003c00980390ab217fc59d82f10d5603d4166402f9a2e2f9c305818116e5003e0138b210046000c013800f00264d1c8678ac915e205c401780bb0822111c30581df164a2bac44b836506ce03b457e81a908ee4b8a05dc02f0046000c013800f00262b2457881df06ba29c456a8b2515d6314c57e402f8046000c0138039001e004c5648af1009e114c30e90bf005e2b547a08081863e4bf2017c453217e433c9a38171273e00bc58d85df15aa08a480f8ff7093a012606e82ee805f114c85f90cf268e05c49cf8ad5164a00bc57e8a71080e03b405083ef29a60f04745400f804e003c0248ab9088e187405194051e8220e441d88eb019501260118af0801f009c00740398026020402480030072008c0279253219e031c22885ff180633fc6bb860b098e1564665862b217e23b43778c47104608a497e81371eba3d9c24e9174812308a43668f5c810301240018039004e02049a390cf02e2031c2aa85ff0ba2182c31288ed10464df4474907b20fe1944228861d012e4fc4a7d932f01ea062c390809101da0cbc2f492d6812315542ff85d10c161894474907b08a2194406388ed10464df404b932f0e4241fca7d818b27e203d430e80ed09ae0cbc04280210bd2024420381d6812f339c85f8c5a8103000c929800300724d1c011804f0092174422885ff00262f9c001801301b242fc3778f31176a1a0c046901703923a42024c027161e000c01c80270026008c027925315922bc42c693a30c164d1c8678171273e17fc31288e920f6114430e8b21164a03b413b932f15d61c8485f809715aa1bbc19782290d9a17a480b40398026008c01c85d10b96300c67f80ff044900e601380030072494c0118013010217fc024844717261aac0518576810317fc55b8ac315da112c04040398006494c01c40a38bfe02060b580808073028c2ff85550d56009c0018013004602ec06780f301ae2eac2aa85ff0c161894474844711d623b445f883b0ca21aac00187ef08f2155433284d10072204c9a7833b025d03ce2aa85ff0c16189447688bf11d620ec474907b20fe194435580d729f62e846f484750aaa041c2d38bab0fde4d3c01c8b4481af15542ff86ab175d033e2aa86ab16e502ee2ff85550609) (ReplayFast.packedGroup 6 0x2ec99940c18012182c6fb893b11320eec49a883b14d2154c001871f0a7a031c07880e90e7d003e220800e8133002401182130c0e2bf40c982e30cbe02641fc855f15a902f622a84030d2e02041b78b0b276e08f201bc0090b9600da05dc009011102d61fd8ad48163002458a80a30b4102ae0048b8d1aa6000ca028213014720ec1a94097861a000a044d06f000501160048bd508422d8a016c21300050026004861d00b21f64a0f8009005a1e3467a4013802606ba004c009008a113492987d9122e189a004c0450f9e494c022800905ca427433f860b089a00b43ec938d107241fc9bc84e308160ebc04486570f921f1c37f87990cba034415d841f04f6081c05180f52176461426d4045805a494c3d6402d8c3a00b402c8097005a011483786a2808b00b422987d9012e4a8405190cf018e4d1c0b093050dfe0114487931f075d011622382d1012e433c06387d9260a1bfc0228453005a00240af867d08f60af431382e1201a4de204bc02d0cfe025c3ec8453121e011401683af005a1f643e493cb0dfe1a8c06687132719025e016867f008a114c016867d005a1f643e493cb0dfe196a022c02d00120b92020c73b0e2a513ca8c833f0a6e14443b8402d812e1f6401692c50d4900b604b802d0fb20114020833f289d0116004809727ca1f64abb8045271a20f4441883f10e6208c066869b0f161c5422382291bd60fec20b839502d6354c9cd87c11a95025e3ca802d88ae494c39687d92aee494c352802d008a18049b7883920fe4de400487d928321a6c04b842f0fbe2fe4054c61b2a3210d204bc7d9283210bc34d80092a3210d430d8c20808b2e343ef8bae8083025c61e402d8012187492993e680131f64004802d015201043d6802d0fb24abc02240a9804e0d043fe8026808b00b422980ab008a0df43ec92a126924b8425392c10946028c1d786270cfe0d2c33e846103be11243e280a90d4502ae022802d0fb2244a022c041075e1f64020802d080e011496080ab014619f41258c1681571f640209349005a101c0228def2582114c1be834b0f8a189c33f86a303be1124051846d0cfa02a61b382291c0a0af4a199322814735143ed8d40808b002426d4041a4a600b6004861d00b201043ef802d1b31010630e80590012355c016d4cf00821d92004c7d90c3a002401692c100b100b605187d9234a02a43ed87d901464abc00493490b3219fc6a28c5b19ce1804235802d0f5a0114459840d0c4e511c25381931fde0d2c85d874d0d021a8a016c0a90fb6339c3ec80a3255e316c0048d451b7600b431340a98fb2028c8d280091a820a546d040a38012190a036c5cb1d2500b61fb802c8013494c004402d88e20cda004c7d9283e1f64051802d0fbe1c54036869b1af61e6c3cb85cf299e002429b80b50cf604ec673854f0e5e1534a298306814700b49a487df175e346c2cc87d91b1a511c749878b0d3502869cd8d4a805b02843ec87150f861e5c3cd9419085a533c33d80b50dfa04ec3b881f30059017e02f8d6481434d242cc87d90e2a1f0c3c5953b1aa62e342b088d119e9027666984e30ac2279a04bc7df18b502463b383d8808711d483f907b0086081c997892d0df5018e304860100c501fe125807e811b110497a407f86ce0fdc03f408b8ad6174a040c403059101fe236836c80f71f743a540798692038a03ac43707390196242874680bf166435f40598c8652b202bc59900ad01060878756807b079c211403989c632ba013c37d00bd00761be80bc802710dc1f1400f8fc22532005d2eb0007010400e80270c02002c0098003001e494c22991ef055600e403a8bc31636326c6448c9f0f8e1f242ac84c30bca11d43cb870f02561514a7c80248073003c0058003004e180400e925300260aac060814111d241ec4758023008220ec02c803d20fe32ac088803880b32eec5df873701d10106020800b001e0aac64e40418006003c01e80271d7e23ac41d88e90b9e004c0078bc9007341fc85d801d004e18040ee8003001e008c5718c7513d232ac63e93510892478c07481630f7611d44b993f1080e11dc0b380c9079a1c8c0bd401d8016000c0078023003a323401c8003001e00f69298ca68073002c155800f193a009c30080390c16154c31588e920fe42ec01386010072182c31588e900063864011800b003a003c6558c7d08ea101c02040398026003c5e44027801e000c005839f16a9003e0019253001600e403280270c02003c30582452212031c0ae8839107623ac314803d030236840a28d94807b2c6c0a28b248073008c001800b001e0076929801c804f009c01c80030016003c032839f098644249cd80c70dfe1c3c5d78bab08ea1794305839f1572156424490bd01ea1c8414c9479005a164201cc0030016003c011801d88a60e7c01c835108220072007c00b001e016401e80650c16000c587818111aa494c035c2ab01d501660138065001e00f430587b70c022c84592807b0c161edc3008b21023e2c9201ec027000600f4007806500160e7c5d58453175e0e7c55c945d16c6243c9a78b8128c20aac03a403d8006002c1cf8b930006002c1cf8023007a01643778bab01222d12007c00f00060d5c3f28f8e8013045400440598006002c1cf8182807b45c49558df3047e09048c8803d00b2004432a93c0801f01ac007401d8ae6)))) (q (q (ReplayFast.packedGroup 6 0x8c00384f308ea51849e88d23088a108404c400f805a00240018023001600d403c800709e602ec01e802f1662003ca3484690a8e00da017c0090006008c00383390e8601e400580bb060651849e48ab31e3a00bc2b6403d8012000c011800709e616ba016c0090006008c00384f30c3a002c03c8607006a00fc300800f287e3c743da8427288e00040638629037e017a007c03d0179000e004800b0006028c016400380d2011401680070012000c19c82c5006a01e40079041215a018c05887ec80c7003c003875b271e018c8f9847d0ec501a605d800f000e00245798b7519ee10841088be880c7003c003800900c62f9a016c00f00d601e40048003006a113c0038335005a3c643f640458176003c5b9402d801e346a00ec71906721cec2e0896a801f00240058045005a01e4303800f000e002400183350f2a0b1401a84530f6a007403486010e3e0de48268f13018e03a441c907b028a02fa034c079017606ac0004045815e003a00ec0bb000e00246d08baf164a18042ac862b11d620ec07480c7064d003e00e800f008a01a4004800300f200240dc80bb000e067457e8601084202245f690411a8101a60228009000601e401a805f0545011600e802d00f200240018045001e001c03480b10b9618040048f3f0842022460690411b1101a600480030176001c05880aa808b01e40048003005a02ec00380b10fe5003e00e8079007e01143038069007e001c00480030c0230846a28d65164a118c00790411b4101a60348007256a3082034c03f008b00246b28421164900b600e8045005a01a40038009000601e405a86011b9623ac41d80e9018e028205ac009000600d43da8079017604340004069805a01140038009000601e405a860100d102d60048079017606da058c45d016100b6003800900062664004800308ba00b400380b1a15a15d48f78797011e025a022c03f0c02001c004800300f2372c475883b01d2031c05080070c020112034cdcb11d620ec022c0e9018e109c2ba403f81762eba016c02d007e01e42cc80bb008900fe03c802d007e110405d878508d218240049102807f166401686090176001c0048003007e1174162871f0b8a18a4475883b00d203a406382ff29320c02034c02d0c12002405d80070b3200fc2e2862911d620ec034800306062e1c0358743208200bc05c402d80f202ec01680090c0e18a4475883b0176167201fc4530012000c16290ad0e3e0cd49c78f97007e47cc09187a0815f002400389990005028e3ca800681431c7c826409d852a2fb204bc7170c8e0b1419c89311f2d02263048469001d01e6004800b0191011614a87b5000204340228d3080db186c0f283a32a3238043c3406b801215d400140698012002c0018213156a2c04022c0090089001e03480070012147400140698012000c2d68006808b028ca02401d8012002a003c009001600740038bd4806f002405786c1165d001e0048003006a084c05d801d000e00dc564804502061c6430e87752a5a4e6c5f38bf918061554034404588e6181c0048b3b28fe494c1e98bf8806f308400ec007006e00749298aeb008a32fa02bd519230900760048003006e007430580070012084c38b952d28d2015c9bc907f11d251c40509425084211045b940578012084ca96946900ae182c9998ab915e22c14220916f02d201e405a40578c1600245928d65284a10842208b74806f001c00e845f268e1c549f0858f0a6d009e30b94870865007600380bb003a002400192530426009c004937920fe23a41dd8d5308422e6a016c6010bfe2e7200ec0bb0012000c592933304260074575402b8c2e10d2013c4e316c600dc669401d88e20024a30860b15fa3cfc0588ab905c61324578818b0f463aac1e98b04800f001c60e802d004e0074003809717aa040c0154027804e0322016c0071841009e003801d184200240018559215a1e2c01384e3179e01b417d842b1655009e015906f0a8d007656480078012001c011801d004e00b402b8f1d00124de483f88e90776362202bcb21005b001c00e8009005a5174044402d8012008c78e800906fa015c013801d0c1601aca308df70e4a24ec9f5889903160eec0168af880d70074238837d00ae009c0048b170bfe172c171818b03262bfc016c00900461874856943f0f324a2ca448eaa800f001c0168ce4805f11d43dd860b03be00242ff85cb0ac213249d9843b18661e9c07b86f4805b0024016806b005e03040038559001211d43dd84e30c16077c00180970e3e2d8c9cd8601199618ac6db85451cd6173c47488eb01f203dc39182e3013a1694299889480d700bc060800700d5027641d844923c6559c25e406b8012000c035906f0d8d01ae00480030ab241bc004860b0c5623ac46688e9028a42b43c5809d16c500be673800781824de4426893b001200bca2e800700d6180404b87ea80d717fc6c4400781820024017945d1c3601ac00340cb83d20492035c00900061c7c9cd806a800f002470d945d0012000c0038212805f03040658d19005e18042ff8bad012e362a017d379108e20ec0048e1b02b615546bc802f2212031c0748097175900be0048d8b005e172c10940cb81820024044c4c70c0217fc0448097175d02260048089173903060608aea812f002404b40c195e20304064c009005903065928b210182) (q (ReplayFast.packedGroup 6 0x1f740dc8bed002e2ed487c889b20f6184c08a83e48063110c97d8059009a00c46a28467018a0124a6a801718b50126307889b113a41fc41d9149040a167407a818b0bc6016c05b80490bee026c154404da2ee1f6402640599a36345c027c7dd009b3c3c34e403b8052010c0ee84430c4600ec5f38c2117aa183415e92fb183a1f746fb889709fe24d449e80f510de228c11090f9082e1dec5da403b8052010c221860f25f6016401d861322ee016c3ec804f0b3900ee9a684430c26013402d803b0e7a362202ccd1b19620f2468b4043975e2dcc59d805916c64bec5d587dd008611f43ee8469022a44440268cc717262d1411483fb21f21b3444d889f20f621a46f4932f05061e8c39082490a9a3c9c0d781c5138101660ef860d08d2110c15e92fb17561f746fb8897126a24f443788a302b20dfc110404fa1521d52024c4b3028500a6975802880872e040d986b080771f74306844100760f24669940507e61dbc021883880771f74306844100760f24669403b8c0616e2014cc75005232ac001844100aa00ec02780491792325c5aa816b0c06124c0f7404f80064b2402a4049a58600ec64e81b918f900ee3ee8ca68053000c97d8054804b002c01092cd003f007c981802500524d949c795770c7500a600f802913be1da43f44029803e009498183a50f7a4e7c0394025a606007c1d2845f001600842ef802526ca4e3c3338028804b002c01085df003e0e943f487690db6419c4ef80250ad21e048bc401fa6064d1c0058021009e4d949828693003e07240dd803a803f013c024957700064c0c19482dd00b2007a027d30300920ca49ab87e8805300a425487a08093002c01085df268e01240e395288093002c010934702e24e7c02490ce803f007c586403d800654aa01dc7a10ad21e0491640338006110460c8ce1136e367a011c0031ae9003e001802280174274005800f0076002c049803317ce003c837804f03ea4d1c019800b00be0a5463a8d1719d600f40e5911080bf00cc68d404f99ea00ce01987d922ee003a019c00f001600cc01dccc508f21f9c31993148067003c97d8033001e013c005853f007630840dc8bec8077002c29f84410c1e00ec6a28f0f02fd013e019800f00160c0c02f8d231aca14fc98183670c1a37845fc8d5326260f3c49b81930ac20fdc3ff85ab0b52173433a4033801e4b0c03a90cf20de013c03583630d0601340194075a0de433c03a934700f2119c220800b009e01ac1b1848d11360c4c0a281cb1f0501e6655804f00d60d8c97e8c5a80eb433c8378c83009e01ac1b192fd187901ae005859906461024076809f276e534c06d80a4801f000c689800f0b32004e00182a6801f003c9a38171080e1144005859903c613e49db94d306ee48c4090801280cb000c62a405d800634f2029c0031945011e498825508121394047403d8fba11a41474023a58a0b72007c00b0126000c004800f222e30641e88d3c801f000c007804f08be18340058007194200d4ab58c191946008c05b81fd018e000c39d804707e6019419f803c808f000c6ee889b113a41fc4378881226203d49b48c5504521c2c14e8dea80471664001802307e6019419f8323007b095415780470da9008e001873b1bba226c44f907f10d244c410280f503164da462a822900460a041248f2706561d7c7684023825a3d62007c0030c1a16640119117001e00f42208ca1006a55ac96287d90ded00f60018d2116062fdc35884572ad5008e001845b03c6002c23e82c521f6536c20280232ad62c72011c717067207e404b8075046e023a00dc0031831002e005909d196201ac00d92fb00d604a401e401b8b3201ac01192c300161ed484e807908ca346c675860d0a76018468b87dd0e4a37dc49c893d10f2228c00d8c7506be0af4221805d00a6391c331402380d616640f19303268e433c0b892fb004501e6005909d19e901ae005806300d3000c0cb8b1c80c7000c689404580e203b201fc0032ad5002e176800a801f000ca88400b801e000c0058ce0805b11948e793508017002c007d2fb001d002e007800b006a000c60c845f0882183c7719424801f003c017934702e2117c0fd9303005900be0018ce0801f002c007803f22ee00bc9a3817108be07ec242837d0fb206e460e8bed264224f4451808d176a41bc1af804f1ca203b201fc00b001e3084017c45f03f64c0c22084850c1e00fc592802f26ca4c14a4b837d271e458c03d8b20805f1eec30781df08be07ec063846508821f645908df7126a24f44519123005e41bc571403fa69a5092007c00300163064220860f006a000c16e87d92849002e00592530016003c01eccc502e243341cf802d8b32078c011400f801600b4001837d001e3384001906f0fb23064001860d006a03ec6cd82d3194500de0018d84806b000c58e400b805a18342cc800b03ea001a017c86f0da1002e837939f03c6002c02691110bc6125450380228017000c5fb8b03197632040058d5b01f60af4282402d805a43346628171073e16640f1925300460022016c0030b32078c22f8d5f260607ec9a3817103ea000c6af80238c2617f438e8a88801f000c5a8400b80060b7458140098006367a003cd5d0007001c108802d0012000c011800700f2003c01e833900160274004800300464f24003400b8c02000c03c80090016) (ReplayFast.packedGroup 6 0x323403080751805008e6bd80611806184402b8b0f00be352c01180e5172611140228ccb079203846bb404580ae2c3c0118061180635ec02f8d4b008a04540738d2928c24b346b8406180ae068c58740579af6017c6a5804508d2008c0308b93088a015c6bb848d1136227495c883b18060a8466583c90bd64dbca7685db1919015e011806d1806015c03ac05f1a9635ec022846900463c3ca62406d80c22e4c6bd805f1a960114234802300da323440186031ad21f8c31b406d81c2008a030c02300c24bec6bb40618046184c6bd805f1a9601140308c032572226c2a1869d1919018602f8d4b1af6011423480230422332c392906f191a110ca6282bd11360f1c4d2847f1a51017e9928022808b008c97d804480af0384646403b80be1f6402a803501ba00ec02b807500da001424e834d066a01cc03080af28ba02e2030c26b00fe02ac03083f7061e1c94a42407f849609ac07d945d00fe4c62036c03b04d6037407f805500ea015c01d80dd00da00d203fc3f7014101b6135801b00ba00bc07d824b182e01b203dc725001101d602a8035089e3c641a68073000a017c3ec807528ba002203ac01b00af527402b403b80ea00ec03d80dd00aa00d402f87d9012601fca2e810080ff001407f80968077015401d803480eb3c4c032406d80ba00bc00d806300fe02c202fc0db01ae1d0c227834d0942009a02bcdef002500ae01580a3088a0222015c44108920232013c0db024e01cc929804d00be01cc92980db00da02fc069812700564f2c20980131c1e3dec19c8767004d00ae03980db00be049c92980bf01a6104c7bd801300561d9c02b402b824e00aa036c12724a601d4012806c80eb079438a8127213a02a4a3d405f81b601cc02f93d50206079438a81270746186c04594cf0a6e02a4a8c854b0a9e5574028869b28f6480c86f876718764ea202dc05b016a016202fc07301b6533c38a853700a2049c92980bf004a032401587d900260aac30b80070a82425426780c10c8e1b8421f951900ae01d405e8767013a226c778855b00bd00ae38a93cb0d365464932802b00250276057809d00c2029405582730175040e09392970099017e02f80fb00b504063f2807281ff0b141bc40b583ba1104066852280f319644c14075867e48fa035c07900ea11cc035407988d2119402d4039807201e4a0280b4811737bc66f808b0bba4e24214810101fe4f82080c03f006903fe04585dd19be37bc07f801fa13a007a07fccdf03ca02a2045c08b0c3218d204ac487113a20ec0319405006d022e6f78cdf011600d49ab803e8117069c2c181a7041a046404a856b0116398c27093910362475c0d88fa30636133a054c3a3015103f638d823081f311240ee82bd019a223c41c92b2808b01146bb40f78b6a14549f640f3a2ee0152071c5b10cc1036693995050181032e888805481834b9c84a87ca808b1f746bd4005805e038c06080650686035c24d80e901960d0419a847901e603ac07b800503d6078c9a3800b219e058401080c7035a09fc1df804501f2002402980f101da0364223834301ae126c3ec80e908f21e8ca668de907ce24d41b2886f11020e5416f878b297503660058021035a0fb418c9184800b03a41a180d70936032c0758063066a0d0c06580e901ae126c00280eb04220d0c06b833500a600c406680f1001201cc24d87d901d2032c23c801b1eb2036437f87490f9647a47b040d985be3d7c43686af0562527a002c0eb01e23d7406c826d22e60c6418b946f000903e6075806281ef079c16a94cd069d01168678317008a3a2a079c0cb066a03a405f80f300ba0fdc03140f39ea603c6029822900c503b600d81e10061038e071802e81d7020458540e986820d0c24e803c81970d0c19a80cb263a4ab407180d709361f2a071c3410069032e1a0806881830cec992802e811f184c89b811d0a9d011eaae9203226d00ce0f280ca801f055c33383fc8007000c03480c08007001c0348009006a007c018844503ba00fc0018063001e014c0668033005e148c42388b900da006a019c053019a11a422283f3067e023c765801b0c221a3441c889b03da53141c583870fb250647c582f71ea1003e01f800f005e011c1bb8214801f0c0c00794570065003e07187d9001d038e2328445091a227441d940501aa00da047c47d04aa0cfc0d294d92a36074c1bb8117262e143404740dd817e036e02a8034817b02f4060848a8007000c3c140558006015206cc0032875035e00182dc81a7000c0bc40cf80063282064c0031671031600195248183000c88b40bf8006065a05ec00324b902ee0018bd28173000c69f40b58006333a058c0031b2102be0018bea8157000c5f140a580062fda051c00319e502860018d14813b000c5e240998006324a04bc003184d024e0018bb2811b000c5c5408980062dba03dc00318ad01e60018b5e80eb000c65d40738006366a035c0031abd01860018c1a80bf000c58f405b8006338a02cc0031949013e225885a809b4274012404980ee139a01dc00328221f647e58f130076366c0018ce10087000c7708008807710441ed403180062e9a014c00300aa005e01480171b322e8468681dd0062304c96192b11a6e336c33b889d09221f740308d948063366497d804f1b29005e0d18029008600ec0188be7184211a430692fb183a))) (q (ReplayFast.packedGroup 6 0x28c0024001800a1d0c000800da93a009a000c007000202ac01581270006001401c87430012121c38b889b004e41fc05b939b001a006400d9351003a00ba000c00700a602ac0188127001e104ca4e802b00060024243889d107600049b7804f0bd6058403180b50026006c040801f01ea0d6475c401f824e001401c8715273602ac018802b0006121c44d907f0102081407a818b0e76533c29b854d03a24994aae80f7032a3c9a009c127000a1f64020802e801f049c001887100bd0026067949d0189001601f80d7001e004c03f80310892077401f803b0112049c029801f006e0024032805d0f764acc1b3846f107203e44478005005e0aec23c82110bf6006a009c013003f527401f808900e6006c2298f190012517400240138556004a007d06f001e049c9cf87e7005a0c0c00f831d004900b63f387e500e6049c0f0802d0f7a01e43ec8042805b11443e5906f03c2049c00790cf22aa14d403e807100ea12bca368024801f1f9c3f28073024e00b403c830313be037422881e3073e00ec036809d20ce4e3c9a380fb0e8200cc007849700f63c52019c7e700164fec006402d8fca049c0f1800b0e361ee42b48092804b1f943f3801301ba433417c803d0f7a0784039808908be078c01a8477005a00941ee8a71093a001404882e906060f8401980fd04b601f403883ed0d6e0112016c1e108be037401a802d25b603b2016c02d000900967788eed1e021274002801b1de651741c480a0801b0034012805500b201a4001859a80b3020c02a8035001a0094042808b035a11dc01d800524a6006c04880730112027c14880e707ce0dd402c83a70061016607d813528ba17ac47c8058810701541558069001a009423b94e0801b0034203847708a6127c0068055006a494c0448073000a022c021400d801a176404a400d835a025c2b1800d241a07440f48082812f075c203809580aa01a2048c017000a494c40e402588120092035c04b018101a601a8039007d019601a80c7019a4334018405b80b6028201cc743004e001c0328069006a02ac015809100c6000c0358031090e227441d8039280a02d41d1809881234ad4032c06900ca001c01a80032aee1f6438a801f00c6033c220848b113641fc00d88b900110196003802b0062033c001809480c300a47a140458a6a01d2016c0fb003500a6345868f0a6d008e05880231cf60384741402381763e940728022802f005c02a92cd005202446ca402980c2005c02a92cd269200a49758045068a0cf46d08295005a3502022c06100aa4b349a48029008a184c04880bd0149018600b80450122358200bc055008a01940658061012e184c9a48743259a4bac6108bf91826005c36480bd014a00b4791875317d901869a480f300aa4b3402280c300c2034c6ab833d008a01543a180cb01e61f642f185c925d6183c6b28c831aa632fc5c68cf50ac20af46fb860302d613fc49a80f5119a4e0c05440d380aa1d0c0658631017901860618055019603cc31885e7216e01143a180a500aa032c2f392cd25d6045449f80610a9e152c901809b0b7630f2061c04500aa1d0c06580f30c62178c96692eb002e195c22c80c3014a04544b380610a9e1e7489540c38196015400b80f30c621d0c05ec40f067a015422c80cb0bc6179c966896701b214e409d80a88123015430991770eda1d9c29e813b0a9d0196048835500ca0152048c0550c2a18e402282110122029205cc0d31cfd02c60118e7e80df01bc0588fa5017a3ec2058c0e101923e7a047c8b9005d02067518c48803f4c1404087e5003d020603c87e9260901e6017800513be11e406e839f14e2002cac193471a12072c0de817105ea13e2037cfad1f42030c7dd40658c2607941088113158e153cab4808f222214dc8cc8ed6804314e46e891290295002e005802080473eec0118fa080c337d429b82530a71017e02f8f52805b11641b78403010202c44948df50a71005e2ee8016804b01bc000c061293a0184201806300c2100c2038001015a00941f981cd0382019401581c7000e00c400d8467071e121c01b889d016e20ec0aa81e92736442426194e3233618fca80869302560c8414c400180c2101c2018055004a00049c88065000e018c018801b071e0aac01b400180aa00d40308407000e019420180250062018c00c802b038207341f98085007e0024234870529aa00dc44f80b7104621a4000807901720a1407880d5003a006c016802e80f304dc06380cd1b4a014a000c0651e6a000403c8faf01923ee203cc92d1fe209c2000cfc50002405491740019f8a000403c86d880c3036c075840d007646440308f51081a00ec8c8806100ba01940748005238a1b5a030c40d00c103b603280f11ea103ae05f84128047142401140e78aae008a072c50300450386280802281a713f401140d189ee008a064c4f50045030e2778022817b13ac01140bb8a1e008a05cc50b004501069e580408163100c075406da65201b2057c1390f1102ae0938024806700cc10740a9811e14da052c35b25d60d82051c743004d02760f580ec812f2fe43ee8c208127030c0688298811b1a5489440898fb2035c06d407f817e018a03ac52d0b16008a036d0cd0049018601d805f81e20192023d4b10a7a011c8e64057a15a1c7c22e853d0a6e03bc87f80c0808b4c9402a40238046) (q (ReplayFast.packedGroup 4 0x387400a8031004500060e1800900020134002800f0032005c005801b001a012c159808d24e6009424a802d004e4ef4015807122aa0ccc19287cc8037003c00b806100650036007806f001e005c0048005009201dc901800d014e474c000804d0036007c29c803522c1003603b800f0012503c0594009800e02b404d80170011002ea228ac7001a4314214801d0052002c01b80af000e00640358538806f00340f280358052015a018c013002100560128027002a3eec05c90e0805701c429e802d01be0ef48aa40158062034405d8fb0802300ac2fe92e7002a004407140338026088c01340319d06032473e402b8a7a00ac02884cf0cb2195428b856e80071ae4001402f8d6a000a000d325000100b60238000805755a4000402980ce0002013c19b0001009689b800080434bec000401fa39a000200ed2cd0001006e31880008033178c00040178bba0002009c6130001003e2f38000801b18540004009800244440048539001a04e490191cc801b000429c8139226d002600080170c26002489b8139282e280401040098002184c03b82b3010e2802003d111000100168bb8000800700a4373400181b6001492980bf000e00143a1800d0156049c000802b0062000c0028009090e226c44e907f001e10247bd801b067e0d24047805a801f) (ReplayFast.packedGroup 1 0xe003c0008021005e000c0134001800a003c0008019002e005401180130022386405d8dac800b003c0008019002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36461 : (runProg 6 (evenMask 217) (s36461,get4 s36461 0) p36461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h76 h80 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z7515,(R u1 Z3 1)⟩,⟨Z741,Z4398,Z741,Z741⟩,⟨Z1441,Z5273,Z1441,Z1441⟩,⟨(R u45 Z2333 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1010 u24 24),(R (R Z4681 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1593 93),Z5459,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3799,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1146,Z4852,Z1146,Z1146⟩,⟨Z1830,(R Z5616 u127 127),Z1830,Z1830⟩,⟨Z2747,(R (R Z7079 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4179 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1310,(R (R Z5135 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2161,(R Z5842 u127 127),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3393,Z7555,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4457 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1475 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2446,(R (R Z6333 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u76 Z176 76),Z3618,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1029,(R (R Z4712 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1654,Z5499,Z1654,Z1654⟩,⟨(R u49 Z2576 49),(R Z6828 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3850,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,(R (R Z4898 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1858,Z5658,Z1858,Z1858⟩,⟨Z2787,(R (R Z7201 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z542 76),Z4232,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1344,(R (R Z5180 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2198,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z7683 u24 24),(R u1 Z44 1)⟩,⟨Z931,Z4525,Z931,Z931⟩,⟨(R u29 Z1501 29),Z5375,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6406,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1051 29),Z4773,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1736,(R Z5541 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3982,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1235,Z5082,Z1235,Z1235⟩,⟨(R u103 Z2020 103),(R (R Z5702 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2835 u127 127),Z7311,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4290,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R u126 Z3202 126),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7807 u104 104),(R u1 Z91 1)⟩,⟨Z983,Z4576,Z983,Z983⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6638,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3737,Z285,Z285⟩,⟨(R Z1119 u24 24),Z4809,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1808 103),(R (R Z5578 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R Z6981 u24 24),Z2667,Z2667⟩⟩,⟨⟨Z459,(R (R Z4040 u60 60) u124 124),Z459,Z459⟩,⟨Z1252,Z5111,Z1252,Z1252⟩,⟨(R u45 Z2084 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R (R Z7407 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4343,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1401,Z5241,Z1401,Z1401⟩,⟨Z2279,Z6158,Z2279,Z2279⟩,⟨Z3284,(R (R Z7485 u16 16) u80 80),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7524,(R u1 Z11 1)⟩,⟨Z767,Z4406,Z767,Z767⟩,⟨(R u76 Z1447 76),Z5293,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2385 45),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z148,Z3575,Z148,Z148⟩,⟨Z1017,(R Z4689 u127 127),Z1017,Z1017⟩,⟨(R Z1628 u24 24),Z5467,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2532 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3816,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1169 u24 24),Z4861,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R (R Z2760 u38 38) u62 62),(R Z7083 u24 24),(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z510,Z4194,Z510,Z510⟩,⟨Z1322,Z5142,Z1322,Z1322⟩,⟨Z2176,(R (R Z5847 u60 60) u124 124),Z2176,Z2176⟩,⟨(R Z2942 u125 125),(R (R (R Z7430 u16 16) u24 24) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R Z7577 u24 24),(R u65 Z31 65)⟩,⟨Z894,(R Z4466 u127 127),Z894,Z894⟩,⟨(R u93 Z1484 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2458 u16 16),(R (R Z6341 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u76 Z182 76),Z3633,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1033,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1033,Z1033⟩,⟨(R Z1658 u80 80),(R Z5505 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2586 49),(R Z6840 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1196,Z5058,Z1196,Z1196⟩,⟨(R Z1865 u104 104),(R (R Z5669 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2805,Z7213,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z546 76),Z4240,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1351,(R Z5186 u127 127),Z1351,Z1351⟩,⟨Z2212,Z5962,Z2212,Z2212⟩,⟨Z3018,(R (R Z7451 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,Z7734,(R u65 Z64 65)⟩,⟨Z936,Z4531,Z936,Z936⟩,⟨(R u29 Z1506 29),Z5397,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),Z6510,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z249,Z3690,Z249,Z249⟩,⟨(R u93 Z1077 93),(R (R Z4781 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,Z5547,Z1754,Z1754⟩,⟨Z2626,(R (R Z6933 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4006,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1240,Z5090,Z1240,Z1240⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5711,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2843,(R Z7320 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4302 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1376,(R (R Z5219 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7470 u16 16) u80 80),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,(R Z4588 u127 127),Z988,Z988⟩,⟨(R u29 Z1557 29),Z5432,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6690,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3758,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,Z4819,Z1125,Z1125⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R Z2676 u124 124),Z7054,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z477,Z4126,Z477,Z477⟩,⟨(R u29 Z1260 29),Z5117,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2121 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4357 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,(R Z5246 u127 127),Z1408,Z1408⟩,⟨(R Z2289 u124 124),Z6206,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7489 u24 24),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7532,(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R Z4418 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u76 Z1456 76),Z5299,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2398 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3591,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1021,(R (R Z4697 u60 60) u124 124),Z1021,Z1021⟩,⟨(R (R Z1632 u16 16) u24 24),Z5488,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u113 Z2552 113),Z6800,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨Z1175,(R Z4867 u127 127),Z1175,Z1175⟩,⟨Z1838,Z5643,Z1838,Z1838⟩,⟨(R u126 Z2771 126),(R Z7107 u24 24),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z530,Z4206,Z530,Z530⟩,⟨Z1329,Z5151,Z1329,Z1329⟩,⟨(R Z2183 u110 110),(R (R Z5854 u60 60) u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2970 u60 60),(R (R Z7434 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,Z7622,(R u1 Z36 1)⟩,⟨Z907,Z4487,Z907,Z907⟩,⟨(R u93 Z1489 93),Z5356,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,(R (R Z6346 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u76 Z187 76),Z3641,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1037,Z4755,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),Z6849,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3880,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1200,Z5062,Z1200,Z1200⟩,⟨(R Z1870 u104 104),(R (R Z5690 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2812 u39 39),(R (R Z7298 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z551,(R Z4250 u127 127),Z551,Z551⟩,⟨Z1356,Z5195,Z1356,Z1356⟩,⟨Z2220,Z5978,Z2220,Z2220⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z7748,(R u65 Z68 65)⟩,⟨Z960,Z4539,Z960,Z960⟩,⟨(R u93 Z1529 93),(R Z5407 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),Z6546,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3715,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,Z4792,Z1095,Z1095⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨(R Z2650 u60 60),(R (R Z6937 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4024,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1244,Z5097,Z1244,Z1244⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5734,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2854,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2854,Z2854⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4317,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1383,Z5229,Z1383,Z1383⟩,⟨Z2253,Z6090,Z2253,Z2253⟩,⟨Z3233,(R (R Z7475 u16 16) u80 80),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,Z4660,Z993,Z993⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2520 113),(R Z6736 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3763,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1134,(R (R Z4835 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1822,Z5602,Z1822,Z1822⟩,⟨(R Z2680 u124 124),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4146,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1286 93),Z5123,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z5776 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2887 u104 104),(R (R Z7416 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4366 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1412,Z5258,Z1412,Z1412⟩,⟨(R u45 Z2304 45),Z6226,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z7547,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4429,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1470 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3613,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1025,(R Z4706 u127 127),Z1025,Z1025⟩,⟨Z1643,(R Z5493 u127 127),Z1643,Z1643⟩,⟨(R u113 Z2556 113),Z6812,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3829,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1181,Z4890,Z1181,Z1181⟩,⟨Z1848,(R Z5649 u127 127),Z1848,Z1848⟩,⟨(R u102 Z2776 102),(R (R Z7188 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z536 u12 12),Z4216,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1337,Z5174,Z1337,Z1337⟩,⟨Z2189,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2189,Z2189⟩,⟨(R u126 Z2979 126),(R (R Z7440 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R Z7642 u24 24),(R u1 Z40 1)⟩,⟨Z923,(R (R Z4503 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1494 93),Z5366,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6359,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R u1 Z200 1),Z3647,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1041,(R (R Z4765 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6863,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨Z1231,Z5068,Z1231,Z1231⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R Z5697 u127 127),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨Z2820,Z7307,Z2820,Z2820⟩⟩,⟨⟨Z564,Z4266,Z564,Z564⟩,⟨Z1360,Z5208,Z1360,Z1360⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R Z7775 u104 104),Z87⟩,⟨Z969,(R (R Z4544 u60 60) u124 124),Z969,Z969⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5412 u60 60) u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2508 113),Z6574,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3729,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1114,Z4800,Z1114,Z1114⟩,⟨(R u103 Z1796 103),Z5573,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2654 u60 60),(R (R Z6942 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4036,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1248,Z5103,Z1248,Z1248⟩,⟨Z2050,(R Z5742 u127 127),Z2050,Z2050⟩,⟨(R Z2864 u24 24),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4326,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1394,Z5235,Z1394,Z1394⟩,⟨(R u76 Z2272 76),Z6114,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3264,(R (R Z7481 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,(R Z4669 u127 127),Z1003,Z1003⟩,⟨(R u93 Z1581 93),Z5443,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z305,Z3773,Z305,Z305⟩,⟨Z1140,Z4842,Z1140,Z1140⟩,⟨Z1826,Z5610,Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4173,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1299 93),Z5128,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R Z5785 u127 127),Z2156,Z2156⟩,⟨Z2893,(R (R Z7422 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4379,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1418,(R (R Z5265 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2321 109),Z6266,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,(R Z7506 u24 24),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,Z7516,(R u1 Z4 1)⟩,⟨(R Z745 u16 16),Z4401,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u76 Z1442 76),(R (R Z5274 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2336 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1011 u24 24),(R (R Z4682 u60 60) u124 124),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1604 u127 127),(R (R Z5461 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2529 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3800,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1148,Z4854,Z1148,Z1148⟩,⟨Z1831,Z5634,Z1831,Z1831⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R Z7080 u16 16) u80 80),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4180 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1315,(R Z5137 u127 127),Z1315,Z1315⟩,⟨Z2164,Z5843,Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7567 u24 24),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4458 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1476 29),Z5320,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2452,(R (R Z6334 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R u76 Z178 76),Z3619,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1030,(R Z4718 u127 127),Z1030,Z1030⟩,⟨(R Z1655 u80 80),(R (R Z5500 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),Z6833,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3854,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1190,(R Z4900 u127 127),Z1190,Z1190⟩,⟨Z1859,(R (R Z5660 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2789,(R Z7203 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R u76 Z543 76),Z4234,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1347,(R Z5182 u127 127),Z1347,Z1347⟩,⟨Z2199,(R (R Z5895 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2999,(R (R Z7446 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R Z7684 u24 24),(R u1 Z45 1)⟩,⟨Z932,Z4526,Z932,Z932⟩,⟨(R u29 Z1502 29),Z5376,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6426,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z4774,Z1065,Z1065⟩,⟨(R u102 Z1749 102),Z5544,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2615 113),Z6907,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3983,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1236,Z5084,Z1236,Z1236⟩,⟨(R u103 Z2021 103),(R Z5704 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,Z7314,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z600 76),Z4294,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨Z2239,Z6026,Z2239,Z2239⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,(R (R Z4577 u60 60) u124 124),Z984,Z984⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6642,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3739,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1121 u24 24),(R (R Z4810 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1809 103),(R Z5580 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2670,(R Z6984 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z465,(R Z4046 u127 127),Z465,Z465⟩,⟨Z1253,(R (R Z5112 u60 60) u124 124),Z1253,Z1253⟩,⟨(R u109 Z2110 109),(R Z5749 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,(R (R Z7408 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4345,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨(R u76 Z2281 76),Z6170,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3304 126),(R (R Z7486 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7527,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),(R (R Z4409 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1450,Z5294,Z1450,Z1450⟩,⟨(R u45 Z2386 45),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z153,Z3581,Z153,Z153⟩,⟨Z1018,(R Z4692 u127 127),Z1018,Z1018⟩,⟨(R Z1629 u16 16),Z5469,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2549 113),Z6793,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨(R Z1170 u24 24),Z4862,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1835,Z5639,Z1835,Z1835⟩,⟨(R u126 Z2762 126),Z7088,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z512,Z4196,Z512,Z512⟩,⟨Z1323,Z5143,Z1323,Z1323⟩,⟨Z2177,(R Z5849 u127 127),Z2177,Z2177⟩,⟨Z2946,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7582,(R u65 Z32 65)⟩,⟨Z900,Z4469,Z900,Z900⟩,⟨(R u93 Z1485 93),Z5347,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2459 u16 16),(R (R Z6342 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u76 Z184 76),Z3635,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1034,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6841,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨Z1197,Z5059,Z1197,Z1197⟩,⟨(R Z1866 u104 104),(R Z5671 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2808 u39 39),(R Z7227 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4242 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1353,(R (R Z5187 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2215,Z5966,Z2215,Z2215⟩,⟨(R Z3023 u60 60),(R (R Z7452 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,Z7740,(R u65 Z65 65)⟩,⟨Z941,Z4534,Z941,Z941⟩,⟨(R u29 Z1508 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z6518,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z255,Z3691,Z255,Z255⟩,⟨(R u93 Z1082 93),(R Z4783 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1755 102),(R (R Z5548 u60 60) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2628,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4007,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1241,Z5092,Z1241,Z1241⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z5714 u60 60) u124 124),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2846,(R Z7332 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4303 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1380,(R Z5221 u127 127),Z1380,Z1380⟩,⟨Z2243,Z6062,Z2243,Z2243⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7471 u16 16) u80 80),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,Z4649,Z989,Z989⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6694,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨Z1127,(R (R Z4823 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1819,(R (R Z5595 u60 60) u124 124),Z1819,Z1819⟩,⟨Z2677,(R Z7056 u24 24),Z2677,Z2677⟩⟩,⟨⟨Z478,Z4130,Z478,Z478⟩,⟨(R u29 Z1261 29),Z5120,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),(R Z5773 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,(R (R Z7412 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z671,(R (R Z4358 u60 60) u124 124),Z671,Z671⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6210,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7533,(R u65 Z20 65)⟩,⟨Z776,Z4422,Z776,Z776⟩,⟨(R Z1461 u124 124),(R (R Z5300 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z164,Z3594,Z164,Z164⟩,⟨Z1022,(R (R Z4698 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1637,Z5489,Z1637,Z1637⟩,⟨(R u113 Z2553 113),(R Z6806 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3825,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1177,Z4885,Z1177,Z1177⟩,⟨Z1843,(R (R Z5644 u60 60) u124 124),Z1843,Z1843⟩,⟨Z2773,(R Z7112 u24 24),Z2773,Z2773⟩⟩,⟨⟨Z531,Z4210,Z531,Z531⟩,⟨Z1330,(R (R Z5154 u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2184 u110 110),(R Z5856 u127 127),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2971 u62 62),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,(R Z7634 u24 24),(R u1 Z37 1)⟩,⟨Z920,Z4494,Z920,Z920⟩,⟨(R u93 Z1490 93),Z5357,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R Z6347 u16 16) u80 80),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩⟩,⟨⟨Z190,Z3642,Z190,Z190⟩,⟨Z1038,Z4756,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z6855,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3881,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1228,Z5063,Z1228,Z1228⟩,⟨(R (R Z1894 u38 38) u39 39),Z5693,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2816 103),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z555,Z4254,Z555,Z555⟩,⟨Z1357,Z5203,Z1357,Z1357⟩,⟨Z2222,Z5986,Z2222,Z2222⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7457 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7753,(R u65 Z69 65)⟩,⟨Z962,(R (R Z4541 u60 60) u124 124),Z962,Z962⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5408,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2505 49),Z6554,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3719,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1101,Z4795,Z1101,Z1101⟩,⟨(R Z1787 u39 39),(R (R Z5569 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2651,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z429,Z4028,Z429,Z429⟩,⟨Z1245,Z5098,Z1245,Z1245⟩,⟨Z2047,(R (R Z5735 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2857,(R (R Z7400 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4318,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1386,Z5230,Z1386,Z1386⟩,⟨(R (R Z2266 u12 12) u60 60),Z6094,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3234,(R (R Z7477 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z997,(R (R Z4662 u60 60) u124 124),Z997,Z997⟩,⟨(R u29 Z1568 29),Z5439,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z294,Z3764,Z294,Z294⟩,⟨Z1135,(R Z4837 u127 127),Z1135,Z1135⟩,⟨Z1823,Z5603,Z1823,Z1823⟩,⟨(R u49 Z2682 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z488 76),Z4152,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1287 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,(R Z5778 u127 127),Z2150,Z2150⟩,⟨(R Z2889 u104 104),(R (R Z7417 u16 16) u80 80),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z696,Z4370,Z696,Z696⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨(R u45 Z2305 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3321,Z7499,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z7548,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4445,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1471 29),(R Z5306 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6322 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3614,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1026,(R (R Z4709 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1647,Z5495,Z1647,Z1647⟩,⟨(R u113 Z2557 113),Z6817,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3830,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1182,(R (R Z4891 u60 60) u124 124),Z1182,Z1182⟩,⟨Z1852,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1852,Z1852⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R Z537 u12 12),Z4227,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1341,(R (R Z5175 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2191,(R (R Z5863 u60 60) u124 124),Z2191,Z2191⟩,⟨(R u126 Z2989 126),(R (R Z7442 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R Z7645 u24 24),(R u1 Z41 1)⟩,⟨Z924,(R (R Z4504 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1496 93),Z5368,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6362,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z4769,Z1042,Z1042⟩,⟨(R Z1733 u38 38),Z5537,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2605 113),Z6868,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z3885,Z382,Z382⟩,⟨Z1232,(R (R Z5070 u60 60) u124 124),Z1232,Z1232⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5698,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u103 Z2823 103),(R Z7308 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z593 76),Z4270,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1362,Z5209,Z1362,Z1362⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7781,Z88⟩,⟨Z970,(R Z4550 u127 127),Z970,Z970⟩,⟨(R u93 Z1534 93),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3732,Z281,Z281⟩,⟨(R Z1116 u24 24),Z4801,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1797 103),(R (R Z5574 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2660,(R (R Z6943 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4037 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1249,Z5108,Z1249,Z1249⟩,⟨(R (R Z2051 u38 38) u39 39),Z5743,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R Z2865 u24 24),(R (R Z7404 u16 16) u80 80),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z618,Z4327,Z618,Z618⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2273,Z6130,Z2273,Z2273⟩,⟨Z3272,(R (R Z7482 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,(R Z4671 u127 127),Z1004,Z1004⟩,⟨(R u93 Z1582 93),Z5447,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3793,Z308,Z308⟩,⟨Z1142,Z4845,Z1142,Z1142⟩,⟨Z1827,Z5611,Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4174,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1304,Z5131,Z1304,Z1304⟩,⟨Z2157,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4382,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1424,(R Z5267 u127 127),Z1424,Z1424⟩,⟨(R u109 Z2324 109),Z6270,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R Z7511 u24 24),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z7520,(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z4402,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1444,(R Z5276 u127 127),Z1444,Z1444⟩,⟨Z2382,(R (R Z6295 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z141,Z3568,Z141,Z141⟩,⟨(R Z1015 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1606,(R Z5463 u127 127),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3811,Z328,Z328⟩,⟨Z1160,(R (R Z4856 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1832,(R (R Z5635 u60 60) u124 124),Z1832,Z1832⟩,⟨(R Z2757 u38 38),(R (R Z7081 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z503,(R Z4186 u127 127),Z503,Z503⟩,⟨Z1316,Z5138,Z1316,Z1316⟩,⟨Z2170,(R (R Z5844 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R Z7572 u24 24),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4459 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2456,(R (R Z6335 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z179,Z3620,Z179,Z179⟩,⟨Z1031,(R Z4720 u127 127),Z1031,Z1031⟩,⟨(R Z1656 u80 80),(R Z5502 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),Z6838,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z347,Z3855,Z347,Z347⟩,⟨Z1193,(R (R (R Z4902 u60 60) u124 124) u127 127),Z1193,Z1193⟩,⟨Z1860,(R Z5662 u127 127),Z1860,Z1860⟩,⟨Z2796,Z7204,Z2796,Z2796⟩⟩,⟨⟨(R u76 Z544 76),Z4238,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1348,Z5183,Z1348,Z1348⟩,⟨Z2205,Z5954,Z2205,Z2205⟩,⟨Z3011,(R (R Z7447 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z7722,(R u65 Z62 65)⟩,⟨Z933,Z4527,Z933,Z933⟩,⟨(R u29 Z1503 29),Z5378,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),Z6434,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3670,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1070 93),Z4777,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1750 102),Z5545,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2616 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3984,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1237,(R (R Z5085 u60 60) u124 124),Z1237,Z1237⟩,⟨(R u103 Z2022 103),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,Z7317,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z601 76),Z4298,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7468 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z985,(R (R Z4578 u60 60) u124 124),Z985,Z985⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6666,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z287,Z3741,Z287,Z287⟩,⟨Z1122,(R Z4812 u127 127),Z1122,Z1122⟩,⟨(R u103 Z1810 103),(R (R Z5581 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2673,(R Z7041 u24 24),Z2673,Z2673⟩⟩,⟨⟨Z466,(R Z4048 u127 127),Z466,Z466⟩,⟨Z1254,(R Z5114 u127 127),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,(R (R Z7409 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4346,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,Z5243,Z1406,Z1406⟩,⟨(R u76 Z2283 76),(R (R Z6174 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3305 126),(R (R Z7487 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,Z7528,(R u1 Z16 1)⟩,⟨(R Z772 u80 80),(R (R Z4410 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u76 Z1451 76),(R (R Z5295 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2394 45),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z160,Z3582,Z160,Z160⟩,⟨Z1019,Z4694,Z1019,Z1019⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5470 u60 60) u124 124),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u113 Z2550 113),Z6795,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,Z3820,Z332,Z332⟩,⟨(R Z1172 u24 24),Z4863,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1836,(R (R Z5640 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2764,Z7093,Z2764,Z2764⟩⟩,⟨⟨Z524,Z4198,Z524,Z524⟩,⟨Z1327,(R (R Z5145 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2178,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2178,Z2178⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7587,(R u65 Z34 65)⟩,⟨Z901,Z4470,Z901,Z901⟩,⟨(R u93 Z1486 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2460 u16 16),(R (R Z6343 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u76 Z185 76),Z3637,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1035,Z4751,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5515,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6847,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,⟨Z1198,Z5060,Z1198,Z1198⟩,⟨(R Z1867 u104 104),Z5688,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7293 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4243 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1354,(R Z5189 u127 127),Z1354,Z1354⟩,⟨Z2217,(R (R Z5970 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3041,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z7741 u104 104),(R u65 Z66 65)⟩,⟨Z957,Z4536,Z957,Z957⟩,⟨(R u93 Z1527 93),Z5403,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2499 49),Z6534,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z261,Z3708,Z261,Z261⟩,⟨(R u93 Z1083 93),Z4785,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1756 102),(R Z5550 u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2647,(R (R Z6935 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1242,Z5095,Z1242,Z1242⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5716 u127 127),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2848,(R Z7341 u24 24),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z611 76),(R Z4310 u127 127),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1381,Z5224,Z1381,Z1381⟩,⟨Z2244,Z6074,Z2244,Z2244⟩,⟨Z3216,(R (R Z7472 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,Z4657,Z991,Z991⟩,⟨(R u29 Z1565 29),Z5436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3761,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1132,Z4828,Z1132,Z1132⟩,⟨Z1820,Z5598,Z1820,Z1820⟩,⟨(R Z2678 u124 124),(R (R Z7068 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z481 u12 12),Z4134,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1278,Z5121,Z1278,Z1278⟩,⟨(R u109 Z2128 109),Z5774,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2881,(R (R Z7413 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4359 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1410,(R (R Z5255 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z6218,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3318,Z7492,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z7536,(R u65 Z21 65)⟩,⟨Z830,Z4425,Z830,Z830⟩,⟨(R u29 Z1468 29),(R Z5302 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3595,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1023,(R (R Z4699 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1639,Z5490,Z1639,Z1639⟩,⟨(R u113 Z2554 113),Z6807,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3826,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1179,(R (R Z4886 u60 60) u124 124),Z1179,Z1179⟩,⟨Z1846,(R Z5646 u127 127),Z1846,Z1846⟩,⟨(R u126 (R u102 Z2774 102) 126),(R Z7114 u24 24),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R Z533 u12 12),Z4211,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1332,(R Z5156 u127 127),Z1332,Z1332⟩,⟨(R Z2185 u110 110),(R (R Z5857 u60 60) u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7437 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R Z7637 u24 24),(R u1 Z38 1)⟩,⟨Z921,Z4498,Z921,Z921⟩,⟨(R u93 Z1491 93),Z5358,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6350,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z194,Z3644,Z194,Z194⟩,⟨Z1039,Z4757,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5529 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6856 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3882,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1229,Z5066,Z1229,Z1229⟩,⟨(R u102 Z1969 102),Z5694,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2817,(R (R Z7300 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z556,Z4258,Z556,Z556⟩,⟨Z1358,(R (R Z5205 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7459 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z7758,(R u65 Z70 65)⟩,⟨Z967,(R (R Z4542 u60 60) u124 124),Z967,Z967⟩,⟨(R u93 Z1531 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6558,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z3722,Z275,Z275⟩,⟨Z1102,(R (R Z4796 u60 60) u124 124),Z1102,Z1102⟩,⟨(R Z1788 u39 39),(R Z5571 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u60 60),(R (R Z6939 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1246,(R (R Z5099 u60 60) u124 124),Z1246,Z1246⟩,⟨Z2048,(R Z5737 u127 127),Z2048,Z2048⟩,⟨Z2861,(R (R Z7401 u16 16) u80 80),Z2861,Z2861⟩⟩,⟨⟨(R u76 Z615 76),Z4322,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1388,(R (R Z5232 u60 60) u124 124),Z1388,Z1388⟩,⟨(R (R Z2268 u12 12) u60 60),Z6102,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3235,(R (R Z7478 u16 16) u80 80),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z998,(R (R Z4663 u60 60) u124 124),Z998,Z998⟩,⟨(R u29 Z1569 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,(R (R Z6780 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1137,Z4838,Z1137,Z1137⟩,⟨Z1824,(R (R Z5605 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2693 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z489 76),Z4164,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1292 93),(R Z5126 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R (R Z5780 u60 60) u124 124),Z2151,Z2151⟩,⟨(R Z2890 u104 104),(R (R Z7419 u16 16) u80 80),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z714,Z4374,Z714,Z714⟩,⟨Z1414,Z5262,Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6238,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3323,(R Z7501 u24 24),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7550,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1472 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,(R (R Z6326 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z173,Z3615,Z173,Z173⟩,⟨Z1027,(R (R Z4710 u60 60) u124 124),Z1027,Z1027⟩,⟨Z1650,(R (R Z5496 u60 60) u124 124),Z1650,Z1650⟩,⟨(R u113 Z2558 113),(R Z6818 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3847,Z343,Z343⟩,⟨Z1183,(R (R Z4895 u60 60) u124 124),Z1183,Z1183⟩,⟨Z1853,Z5656,Z1853,Z1853⟩,⟨(R u102 Z2779 102),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u76 Z539 76),Z4229,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1342,(R Z5177 u127 127),Z1342,Z1342⟩,⟨Z2193,(R Z5865 u127 127),Z2193,Z2193⟩,⟨(R u126 Z2990 126),(R (R Z7443 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R (R Z7660 u24 24) u104 104),(R u1 Z42 1)⟩,⟨Z926,(R Z4510 u127 127),Z926,Z926⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5370 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2490 49),Z6378,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3651,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),Z4771,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1734 u38 38),Z5538,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2612 113),Z6873,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z385,Z3886,Z385,Z385⟩,⟨Z1233,(R Z5072 u127 127),Z1233,Z1233⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z5699 u60 60) u124 124),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R u103 Z2829 103),Z7309,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z594 76),Z4274,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1365,Z5211,Z1365,Z1365⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨(R u126 Z3195 126),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R Z7797 u104 104),(R u1 Z89 1)⟩,⟨Z979,(R Z4552 u127 127),Z979,Z979⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5420,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2510 113),(R Z6606 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3733,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1117 u24 24),Z4802,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1798 103),(R Z5576 u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2661,(R (R Z6944 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4038 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1250,Z5109,Z1250,Z1250⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5744 u60 60) u124 124),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R Z2866 u24 24),(R (R Z7405 u16 16) u80 80),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4332,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1396,Z5237,Z1396,Z1396⟩,⟨(R u76 Z2275 76),Z6142,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3273,(R (R Z7483 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z4678,Z1005,Z1005⟩,⟨(R u93 Z1590 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3794,Z314,Z314⟩,⟨Z1143,(R (R Z4846 u60 60) u124 124),Z1143,Z1143⟩,⟨Z1828,Z5613,Z1828,Z1828⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7077 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4177 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨Z2158,Z5839,Z2158,Z2158⟩,⟨(R u49 Z2902 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z722 u110 110),Z4395,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5270,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6282,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨Z3328,Z7512,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z7522,(R u1 Z10 1)⟩,⟨(R Z748 u16 16),Z4404,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u76 Z1445 76),Z5292,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2383 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z147,Z3574,Z147,Z147⟩,⟨Z1016,(R (R Z4684 u60 60) u124 124),Z1016,Z1016⟩,⟨(R (R Z1627 u16 16) u24 24),Z5466,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2531 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,Z3813,Z329,Z329⟩,⟨Z1167,(R Z4858 u127 127),Z1167,Z1167⟩,⟨Z1833,(R Z5637 u127 127),Z1833,Z1833⟩,⟨(R (R Z2758 u38 38) u62 62),Z7082,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨Z505,Z4190,Z505,Z505⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨Z2171,(R Z5846 u127 127),Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3408,(R Z7576 u24 24),(R u65 Z30 65)⟩,⟨Z883,(R (R Z4460 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1483 29),Z5335,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2457 u16 16),(R (R Z6338 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u76 Z181 76),Z3632,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1032,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1032,Z1032⟩,⟨(R Z1657 u80 80),(R (R Z5503 u60 60) u124 124),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z3857,Z353,Z353⟩,⟨Z1195,Z5057,Z1195,Z1195⟩,⟨Z1864,Z5665,Z1864,Z1864⟩,⟨Z2802,Z7206,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z545 76),Z4239,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1349,(R (R Z5184 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2209,Z5958,Z2209,Z2209⟩,⟨Z3016,(R (R Z7449 u16 16) u80 80),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z7733 u104 104),(R u65 Z63 65)⟩,⟨Z934,Z4529,Z934,Z934⟩,⟨(R u29 Z1505 29),(R (R Z5379 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R Z6485 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨(R u93 Z1076 93),Z4778,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1751 102),Z5546,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2617 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4002,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1238,Z5089,Z1238,Z1238⟩,⟨(R u103 Z2023 103),Z5710,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2842,Z7318,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4301 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨Z2241,(R (R Z6042 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7469 u16 16) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,(R (R Z4580 u60 60) u124 124),Z986,Z986⟩,⟨(R u29 Z1556 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6670,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3756,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1124,Z4814,Z1124,Z1124⟩,⟨Z1815,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1815,Z1815⟩,⟨(R Z2675 u124 124),(R (R Z7053 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,⟨(R u29 Z1255 29),Z5116,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z5770,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2875,(R (R Z7410 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4354,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,(R (R Z5244 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u76 Z2286 76),Z6194,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3306 126),(R (R Z7488 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7529,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z4412 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u76 Z1453 76),(R Z5297 u127 127),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2395 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z162 u12 12),Z3589,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1020,Z4696,Z1020,Z1020⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5472 u127 127),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),Z6799,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3821,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1173 u24 24),(R (R Z4865 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1837,(R Z5642 u127 127),Z1837,Z1837⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z7095 u24 24),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z525,Z4202,Z525,Z525⟩,⟨Z1328,(R Z5147 u127 127),Z1328,Z1328⟩,⟨Z2182,Z5853,Z2182,Z2182⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R (R Z7433 u16 16) u24 24) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7612,Z35⟩,⟨Z906,Z4471,Z906,Z906⟩,⟨(R u93 Z1487 93),Z5353,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2461 u16 16),(R (R Z6345 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z186,Z3639,Z186,Z186⟩,⟨Z1036,Z4753,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6848 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z3875,Z366,Z366⟩,⟨Z1199,Z5061,Z1199,Z1199⟩,⟨(R Z1869 u104 104),Z5689,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2811 u39 39),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z550,(R (R Z4244 u60 60) u124 124),Z550,Z550⟩,⟨Z1355,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1355,Z1355⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨Z3045,(R (R Z7454 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R Z7747 u104 104),(R u65 Z67 65)⟩,⟨Z959,Z4538,Z959,Z959⟩,⟨(R u93 Z1528 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2501 49),Z6542,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z264,Z3710,Z264,Z264⟩,⟨Z1091,Z4789,Z1091,Z1091⟩,⟨Z1762,Z5567,Z1762,Z1762⟩,⟨(R Z2649 u60 60),(R (R Z6936 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4023,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1243,Z5096,Z1243,Z1243⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5732,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2852,(R (R Z7398 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4314,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1382,Z5228,Z1382,Z1382⟩,⟨Z2247,Z6078,Z2247,Z2247⟩,⟨Z3232,(R (R Z7474 u16 16) u80 80),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z4659,Z992,Z992⟩,⟨(R u29 Z1566 29),Z5437,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3762,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1133,Z4834,Z1133,Z1133⟩,⟨Z1821,Z5601,Z1821,Z1821⟩,⟨(R Z2679 u124 124),(R (R Z7069 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4142,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5775,Z2133,Z2133⟩,⟨Z2884,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4360 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1411,(R Z5257 u127 127),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6222,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,Z7494,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7546,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),Z5303,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3596,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1024,(R (R Z4700 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1641,(R (R Z5491 u60 60) u124 124),Z1641,Z1641⟩,⟨(R u113 Z2555 113),Z6811,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3827,Z340,Z340⟩,⟨Z1180,(R Z4888 u127 127),Z1180,Z1180⟩,⟨Z1847,(R (R Z5647 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u126 Z2775 126),Z7174,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z534 u12 12),Z4214,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1335,Z5172,Z1335,Z1335⟩,⟨(R Z2188 u110 110),(R Z5859 u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z2978 126),(R (R Z7438 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3430,(R Z7641 u24 24),(R u1 Z39 1)⟩,⟨Z922,(R (R Z4502 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1493 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6358,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1040,Z4758,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6862 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3883,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1230,Z5067,Z1230,Z1230⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R Z5695 u60 60) u124 124),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R u103 Z2819 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z557,Z4262,Z557,Z557⟩,⟨Z1359,(R Z5207 u127 127),Z1359,Z1359⟩,⟨Z2224,Z5994,Z2224,Z2224⟩,⟨(R Z3049 u124 124),(R (R Z7460 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R Z7769 u104 104),(R u65 Z71 65)⟩,⟨Z968,(R (R Z4543 u60 60) u124 124),Z968,Z968⟩,⟨(R u93 Z1532 93),(R Z5411 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6562,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3725,Z276,Z276⟩,⟨Z1112,(R Z4798 u127 127),Z1112,Z1112⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R Z2653 u60 60),(R (R Z6940 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4031,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1247,(R Z5101 u127 127),Z1247,Z1247⟩,⟨Z2049,(R (R Z5740 u60 60) u124 124),Z2049,Z2049⟩,⟨(R Z2862 u24 24),(R (R Z7402 u16 16) u80 80),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4325,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1391,(R Z5234 u127 127),Z1391,Z1391⟩,⟨Z2270,(R (R Z6110 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3237,(R (R Z7479 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,(R (R Z4664 u60 60) u124 124),Z999,Z999⟩,⟨(R u93 Z1580 93),(R Z5442 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z302,Z3767,Z302,Z302⟩,⟨Z1138,Z4839,Z1138,Z1138⟩,⟨Z1825,(R Z5607 u127 127),Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,Z4165,Z492,Z492⟩,⟨(R u93 Z1293 93),Z5127,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,(R (R Z5783 u60 60) u124 124),Z2152,Z2152⟩,⟨(R Z2891 u104 104),(R (R Z7421 u16 16) u80 80),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4378,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1415,Z5263,Z1415,Z1415⟩,⟨(R u109 Z2318 109),Z6254,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,(R Z7505 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,Z7551,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4454,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1474 29),(R Z5309 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2440,(R (R Z6330 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u76 Z175 76),Z3617,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1028,(R (R Z4711 u60 60) u124 124),Z1028,Z1028⟩,⟨(R Z1653 u80 80),(R Z5498 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2575,(R Z6823 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z344 103),Z3848,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,(R Z4897 u127 127),Z1184,Z1184⟩,⟨Z1854,Z5657,Z1854,Z1854⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7200 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u76 Z541 76),Z4230,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨Z2197,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2197,Z2197⟩,⟨(R u126 Z2991 126),(R (R Z7444 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R Z7672 u24 24),(R u1 Z43 1)⟩,⟨Z930,Z4515,Z930,Z930⟩,⟨Z1500,(R Z5372 u127 127),Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z6386,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z4772,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1735 u38 38),(R (R Z5539 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2613 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z391,Z3923,Z391,Z391⟩,⟨Z1234,Z5081,Z1234,Z1234⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z5701 u127 127),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u103 Z2832 103),Z7310,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z595 76),Z4275,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1368,Z5212,Z1368,Z1368⟩,⟨Z2237,Z6018,Z2237,Z2237⟩,⟨(R u126 Z3199 126),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R Z7802 u104 104),(R u1 Z90 1)⟩,⟨Z980,Z4563,Z980,Z980⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5421,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3735,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1118 u24 24),Z4806,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨Z2664,(R (R Z6945 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z455,(R (R Z4039 u60 60) u124 124),Z455,Z455⟩,⟨Z1251,Z5110,Z1251,Z1251⟩,⟨(R Z2055 u39 39),(R Z5746 u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2867,(R (R Z7406 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4342,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,Z5240,Z1400,Z1400⟩,⟨(R u76 Z2277 76),Z6146,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3274,(R (R Z7484 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,Z4680,Z1009,Z1009⟩,⟨(R u93 Z1591 93),Z5457,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z317,Z3795,Z317,Z317⟩,⟨Z1145,(R Z4848 u127 127),Z1145,Z1145⟩,⟨Z1829,(R (R Z5614 u60 60) u124 124),Z1829,Z1829⟩,⟨Z2734,(R (R Z7078 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4178 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1309,Z5133,Z1309,Z1309⟩,⟨Z2159,(R (R Z5840 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u49 Z2908 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z724,Z4397,Z724,Z724⟩,⟨Z1440,Z5271,Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6286,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,Z7513,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36461 ok36461)
