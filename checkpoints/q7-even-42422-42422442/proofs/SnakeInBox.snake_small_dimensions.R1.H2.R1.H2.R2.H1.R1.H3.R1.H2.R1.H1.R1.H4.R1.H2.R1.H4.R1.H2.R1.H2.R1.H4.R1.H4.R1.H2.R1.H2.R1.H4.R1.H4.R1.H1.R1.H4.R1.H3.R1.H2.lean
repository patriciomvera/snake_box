import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s29147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 7822239228152575868956) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 1130538755796418572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 7231862345302922264590) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188989885118226436) (lf 139648446259228) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1417261) (lf 139653010407454) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 792724804284579878) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577299093589848621104) (lf 9076590800270807924758) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 9346855575561) (lf 139651668271180) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 139654621151278) (lf 3288702993) (lf 3288702993)) (node (lf 990909030104334484) (lf 138002668650576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708437688) (lf 8781587024572645507120) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47832446984199) (lf 7527091316375616405520) (lf 47832446984199) (lf 47832446984199)) (node (lf 136901614297269) (lf 138553499222100) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114603743) (lf 7674674271766769500168) (lf 17114603743) (lf 17114603743)) (lf 3260709))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1117009266290098204) (lf 56628540203047) (lf 56628540203047)) (node (lf 1892553) (lf 1130534357884059662) (lf 1892553) (lf 1892553)) (node (lf 16040943787) (lf 8781442890692871716878) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 123156846370860) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 1008916279237083180) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827025) (lf 1130538757541249062) (lf 1827025) (lf 1827025)) (node (lf 136905641320629) (lf 9002803831672416895012) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97316511015053) (lf 16913465507) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579237) (lf 139653010587700) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603593) (lf 1130533264412213352) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555360443678942) (lf 8560226106682844512324) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10134659209) (lf 1008918476381323280) (lf 10134659209) (lf 10134659209)) (node (lf 2056381) (lf 698136016694919176) (lf 2056381) (lf 2056381)) (node (lf 942183) (lf 6493920523659648335884) (lf 942183) (lf 942183)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 918823943845543952) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 1116987276191432734) (lf 15637733541) (lf 15637733541)) (node (lf 12101532530700077006856) (lf 1071941933398343700) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9298226494919463764140) (lf 8707908115977032499214) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787525) (lf 918833290969448500) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810471) (lf 7822230230848925761582) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513254010118275088) (lf 1130534360165761072) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023543) (lf 792724799788285990) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 7822131135164449013776) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 139653010604086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 1130538762775740532) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 9076843033735778336848) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 139654620905488) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 85221278679048) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 9076590794773249785868) (lf 7852597349) (lf 7852597349)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 810733699330375708) (lf 9597689991) (lf 9597689991)) (node (lf 15637880969) (lf 1144024267118673950) (lf 15637880969) (lf 15637880969)) (node (lf 1663115) (lf 1130537656955863062) (lf 1663115) (lf 1663115)) (node (lf 909417) (lf 8560226080294565445652) (lf 909417) (lf 909417))) (node (node (lf 25840603750411) (lf 136351656206390) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015105872015) (lf 1144024268192415790) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 1130538758749208632) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 7231952435987167510576) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537312403) (lf 7379481334988652527632) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1117009269511323724) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 7674512142180183867400) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 10671546511) (lf 1116987276057215004) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 1130494775330652172) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 8781713105571002810380) (lf 16443547845) (lf 16443547845)) (lf 3408215)))) (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 10773132750418740527108) (lf 1135007172124917788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943859833552900) (lf 747682759824424974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 7231871352502177021966) (lf 1908841) (lf 1908841))) (node (node (lf 9731907717) (lf 918823944785068062) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416781) (lf 6715398563727063498796) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 1130511269750145062) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 8560226081394077073430) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 139652205142100) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702673) (lf 1117002670830846004) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1130533262801600592) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1062946276331159600) (lf 2056315) (lf 2056315))) (node (node (lf 10256777044239291965446) (lf 1116992772810129424) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515701) (lf 139654889898068) (lf 1515701) (lf 1515701)) (node (lf 2089183) (lf 8707745983091911983112) (lf 2089183) (lf 2089183)) (lf 3211559))) (node (node (node (lf 872488965) (lf 702640711203520528) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1135024764311224348) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200129670) (lf 792718756500865044) (lf 126458200129670) (lf 126458200129670)) (node (lf 13429720636300764741676) (lf 7674728318260832927758) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 24740957888523) (lf 810743601377476654) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884109) (lf 7896125292435443646508) (lf 130304812884109) (lf 130304812884109)) (node (lf 1958091) (lf 1130504673351368752) (lf 1958091) (lf 1958091)) (node (lf 139104933028053) (lf 7674728330355460833316) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11879456911) (lf 6346382602065745772560) (lf 11879456911) (lf 11879456911)) (node (lf 64325255864357) (lf 1008916279908171830) (lf 64325255864357) (lf 64325255864357)) (node (lf 189121973370952) (lf 1130538761970434152) (lf 189121973370952) (lf 189121973370952)) (node (lf 9408965512754617893054) (lf 1044942872669519940) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416376969) (lf 7896161305839299887120) (lf 12416376969) (lf 12416376969)) (node (lf 2056383) (lf 1130485978969063432) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 6493992581253686394892) (lf 1925349) (lf 1925349)) (lf 3178809))) (node (node (node (lf 13221601413) (lf 136350381768720) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 1116988375703076894) (lf 12416508041) (lf 12416508041)) (node (lf 13490495625) (lf 792718756635082774) (lf 13490495625) (lf 13490495625)) (node (lf 17114718443) (lf 6493992585651732906004) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552835717) (lf 123157383241780) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122169894) (lf 1135006073821233198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206729) (lf 1130538758212337712) (lf 15101206729) (lf 15101206729)) (node (lf 13798700558169410289718) (lf 882796792335859750) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013707411) (lf 1144001176434622480) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1117004871196311624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 7231754255613330292744) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 1062977062656868440) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038606868) (lf 7379409283991684235292) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 1062934733338279944) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 882782498684698636) (lf 7315693637) (lf 7315693637)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 918823944650850332) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279761125512) (lf 1117004868377739294) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928820162629) (lf 1130500274499485732) (lf 59928820162629) (lf 59928820162629)) (node (lf 909361) (lf 9076861015148939018260) (lf 909361) (lf 909361))) (node (node (lf 9961448974183116652550) (lf 138551887462467) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 1144026467215704110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 138001863344196) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968363734) (lf 9002839867066505691184) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12147990677) (lf 1008901983706660880) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322663) (lf 1117010369022967884) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 6494001586253917896712) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 1302685) (lf 7379481341585722294300) (lf 1302685) (lf 1302685)) (node (lf 17114325167) (lf 1130500272888872972) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 6493920524759159963662) (lf 7449944167) (lf 7449944167)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 1117002669220233244) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 882790748645785614) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241481) (lf 8707610878401625505806) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490069641) (lf 123156242350110) (lf 13490069641) (lf 13490069641)) (node (lf 90673421184014633310388236) (lf 1008901985585709100) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 137999850078246) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 138552827101251) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 1117004869854134324) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 127553751547992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 7674728341350577111096) (lf 2056427) (lf 2056427))) (node (node (lf 12282224791) (lf 7822320286348798918672) (lf 12282224791) (lf 12282224791)) (node (lf 499755) (lf 139654621478998) (lf 499755) (lf 499755)) (node (lf 15101305041) (lf 1044909887320686600) (lf 15101305041) (lf 15101305041)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 774698305241579536) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 139653010391068) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 882790749048438804) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 8781532962685419290638) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 900815587818102830) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 1008922876306948140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1826959) (lf 1130517867491098672) (lf 1826959) (lf 1826959)) (node (lf 136905641074869) (lf 8781587017975575740452) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697043081) (lf 7526974222785304559632) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 1008918478931460150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1007709) (lf 1130537662727225452) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 9003074065242245660740) (lf 3227907) (lf 3227907))) (node (node (lf 101165137297544) (lf 1008923973939544080) (lf 101165137297544) (lf 101165137297544)) (node (lf 1400987) (lf 792718755695558664) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 7231871351402665394188) (lf 1990887) (lf 1990887)) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 139648916652048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 1135006072747491358) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035269) (lf 1130511268676403222) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 7231916391796985692180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046280383705464964) (lf 139650057658420) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 1008906383766503470) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 101165472350264) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 8707800042780114944038) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7748434236364146507923) (lf 7527046280379342618640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1144031966518755400) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 8781280757807751200776) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 9076870070726705397868) (lf 3162383) (lf 3162383))) (node (node (lf 14832345237) (lf 1008893188418813980) (lf 14832345237) (lf 14832345237)) (node (lf 16980091037) (lf 1098963530357309448) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 8560226075896518934540) (lf 6778560549) (lf 6778560549)) (lf 3342661))) (node (node (node (lf 1368199) (lf 123155771580444) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 1117009266424315934) (lf 3154485291) (lf 3154485291)) (node (lf 59929625468997) (lf 936838892849070116) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315726385) (lf 9076536757075279380502) (lf 7315726385) (lf 7315726385))) (node (node (lf 11745239183) (lf 954875276826345539) (lf 11745239183) (lf 11745239183)) (node (lf 1450033) (lf 1008923975952810030) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1130533261996294212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372063017957162926262) (lf 8560172052492199690288) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295670933) (lf 7527082309176361648144) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925142) (lf 138553499156556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 7674638242969750470664) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 1843357) (lf 1116988375568859164) (lf 1843357) (lf 1843357)) (node (lf 1441185969646010416) (lf 936833944040112140) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7449927719) (lf 6124994650483552600078) (lf 7449927719) (lf 7449927719)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 15369412773) (lf 1008918477186629660) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649892996) (lf 1130531059349127182) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040960235) (lf 7231916388498450808846) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 138549068849182) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 7379517379178834346028) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 1130533259983028262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675403390463148084) (lf 792723700276658212) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 10035389090457605750792) (lf 16913268803) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 1008923976355463220) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 130852286480472) (lf 16577716439) (lf 16577716439)) (node (lf 1139548161054703804) (lf 8707800052675719594040) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429905047) (lf 1135017066924408848) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 17047716064) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 8781695088973470040072) (lf 942181) (lf 942181)) (lf 3506477))) (node (node (node (lf 4630683653) (lf 819744752043212816) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7379472335485979164702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 137998642118676) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135037413930598604) (lf 9076734911060837531662) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95117487743115) (lf 123156979802158) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 136354475638828) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 1130531061630828592) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 8781695104366632828964) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11879456905) (lf 1134992877668237328) (lf 11879456905) (lf 11879456905)) (node (lf 134702591025317) (lf 1008923976489680950) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 1130538762238869612) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 1071971067906162768) (lf 3350935) (lf 3350935))) (node (node (lf 1286299) (lf 136354475409424) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 882790748243132424) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 7674638245168773726220) (lf 1990819) (lf 1990819)) (lf 3506491))) (node (node (node (lf 2617319431) (lf 774704902311346204) (lf 2617319431) (lf 2617319431)) (node (lf 15637717129) (lf 1116992773749653534) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1044920335768289302) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 7231952420594004721684) (lf 7449976937) (lf 7449976937))) (node (node (lf 1171471) (lf 963870386754863158) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 7822320302841473335342) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 1062950677531951160) (lf 14295916691) (lf 14295916691)) (node (lf 136905775440087) (lf 1062940778773020710) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139004465157) (lf 1116987275251908624) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 138555109736520) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 8707502788712033533960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440913)) (node (node (lf 1302559) (lf 6641602571436743295004) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 698136016963354636) (lf 516127) (lf 516127)) (node (lf 15638241445) (lf 1062926485121859596) (lf 15638241445) (lf 15638241445)) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 136349911375900) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452171) (lf 1135024764445442078) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1130531060825522212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860241) (lf 7231916392896497319958) (lf 860241) (lf 860241))) (node (node (lf 11745222791) (lf 136353133387852) (lf 11745222791) (lf 11745222791)) (node (lf 401455) (lf 136354475655214) (lf 401455) (lf 401455)) (node (lf 134705007206597) (lf 1130537660042870852) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775456441) (lf 9076680886557006659632) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47830836371475) (lf 1116991673298485264) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 139654889832524) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8781442887394336833544) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 303139) (lf 1008905283046899740) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1130531059214909452) (lf 1613893) (lf 1613893)) (node (lf 1908967) (lf 7674521152677973508110) (lf 1908967) (lf 1908967)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3244399) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 7896026204447548293148) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 698140415144149006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023655) (lf 7674584203072756809742) (lf 2023655) (lf 2023655))) (node (node (lf 9731907719) (lf 810737553727979550) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964965) (lf 138555109392414) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 1130500274633703462) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 7674674279463350894614) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854093) (lf 139651667558467) (lf 26939175854093) (lf 26939175854093)) (node (lf 401425) (lf 139654889586734) (lf 401425) (lf 401425)) (node (lf 1098999269653364884) (lf 1044949473161969744) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1121531563521933496) (lf 9002947953457562779696) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256632915856606773254) (lf 7822239221555506102288) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515703) (lf 139653010849876) (lf 1515703) (lf 1515703)) (node (lf 1827031) (lf 7674728314962298044424) (lf 1827031) (lf 1827031)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1144030864054321180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646727) (lf 738675560972320788) (lf 1646727) (lf 1646727)) (node (lf 9224444023324234301610) (lf 9076590795872761413646) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 123156845584428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 1117002670293975084) (lf 130304812916909) (lf 130304812916909)) (node (lf 1958097) (lf 828759092217905179) (lf 1958097) (lf 1958097)) (node (lf 139104664576213) (lf 9076590807967389319204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956873) (lf 17047683235) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 138555109572660) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549287205854937160) (lf 1071984265065775208) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1148555360443678910) (lf 8707800059272789360708) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416376981) (lf 1117004867438215184) (lf 12416376981) (lf 12416376981)) (node (lf 1564851) (lf 1130481580922486792) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 6493929530858903093260) (lf 843843) (lf 843843)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 954852740864573456) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 7379481342685233922078) (lf 12416589991) (lf 12416589991)) (node (lf 12101532535098593320968) (lf 1130538756333289492) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1135037413527748780) (lf 8781695092272004923406) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112710479126669) (lf 918833285130903604) (lf 112710479126669) (lf 112710479126669)) (node (lf 34637770711055) (lf 7896017207143898185774) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 1098975076504469552) (lf 14027432137) (lf 14027432137)) (node (lf 1684411689229664342) (lf 9076590809066900946982) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1543675923) (lf 1008893187613507600) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 139654621216822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 5534653800828964536328) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 9003074071839315427408) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 139654889340944) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 137997836812296) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 7231952416195958210572) (lf 7047258181) (lf 7047258181)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 819744752848519196) (lf 11208302727) (lf 11208302727)) (node (lf 828759099600830600) (lf 7822338308443889827870) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772246155) (lf 1130538756467507222) (lf 15772246155) (lf 15772246155)) (node (lf 7449944145) (lf 8707800032884510294036) (lf 7449944145) (lf 7449944145))) (node (node (lf 25840603750407) (lf 138550680248374) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 7896125293534955274286) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 936856485035114564) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 7674674293757002055728) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12147925139) (lf 7527055287578597376016) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 1135023668020805708) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 6493929528659879837704) (lf 15101305045) (lf 15101305045)) (lf 3277079)) (node (node (lf 12819095703) (lf 1135001674566696988) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 792710503452598284) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 9076861010750892507148) (lf 16443547813) (lf 16443547813)) (lf 3424599)))) (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 10773348927599370608674) (lf 7822320292945868685340) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747322053) (lf 1130494775464869902) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621353597059760200) (lf 7674593210272011567118) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731907717) (lf 918821190502998046) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 7527055302971760164908) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 936839992360697894) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 8781587010278994346006) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398543) (lf 123159664312355) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879686289) (lf 1144024268595068980) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254295) (lf 1071971070926241872) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 1071953475720118320) (lf 2072827) (lf 2072827))) (node (node (lf 10671546515) (lf 1135007171319611408) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 136354475982934) (lf 16711622837) (lf 16711622837)) (node (lf 1826975) (lf 936823495189987336) (lf 1826975) (lf 1826975)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 734173610343907344) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1144031963565965340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 792714906532446228) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 882783598196326414) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42332338626565) (lf 819750800632234030) (lf 42332338626565) (lf 42332338626565)) (node (lf 6936768500368374268044) (lf 1008918478260371500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663119) (lf 882802294390292528) (lf 1663119) (lf 1663119)) (node (lf 139104933028021) (lf 936838888352776228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14026940559) (lf 6641530507245635469328) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864341) (lf 1117002670965063734) (lf 64325255864341) (lf 64325255864341)) (node (lf 189121973354568) (lf 1071986464089030764) (lf 189121973354568) (lf 189121973354568)) (node (lf 3162371) (lf 1062957271447437380) (lf 3162371) (lf 3162371))) (node (node (lf 1220745) (lf 1117009265484791824) (lf 1220745) (lf 1220745)) (node (lf 1466539) (lf 738675560167014408) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 7674584201973245181964) (lf 1990885) (lf 1990885)) (lf 3211577))) (node (node (node (lf 11074183301) (lf 136349106069520) (lf 11074183301) (lf 11074183301)) (node (lf 15637880999) (lf 7379508364282998194206) (lf 15637880999) (lf 15637880999)) (node (lf 15638077641) (lf 1130500273559961622) (lf 15638077641) (lf 15638077641)) (node (lf 140203773485231) (lf 7674584206371291693076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552966797) (lf 123157382455348) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957880799342247591950) (lf 7379517380278345973806) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399313) (lf 882806692436803640) (lf 14027399313) (lf 14027399313)) (node (lf 1684411688424226870) (lf 8707745999584586399782) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 14161191059) (lf 6420241635954756255760) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1135019269705793608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 7674476113383164837896) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 1071984262045827160) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606860) (lf 7526983236581629083676) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 1130533257969762312) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 8560172032700990390284) (lf 7315693605) (lf 7315693605)) (lf 3195205))) (node (node (node (lf 1171591) (lf 918820090991370268) (lf 1171591) (lf 1171591)) (node (lf 1044936280432230536) (lf 1135019266887221278) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388872717) (lf 828752501791981604) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 6493992586751244533782) (lf 7449747505) (lf 7449747505))) (node (node (lf 9961448981879698046982) (lf 139651399090211) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715651726) (lf 1008922876441165870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 1044942876092203076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372063017957968363702) (lf 9076626843361478115376) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14295474325) (lf 1116988374763552784) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 1135024767532449868) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 747672310840082440) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 1302673) (lf 7822203199355556839452) (lf 1302673) (lf 1302673)) (node (lf 17114325151) (lf 1130504670935449612) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 7231790287708884205582) (lf 7986815079) (lf 7986815079)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3211639) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 1135017067729715228) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 1130511268139532302) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016073) (lf 8781397854696597929998) (lf 16712016073) (lf 16712016073))) (node (node (lf 1646729) (lf 123155906060318) (lf 1646729) (lf 1646729)) (node (lf 90673421238059478307651596) (lf 7379508371979579588652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 1044926383417786406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 6789194542823244169252) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 16644833443) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282405043) (lf 1135019268363616308) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 138004279394392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664527069) (lf 882806687940509752) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429708439) (lf 7896107262643771342864) (lf 14429708439) (lf 14429708439)) (node (lf 516139) (lf 139654889914454) (lf 516139) (lf 516139)) (node (lf 123709958095056) (lf 1062924286098604040) (lf 123709958095056) (lf 123709958095056)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 783715955024183312) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 138555109376028) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745221) (lf 1130511268542185492) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590573) (lf 936826793724870670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 918829986596020270) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1008923975818592300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958031) (lf 96767425839152) (lf 1958031) (lf 1958031)) (node (lf 139104664461525) (lf 9002947946860493013028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879456909) (lf 7895909104260166680592) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 1117004869988352054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778323) (lf 1108015258624950299) (lf 778323) (lf 778323)) (node (lf 3260675) (lf 9076861041537218084932) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1117010364996435984) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 1130500272620437512) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 747674509863337996) (lf 1892515) (lf 1892515)) (lf 3391803))) (node (node (node (lf 1105927) (lf 139647640952848) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 7379517371482252951582) (lf 15637815461) (lf 15637815461)) (node (lf 114912455598217) (lf 936833944711200790) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911023) (lf 7674638249566820237332) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582794) (lf 900819991971561526) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524510351) (lf 1116992774823395374) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 138001058037816) (lf 5839167571) (lf 5839167571)) (node (lf 140204444672231) (lf 8781587019075087368230) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220629) (lf 7822194185559232315408) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 136354475868232) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 6493893499862860808200) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 9076897092324469669996) (lf 3244303) (lf 3244303))) (node (node (lf 14832607389) (lf 1116979579475705884) (lf 14832607389) (lf 14832607389)) (node (lf 1564735) (lf 1130537656016338952) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733)) (lf 3424585))) (node (node (node (lf 1122313) (lf 123156242333724) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 1135023664933797918) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1130517866685792292) (lf 59928551661581) (lf 59928551661581)) (node (lf 893009) (lf 6494001593950499291158) (lf 893009) (lf 893009))) (node (node (lf 10671480971) (lf 963882476215304259) (lf 10671480971) (lf 10671480971)) (node (lf 3288719405) (lf 1117010367009701934) (lf 3288719405) (lf 3288719405)) (node (lf 134704470319301) (lf 1071964473856475204) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372058511608756486326) (lf 8707746005082144538672) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822230220957683957892) (lf 7822230214356251344912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 139653010784332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 792708307113869320) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 15100780689) (lf 7379508363183486566428) (lf 15100780689) (lf 15100780689)) (node (lf 565315) (lf 85221547114508) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 6493929531958414721038) (lf 7986798631) (lf 7986798631)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 1117004868243521564) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 1062934733740933134) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906726091) (lf 7674638246268285353998) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 7527091331768779194412) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1071947981182058534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675403389523623988) (lf 8560081973902582349860) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10035389090457605734408) (lf 17047486499) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 1144031965176578100) (lf 16308953267) (lf 16308953267)) (node (lf 14967038103) (lf 138004682096728) (lf 14967038103) (lf 14967038103)) (node (lf 1139548161054572732) (lf 8781587028970692018232) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 118209782210711) (lf 1144024266179149840) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 17047716088) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 8781713103371979554824) (lf 827459) (lf 827459)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 819734301515366416) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 7527046288075924013086) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 1044920335634071572) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930598572) (lf 1044913185855569934) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112709673787531) (lf 136351120121902) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 138553498894380) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388905489) (lf 1062946279485440048) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298276040563618513076) (lf 9076861023945032040484) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14026940553) (lf 1144000076922978320) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025301) (lf 1144031965310795830) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 1099009161364930670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3449251) (lf 1107999865461997648) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 138553498664976) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 1130511267736879112) (lf 499765) (lf 499765)) (node (lf 1089999768121016482) (lf 792710506137124876) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3522875))) (node (node (node (lf 1543626759) (lf 783715955829489692) (lf 1543626759) (lf 1543626759)) (node (lf 12416589961) (lf 7822320294045380313118) (lf 12416589961) (lf 12416589961)) (node (lf 1679563) (lf 1130531059885998102) (lf 1679563) (lf 1679563)) (node (lf 909421) (lf 7674674278363839266836) (lf 909421) (lf 909421))) (node (node (lf 17043571204107) (lf 123157517459510) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015240155279) (lf 1008916279371300910) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309215443) (lf 1130533261190987832) (lf 16309215443) (lf 16309215443)) (node (lf 136905775440055) (lf 1071947978161979430) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 46732801187861) (lf 1135001673761390608) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 139654621364296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 8781289765007005958152) (lf 1810525) (lf 1810525)) (lf 3457297)) (node (node (lf 10551816850382935736334) (lf 6715389547731715719196) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 698139315498287116) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 1107962482066653196) (lf 16443613413) (lf 16443613413)) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 138549405122588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 1144031963700183070) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 1062939682415673380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860209) (lf 7674638250666331865110) (lf 860209) (lf 860209))) (node (node (lf 11745353871) (lf 136353132675139) (lf 11745353871) (lf 11745353871)) (node (lf 3288719377) (lf 138553498910766) (lf 3288719377) (lf 3288719377)) (node (lf 121510330671253) (lf 1107993270875504708) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641238713) (lf 936845485422542896) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47832446984211) (lf 1135006071807967248) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655861) (lf 1008923978502946900) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 9002803816279254106120) (lf 6376054815) (lf 6376054815)) (lf 3473695)) (node (node (lf 319523) (lf 1116991674103791644) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1062934733606715404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 8559964868217642598414) (lf 15638257831) (lf 15638257831)) (lf 3260777))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1008906382558543900) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1130485979371716622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 6494001589552452780046) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 819744752982736926) (lf 9731907719) (lf 9731907719)) (node (lf 26941055082509) (lf 139654621020190) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1130504672680280102) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577896691) (lf 7674728322658879438870) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 123159530078275) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702701) (lf 1008906384169156660) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1130531063778312272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905708339384) (lf 9076734929752535203888) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10256777031044682629126) (lf 7896026197850478526480) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 138555109834836) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 882780299661443080) (lf 17114587351) (lf 17114587351)) (lf 3326245))) (node (node (node (lf 729663413244969092) (lf 3383707) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10847144912193109418018) (lf 1008923974744850460) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1892567) (lf 747682760227078164) (lf 1892567) (lf 1892567)) (node (lf 1941613) (lf 7231952417295469838350) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 136350985904172) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 1144024268058198060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712271) (lf 828759098861748272) (lf 1712271) (lf 1712271)) (node (lf 139104664576181) (lf 7674674287159932289060) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316511015049) (lf 17047716003) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 7527172402059630149686) (lf 29140480991253) (lf 29140480991253)) (node (lf 189121973370964) (lf 1130534363923857512) (lf 189121973370964) (lf 189121973370964)) (node (lf 1148555360443547838) (lf 8781587035567761784900) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1237129) (lf 1135019265947697168) (lf 1237129) (lf 1237129)) (node (lf 1564843) (lf 698139315229851656) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 7231799293808627335180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 123156242235408) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 7895990176750040891422) (lf 11879637129) (lf 11879637129)) (node (lf 14027399365) (lf 747682760361295894) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 8781713106670514438158) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 954862087988478004) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 1008905284254859310) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 1130537658700693552) (lf 15101206733) (lf 15101206733)) (node (lf 1684411689229664310) (lf 7674674288259443916838) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 5570207763) (lf 1116979578670399504) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 139654889652278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 6493884492663606050824) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 9076861048134287851600) (lf 3227913) (lf 3227913))) (node (node (lf 10478020865789331144716) (lf 6346391615862070296604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 1044920334828765192) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 828739303156154380) (lf 7047258149) (lf 7047258149)) (lf 3473729))) (node (node (node (lf 1122439) (lf 819740898585133084) (lf 1122439) (lf 1122439)) (node (lf 1044936280432230564) (lf 7896125284738862252062) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 8781587009179482718228) (lf 7449944113) (lf 7449944113))) (node (node (lf 81604190059559036492267526) (lf 139650191876150) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 1008918478394589230) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 1130517868833275972) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323383) (lf 828759094365454384) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14295408787) (lf 7822203192758487072784) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 1144030867275546700) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305037) (lf 6493992579054663139336) (lf 15101305037) (lf 15101305037)) (lf 3293463)) (node (node (lf 14966579343) (lf 1144008873821437980) (lf 14966579343) (lf 14966579343)) (node (lf 17114325175) (lf 792718755963994124) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 5534689832924518449166) (lf 15369543845) (lf 15369543845)) (lf 3178841)))) (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 7896107269240841109532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 792718756098211854) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016103) (lf 747675609374965774) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122437) (lf 954852741804097566) (lf 1122437) (lf 1122437)) (node (lf 90671650296583557193433100) (lf 7822203208151649861676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 1130517866820010022) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 9076861016248450646038) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 123159664312387) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318457409680) (lf 7896125296833490157620) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856315822162) (lf 1130534362313244752) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2089211) (lf 1107982273275953200) (lf 2089211) (lf 2089211))) (node (node (lf 12282159251) (lf 1144014370574352400) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 138553499238486) (lf 16711622837) (lf 16711622837)) (node (lf 17114587295) (lf 8560226073697495678984) (lf 17114587295) (lf 17114587295)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 711647910458277904) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 136354475507740) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852101) (lf 1130500273425743892) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639725) (lf 8560172033800502018062) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957921293) (lf 900815587817930787) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 1117004869317263404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681615) (lf 1130511270421233712) (lf 16040681615) (lf 16040681615)) (node (lf 136905641205973) (lf 8560226089090658467876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940489) (lf 6715317483540607893520) (lf 9731940489) (lf 9731940489)) (node (lf 33538661720085) (lf 1144024268729286710) (lf 33538661720085) (lf 33538661720085)) (node (lf 778333) (lf 1130534364192292972) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 1071964470836396100) (lf 3195139) (lf 3195139))) (node (node (lf 1515669) (lf 1135023663994273808) (lf 1515669) (lf 1515669)) (node (lf 1466523) (lf 747682759421771784) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 738667310608580620) (lf 1876131) (lf 1876131)) (lf 3277113))) (node (node (node (lf 13221666949) (lf 138549405024272) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 7822230222052832739358) (lf 15637733513) (lf 15637733513)) (node (lf 14027399305) (lf 1130504671606538262) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 7674593213570546450452) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 136351522775092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169870) (lf 7527091332868290822190) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206673) (lf 1130511270958104632) (lf 15101206673) (lf 15101206673)) (node (lf 140204444672243) (lf 936839987864404006) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12013723795) (lf 6641602564839673528336) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1144026468960534600) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 630578720528236552) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 1108015258624950360) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663780156267462668) (lf 7822131141761518780444) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1071941932593037320) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 9076680866765797359628) (lf 7852564549) (lf 7852564549)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 954852741669879836) (lf 11208417415) (lf 11208417415)) (node (lf 1044936280432214152) (lf 1144026466141962270) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 51132727140365) (lf 882795697320525860) (lf 51132727140365) (lf 51132727140365)) (node (lf 893033) (lf 6789140491931134230550) (lf 893033) (lf 893033))) (node (node (lf 9731956875) (lf 139651399090243) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715618958) (lf 1117009267498057774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762089264516544363790356) (lf 1130531062973005892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372063017957968232630) (lf 7674728336952530599984) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12147925125) (lf 1135002773273034768) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 1144031966787190860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 6789194527430081380360) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 1843359) (lf 7895990175650529263644) (lf 1843359) (lf 1843359)) (node (lf 1144019320927797406) (lf 882790748511567884) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047274535) (lf 7674512145478718750734) (lf 7047274535) (lf 7047274535)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3228023) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1144024266984456220) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964864197) (lf 936833944174329870) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1117020816129425608) (lf 9002758783581515202574) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1138699) (lf 136350381883422) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 7527082324569524437036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 1130531060959739942) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1675403390463279188) (lf 7231916400593078714404) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10035244958226898321416) (lf 16644833347) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12148170899) (lf 1144026467618357300) (lf 12148170899) (lf 12148170899)) (node (lf 16577650899) (lf 129752774836312) (lf 16577650899) (lf 16577650899)) (node (lf 139104664527037) (lf 936849883469054008) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159239) (lf 1008916277358034960) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 16913465568) (lf 417835) (lf 417835)) (node (lf 843877) (lf 1071931485487562760) (lf 843877) (lf 843877)) (lf 3391789))) (node (node (node (lf 4630618117) (lf 783705504496336912) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 139654621003804) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 936833944576983060) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497500845) (lf 8560226076996030562318) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 80999653353768227677749252) (lf 954858789453594670) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 1117010366875484204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065159822) (lf 138000521166896) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104664461493) (lf 9076734923155465437220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026940557) (lf 1008892088101863440) (lf 14026940557) (lf 14026940557)) (node (lf 134702322573461) (lf 1135019268497834038) (lf 134702322573461) (lf 134702322573461)) (node (lf 778315) (lf 1108015261108060268) (lf 778315) (lf 778315)) (node (lf 3293443) (lf 1044949469739286608) (lf 3293443) (lf 3293443))) (node (node (lf 237595) (lf 1135024763505917968) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 828747552714588168) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 6789194529629104635916) (lf 1990891) (lf 1990891)) (lf 3440955))) (node (node (node (lf 1006706695) (lf 734173611149213724) (lf 1006706695) (lf 1006706695)) (node (lf 12416491657) (lf 7822239229252087496734) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 85222218203158) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718383) (lf 792714904183635988) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980775231620) (lf 918834384642531382) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015240155303) (lf 1135007173332877358) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 1044936279022436408) (lf 14430150867) (lf 14430150867)) (node (lf 140204444672215) (lf 9002947947960004640806) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004465171) (lf 7895981161854204739600) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 138553499123784) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 6789041405042750504968) (lf 2056395) (lf 2056395)) (lf 3375377)) (node (node (lf 103914386137229) (lf 1134993977985187868) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 1107970729612066824) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 9002947933666353479692) (lf 16443580645) (lf 16443580645)) (lf 3391821))) (node (node (node (lf 40133315338247) (lf 123155771842588) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234443) (lf 1144030864188538910) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 90170356072484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 892977) (lf 7674593214670058078230) (lf 892977) (lf 892977))) (node (node (lf 11745222795) (lf 123158993854540) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 1135024765519183918) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 1130534361507938372) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554793) (lf 8781532981377116962864) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 7896017190651223769104) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 138555109769292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 8560081958509419560968) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 1843345) (lf 7527082315773431414812) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 137998105247756) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 6789077437138304417806) (lf 16040927463) (lf 16040927463)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1144026466007744540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 1130533258372415502) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726059) (lf 792711605648752654) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 810742501865848876) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 1008906383632285740) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1130534359494672422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028083) (lf 8707655926492527198244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79724190736521) (lf 17047486627) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 136354475704372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650839) (lf 138005219033176) (lf 16577650839) (lf 16577650839)) (node (lf 1139548160517701820) (lf 9076861034940148318264) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7896026205551422750854) (lf 7822338300747308433424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 129752774959212) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 9076861008551869251592) (lf 827427) (lf 827427)) (lf 3408175))) (node (node (node (lf 9463472261) (lf 900809545336029200) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 7895981169550786134046) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 1130531059751780372) (lf 57729796874249) (lf 57729796874249)) (node (lf 1067481769849749676) (lf 1062927584633487374) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049483) (lf 138550142591022) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060943) (lf 139653010522156) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448785) (lf 1130533260654116912) (lf 5436448785) (lf 5436448785)) (node (lf 9150688575524852891828) (lf 6789194543922755797030) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14027202705) (lf 7379409277394614468624) (lf 14027202705) (lf 14027202705)) (node (lf 134702859460773) (lf 136354475720758) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 1108016360619688046) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 8707908152260916215888) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 139653010292752) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 936833943771676680) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 8560081960708442816524) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 783712101566103580) (lf 2617368583) (lf 2617368583)) (node (lf 15637881009) (lf 1117002669354450974) (lf 15637881009) (lf 15637881009)) (node (lf 15772262603) (lf 1062934734277804054) (lf 15772262603) (lf 15772262603)) (node (lf 7449976913) (lf 7674728321559367811092) (lf 7449976913) (lf 7449976913))) (node (node (lf 17043571204103) (lf 123157516673078) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403519221903) (lf 1117002670428192814) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1130534360702631992) (lf 14430134419) (lf 14430134419)) (node (lf 136905775308983) (lf 8781713119864653971494) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10182981046450943836164) (lf 1144008873016131600) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 139654889799752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 6493920521460625080328) (lf 6241820749) (lf 6241820749)) (lf 3195157)) (node (node (lf 10551960982613777399830) (lf 7895981168451274506268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 738675560435449868) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 8707908114877520871436) (lf 15906676933) (lf 15906676933)) (lf 3539285))) (node (node (node (lf 1188989884648439812) (lf 138548934631452) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15771984011) (lf 136354475524126) (lf 15771984011) (lf 15771984011)) (node (lf 114912724082885) (lf 1071946881670430756) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 792716003695263766) (lf 7047094321) (lf 7047094321))) (node (node (lf 6420178585566483398790) (lf 138552156643404) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 139653010538542) (lf 3288702993) (lf 3288702993)) (node (lf 134704470204565) (lf 1130538759554515012) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437736) (lf 8560226095687728234544) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 30238650327047) (lf 1144013271062708240) (lf 30238650327047) (lf 30238650327047)) (node (lf 171527639580724) (lf 1144031967324061780) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101321431) (lf 9076590792574226530312) (lf 15101321431) (lf 15101321431)) (lf 3178789)) (node (node (lf 1351843) (lf 7379517370382741323804) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 1130533258238197772) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577847527) (lf 8781325797102559870990) (lf 16577847527) (lf 16577847527)) (lf 3309929))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 1116992773615435804) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 738675560569667598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892519) (lf 6789149494732342476814) (lf 1892519) (lf 1892519))) (node (node (lf 1122439) (lf 900809546275553310) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 139654889455646) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 882796796832153638) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 936831191771381782) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 136353670258772) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524526737) (lf 7527172400960118521908) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269653250196) (lf 1062963871671484496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905574121656) (lf 1044931877553242160) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10256777044238822162438) (lf 1008906381753237520) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 139654621462612) (lf 16711622839) (lf 16711622839)) (node (lf 14967038111) (lf 8560172030501967134728) (lf 14967038111) (lf 14967038111)) (lf 3162407))) (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1117010365801742364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761415) (lf 1130494775867523092) (lf 1761415) (lf 1761415)) (node (lf 7315497005) (lf 7674674275065304383502) (lf 7315497005) (lf 7315497005))) (node (node (lf 42332338626571) (lf 138550009159724) (lf 42332338626571) (lf 42332338626571)) (node (lf 130303739076749) (lf 7822338316140471222316) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 828759096714264624) (lf 16040730767) (lf 16040730767)) (node (lf 139104933028069) (lf 9076626836764408348708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114908697059465) (lf 17047715907) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638464533) (lf 7822320307239519846454) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205854937160) (lf 1130537662458789992) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1148555359906676926) (lf 9002947964452679057476) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1515671) (lf 1144026465202438160) (lf 1515671) (lf 1515671)) (node (lf 1564827) (lf 698140414741495816) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 675616915825278988) (lf 1892581) (lf 1892581)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 123154966536208) (lf 11074117765) (lf 11074117765)) (node (lf 15637815463) (lf 1008901984646184990) (lf 15637815463) (lf 15637815463)) (node (lf 15638012101) (lf 1130494776001740822) (lf 15638012101) (lf 15638012101)) (node (lf 1648378493627318318) (lf 9076861011850404134926) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95118293049477) (lf 963869287243235380) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 1116991675311751214) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027432081) (lf 1107982275759226928) (lf 14027432081) (lf 14027432081)) (node (lf 1684411689229533238) (lf 7674728331454972461094) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 10134659219) (lf 1134993977179881488) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1008918480139419720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 6789032397843495747592) (lf 1827027) (lf 1827027)) (node (lf 3260681) (lf 9076870055333542608976) (lf 3260681) (lf 3260681))) (node (node (lf 10478164980977407000588) (lf 6641539521041959993372) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 1130531058946473992) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 7674728317161321299980) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 900809546141335580) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881714614408) (lf 1008918477320847390) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921869) (lf 792723704772952100) (lf 44535388921869) (lf 44535388921869)) (node (lf 909393) (lf 9002947938064399990804) (lf 909393) (lf 909393))) (node (node (lf 9961376916589078724614) (lf 918844286085726280) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959783715651750) (lf 1117004869451481134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610133) (lf 107762542116932) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310192311) (lf 8781478938181588418608) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537312389) (lf 7895990169053459496976) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 1008923977966075980) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 7674584199774221926408) (lf 16980386013) (lf 16980386013)) (lf 3326231)) (node (node (lf 8191210140077751713934) (lf 6715398554930970476572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 792710508485935116) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 6124985643284297842702) (lf 1892455) (lf 1892455)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1008916278163341340) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 1130500273023090702) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712016101) (lf 8560036925811680657422) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187977) (lf 963859941058854942) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 7895990184446622285868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 91269867700262) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 6494001601647080685604) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 138552827732054) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 1008918478797242420) (lf 1466419) (lf 1466419)) (node (lf 12617996333166656897046) (lf 1098992668690514000) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2056435) (lf 9076861030542101807152) (lf 2056435) (lf 2056435))) (node (node (lf 14429642899) (lf 7527172381168909221904) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 139653010866262) (lf 2039993) (lf 2039993)) (node (lf 15101321425) (lf 8707800026287440527368) (lf 15101321425) (lf 15101321425)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 774708755769425936) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 138553498763292) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874309) (lf 1130504671472320532) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 8707745986390446866446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143965709) (lf 900815593925050414) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 1144026467081486380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1958111) (lf 936845489918836784) (lf 1958111) (lf 1958111)) (node (lf 136905641205941) (lf 8707800041680603316260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 97316510998665) (lf 7379400270195359711248) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 7896125297933001785398) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 1099008061853302892) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847))) (node (node (lf 1515657) (lf 1144030863249014800) (lf 1515657) (lf 1515657)) (node (lf 2056371) (lf 1130494775062216712) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 6494001588452941152268) (lf 1925351) (lf 1925351)) (lf 3309881))) (node (node (node (lf 13221798021) (lf 138548129325072) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 1116991674238009374) (lf 12416589989) (lf 12416589989)) (node (lf 15638012041) (lf 882790749182656534) (lf 15638012041) (lf 15638012041)) (node (lf 17114718439) (lf 6789194534027151147028) (lf 17114718439) (lf 17114718439))) (node (node (lf 7526974222789667537028) (lf 138550546030644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957943850287122137102) (lf 7896026214343152943150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1008921229187940496) (lf 936849887965347896) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775538391) (lf 8560226090190170095654) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161207443) (lf 7379472327789397770256) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 1135023667752370248) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 8559919828922833928200) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 9076861061328427384936) (lf 3244301) (lf 3244301))) (node (node (lf 10537312397) (lf 7895918118056491204636) (lf 10537312397) (lf 10537312397)) (node (lf 16980091053) (lf 1130534357481406472) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 936825694213242892) (lf 7852564517) (lf 7852564517)) (lf 3293509))) (node (node (node (lf 1237127) (lf 963859940924637212) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1008922875367424030) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1130511269615927332) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726417) (lf 7674584207470803320854) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731956871) (lf 954875282128011340) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 1135023666007539758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 1062957274601717828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150697582724241866934) (lf 882802289893998640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 7379508356586416799760) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 136354475901004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 7231916385199915925512) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 1286289) (lf 1008901984511967260) (lf 1286289) (lf 1286289)) (node (lf 466993) (lf 1130511268005314572) (lf 466993) (lf 466993)) (node (lf 7986864231) (lf 6051207674188580175886) (lf 7986864231) (lf 7986864231)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 7896125283639350624284) (lf 12148056197) (lf 12148056197)) (node (lf 954875284611965060) (lf 1044920335231418382) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449976939) (lf 6789194530728616263694) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 138549405138974) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 1008905284120641580) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1062940781927301158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1675403390463279156) (lf 7674638258362913259556) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10035389090457605750796) (lf 16913268899) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308936883) (lf 1008922876843819060) (lf 16308936883) (lf 16308936883)) (node (lf 14430134423) (lf 138004547862616) (lf 14430134423) (lf 14430134423)) (node (lf 1139548161054703836) (lf 8560226100085774745656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429642887) (lf 1117002668414926864) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558540946620442) (lf 17047683296) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 810737552788455440) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 139654889439260) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1130517865612050452) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 8781587005880947834894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017446539126980612) (lf 123156980588590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1144031964639707180) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1044931880975925296) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 1062939679261392932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559501) (lf 1116978479158755344) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973625493) (lf 1144026467752575030) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007711) (lf 1108015258960576620) (lf 1007711) (lf 1007711)) (node (lf 3318163) (lf 1062963868517204048) (lf 3318163) (lf 3318163))) (node (node (lf 253979) (lf 1144031962760658960) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 1130504670667014152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 7231916387398939181068) (lf 1925283) (lf 1925283)) (lf 3473723))) (node (node (node (lf 1543577607) (lf 711654507528044572) (lf 1543577607) (lf 1543577607)) (node (lf 15637880997) (lf 1008906382692761630) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249731208) (lf 137998776336406) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 9002803822876323872788) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980976582788) (lf 954863187500105782) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 1144014372587618350) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 1130531062167699512) (lf 16309199059) (lf 16309199059)) (node (lf 140204444672183) (lf 1044926379995103270) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190509587) (lf 1008900884195016720) (lf 46731190509587) (lf 46731190509587)) (node (lf 30239992635415) (lf 139653010751560) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 639585919782993928) (lf 1663131) (lf 1663131)) (lf 3408145)) (node (node (lf 8117414155484147122316) (lf 6420241642551826022428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 1130538755527983112) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1044912086343942156) (lf 15638241477) (lf 15638241477)) (lf 3457357))) (node (node (node (lf 1188959098322862084) (lf 136350381867036) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772000427) (lf 1117010365935960094) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 1044925283906158628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315529777) (lf 6789194535126662774806) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671480967) (lf 123158993141827) (lf 10671480967) (lf 10671480967)) (node (lf 3288719377) (lf 1144031964773924910) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319253) (lf 1098986071620747332) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554745) (lf 9002893910262034235440) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30238650327059) (lf 1008905282241593360) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 139654621397068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976408625308) (lf 8707655911099364409352) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3408159)) (node (node (lf 123155906789520) (lf 7896017197248293535772) (lf 123155906789520) (lf 123155906789520)) (node (lf 680003) (lf 1044920335097200652) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 7231799294908138962958) (lf 16577798375) (lf 16577798375)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1008922875233206300) (lf 1368103) (lf 1368103)) (node (lf 1761481) (lf 1071941932995690510) (lf 1761481) (lf 1761481)) (node (lf 16040943819) (lf 8560081961807954444302) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 918828892922937388) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712331) (lf 1130537658029604902) (lf 1712331) (lf 1712331)) (node (lf 136905641320661) (lf 8781442902787499622436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731956877) (lf 17047486531) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 138553498959924) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1062977065811017832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9335178535360133824700) (lf 936856480538820676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237141) (lf 7896125277042280857616) (lf 1237141) (lf 1237141)) (node (lf 1548443) (lf 698134917183275016) (lf 1548443) (lf 1548443)) (node (lf 876647) (lf 6789041407241773760524) (lf 876647) (lf 876647)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 900799095143686160) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 1008900885134540830) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 1062934734143586324) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930401964) (lf 1071934784022446094) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95117487743109) (lf 819754099167117364) (lf 95117487743109) (lf 95117487743109)) (node (lf 25841409253391) (lf 7379508373079091216430) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 1071953478740197424) (lf 5436416017) (lf 5436416017)) (node (lf 9298262528114529304756) (lf 7674638259462424887334) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7674638247921714299016) (lf 7526983229984559317008) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322458773) (lf 138553498976310) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 1130538762373087342) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 8781695128555888640080) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 138555109277712) (lf 1269899) (lf 1269899)) (node (lf 499741) (lf 1130517864806744072) (lf 499741) (lf 499741)) (node (lf 7315726437) (lf 8707655913298387664908) (lf 7315726437) (lf 7315726437)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 810737553593761820) (lf 2617434119) (lf 2617434119)) (node (lf 15637815433) (lf 1135017067863932958) (lf 15637815433) (lf 15637815433)) (node (lf 1925323) (lf 1071941933532561430) (lf 1925323) (lf 1925323)) (node (lf 7449976881) (lf 936830092259754004) (lf 7449976881) (lf 7449976881))) (node (node (lf 25840603766799) (lf 136351656992822) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 1135017068937674798) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771796639890) (lf 1130537659237564472) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310421719) (lf 9076861025044543668262) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10182981059645083369476) (lf 6715398548333900709904) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 1008922878454431820) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 7231790284410349322248) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 1008900885000323100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 747682759690207244) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 8781695091172493295628) (lf 15906676901) (lf 15906676901)) (lf 3359063))) (node (node (node (lf 1188989885118226438) (lf 139648916750364) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8633859947400709554314) (lf 138553498779678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323595) (lf 1107975678689460260) (lf 130306155323595) (lf 130306155323595)) (node (lf 663601) (lf 8560081966206000955414) (lf 663601) (lf 663601))) (node (node (lf 1187857) (lf 138552155930691) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 138555109523502) (lf 401453) (lf 401453)) (node (lf 1098999269653364932) (lf 114359611883600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1121531563521933496) (lf 8707800048277673082928) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 47832447049751) (lf 7379517363785671557136) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 136354475966548) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 7231952413996934955016) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 1368227) (lf 7527091322972686172188) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 1071941932861472780) (lf 46734412128261) (lf 46734412128261)) (node (lf 1958119) (lf 6493992582353198022670) (lf 1958119) (lf 1958119)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p29147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11141a681a71faa10a42d886030bf22a4c2ac814f09be13cc0ce870303c61ca45ad4a93890a3f3413441d3952638841a6810d021e03fc02c805500a638447638ebf1916382c64681e105b60b4c16e8ed3095612c47f2819d002a05340a783b70ab2074c0fb85631fb2196c7684fe580b2043c02a8a93021a38847088e0b01fe01d4763819f1c9a069c7628ecd03c23afc16e8ed3096212ac6468c8b0a12145c20f85591f1e3f9476886591d9e175c7f3c4150aca15cc0fb4fe58bba123420a4fd98bba123420e4f8f89c213e47c7832b1da938461a680ff00b2015402984a51c12111424f84a30942384c7ea84290b4e17e470786591c22121c267841903da00540ce4fd5888a30246058fd89827106420d8aa38ad61562549ce21021a043c03a80ff00aa01cc0058001033e069c6098a931c3637b471382d9048e08ec71b8e351c0617a47f14a9380a607fc30380a505ae0b7c1718eed1ca63b8c77d8cb1195e3f5477e84470bae09042148e97095612c42848517064e15647c784e109ce1054781848d1dfe188c157828b0b762a8c3508a929f1f00240008f8e9fbb20843ae4fd585ae0b8c7808caf19620b8416f81e100a607fc304881184da013c25584b101ea00940a6814f076e156440886591dfd20460e9804f0bca123420e856303ed1cde39b88109827014c3038e21021a03fc02a8fdd05ae091c6098c1718323f6c7164c21893e128428b85589827015405280ff00ea04347108fdd05b20b5c303819f00a6127c250807303163f5c7e884290a2e0b5428e86591fc90b566108c1f0ab1062e250849f05ae067c26484451822304c7ea814d029e062c16a855903a607da7f2c4a1093e091c18282d7034e067c05281930a2e107c7eb8fd11fca133c0f887051eae28427f2c4c5090e07dc60d8fc49fc717141938fe18c16083c7efcfc90ff13f76029860700aa129470c8c0f181a3f6e2228429093e12847ecc5170ab23f462c88485099d3f362f2804f08313e563f787ce9c4338841a6810f00ae01640298f951f9a3e9c73a4fcd833e043c03a80ff00b201540298fa71c163b3472681e101fa007c0ce85091f953e561a68e211f2a015c02c805500a63e9c6f8c4a51be13e560cf8f949f97139400480011f953e3e0af8f8f0a4d3f26410877e9f2b01d407f805900aa014c7d3849f094a128c2508e0d181630246f38e1309ca3f34707844b1f293e3628485269c430d34087807500ae016402a8e211f3a3f0c25284a31be237f43c2c247047637ec6f785e90b86002c0008f8d0c1602c43ff820d0e731ce43c24f9d9c42067c7e88f9d021e01d402c805500a600240008fc91c16393476682dd09ca3b4c7e68ecf0bf210a42848fca9f930b6416b8e371bda38cc27282471f9a38d27cec3f9021e01d402c80730012000422b82471c9a3b34272852b1f923e727e8ce21014a3f440cf83f900ea03fc02c805500e6014c24f84a5094612847eb8de71c1a302c7098c0909ca3f347078f958bf23e527ebc1ff05a2181c214823b031e01440128fd3837e028a7e8c19f1c4202947e981bb01f6062c1fc807500b201540398053093e128c2258fd11fab07fc16880a3047601440124fd3899203fc05281f7037201d402c805500a6127c25284a30942107c225819d029a053c7e2854303a60b547e8cde71c1a383c7098fbb89ca3f3216ac2d505a20eda710c10d021e015c02a8fbb021a043c03a819f034e38843e6c05900aa003400480011c363afc7298ee31df612cc2728f011f9a3bf412087cd1d2d38860cf8e211f9d1f362e883270f9a101a7e6c00d00023f327e7c10d00ea03fc02c805500a6127c25284a1181e30347028e1d1bd2181c2728f958852142428b85590b223e5423284ce9c43067c086807500aa387e0068001094a128c2258e1d1bd2387c71084e51f9b170c2f4860b1f16101a7e5c5271f2a3f263f38821015e1d740ae4fc7900a1fa27e2c5590742075a7e1cdf905ae39d27e0c21300493efe2528fb49f7b007c0ce4fbb9cf63ee62528df29f6f1c343934fb589460baa6fbc2d71bed3ece38682390c0218143944fb183fe08e27d7c16502de00927d6c4a5195d3eae2b585009f531c342c486550e4d3e9e0ff860704713e963e588210f551d3e40b874e9f1b17a47c647cd82be1f343afc8050ebd3e8e34286b89f1f3e3c3ae4fa18ace0f2c7cfc70b0e393e7600680010a563e4420147e390421f2a3efc8250fbd1e5641187948e771cec3f14f9b8f9e1fbc3c14f998ae2126a7cbc61308ad3e56006800108063e4e2938f918f963e3e41087e68f471e8c40e876c8e471c343914f8d801a00042e184050c163e2e3e588210ff13e2618182f912c13e1e34384de901317dc30a473d8e7a20227c2c3ab05dd3e0e1008203076d3e0613982b09eff03641774f7d8e160f3c31b871e9ed70f547b54f7b8e7a1d6c08b4f798f821dae411876a9eef08441e382aa9eeb1f043d0c8230f413dce41e80249ee30c4c13983c7076d3dbe17f8303129d3db61e3821105653dae188835c9ed3178420d4f678efa3d9640f87868f3f202c3cf479b904a1e6a0a3c14700493d8e26a85029ec31efc3bac8250ee93d7e1e382ac8e7f1cfc3b84f5d836a02b40e58f5b822e3d663b588230ead3d5e7ab8aad015e25627abc0ad0166268a22ec45d09253d5631183b10ab1) (q (ReplayFast.packedGroup 6 0x3d1e34286f70ddd3cfe0fd814306a208a40c3878d069720143b1434786960e6c1a34f1b82d615bc28148138b4a1b0c3f9882110253c061f48fa89dab1144769c5d70c29190e2a1853d07ca1c92005c6d7001518fe32185a90c7d1e5e40587969da3179410e4ec589ea156275fc09b01993a2e34286ba9ceb0f841b64e658b720092731c5a70b52195a726c7bd0ffd08360fc80330516083271bc09b01f938b604d80d08de31a1435e46ed8dda16c43784e2183fe387e30282389c37158c2b2841c8f770e5c3e387ba8f4f20743d34e158136033a709c1bf0372033a708c4d70d21383e1008275004938261a982289c0f00742dd480f900a203a700c39f07620aaa6fec1ff0c0216ea6fdc2291bf33d943a04df780f61dfe3bf8df590421d0a6f8cf650fed1f6e40e87da9bdf010c20d4ded8b761c3c34585589bd7013420d4de7801e1df440f872a9bcb0fcc2024c378a8a155c24a4c0583f20832593c70f164d300e1f985c3085e1012593c6870ab12a6619385c5006e083a549c5c30866182a2c3c37d0f0e207c3d441938d6e1c6a06bc1930b0e079a069c58d07d61c9a009c0d30026035a3e6c56b081612523c2c70d0b0a1b9c392472f8e1a1b34392452f8d661a8c2dd447b8c320d7a23bc4770a5e11ea396c70b0ada1aa438f45118a221c7639d877886cf15c438e436388be1c442c486490e4e0e94311435f8e161c6c38e86850bb616ea16dc04d082d0a8e3a1829b801e1cbc39641e38e1a1b3439285470d21074e1f487288317175c20a414d8b8a0832005c3e50e450026004810d021e01d402b805900aa053473d8df91cea3f0c123823b1cde002c2598e8a80173a242f485c501fe002c00087cc829b002402b805900aa37c40a6800900ae015425284a31bf905360a6818b0476091c004807501fe015c02a800b000212946fd8a931bdd062e0a682d7045a0534004810d00ea03fc052805700aa1e140f1414d8012043402b80551f71028627984f90ab1003636485990c15002605081d3021e01d402c805503160a6c70581e11d9a069c762819f1c9a03fc02982a300123b3c2fc8429088e3b1c00682531d21028e18d83b6801312cc76980531c223eec7488ec70012028c07e400989663b4c7dd8ec71c223a4425884ab003e00240a642d38ad61262004c5e5009e07f46468c8b053e087418f800909c2139c7ec8ed51f0e15620a6ced30cb23b42051c5e5009e07f46468c8b00a60b6c16980f5060a3f9410e814d063e0edc00480a309ce3b52151c1e11d9a069c762819f1c9a323464580ff0a12146c28b81991f963b1c20f84ab0ab23e3c59384e71daa17847f3429b8142015402c84a51c1a069c0cf8de703a601d4029829b05460cf622582e18bf210a2151c05500b2128c70984a1093e381c6048c0b00e6383c1348fbb1c12111402785e51f9a3f8424284e10ab20024279832b1c290a6e050805500b21294706819f1bce01d407f85090a363f2c704849f1fa9062e050810d021e016402a8e05094a3afa051c5e1009e0a6c19e821c81430b841b1836706d60d7c0c580a303a6043c03a8055001600040cf81910142389c71c8ded048e08ec71a8a991c05028607f80530016000416b84b301fa091c11d81bf01420a8c7a38eb11cca3c6c79f8a998bd63f8a151c0ff001600041518ea51e2e2a4e2e285e90f9b182c3fc830d0e5e0a0460242a3854630dc6398e111a090a8e0058001076e0c3415187cd1cc23ab479e83270b960df410788119f921eaa3e6c6591cc6384475742e18316028c087807500aa014c7d382d705b2091c11d82431c4e38dc71a8e03033e38446f6418b8146181c086810f00aa386c0c58eed05c2014c0cc84290966111c78086611df90b86051810d021e062c77680551c36181c0ff81d300ea03fc03980531f4e0b8c16f82e10f9a111c21484b10a3a1ca459647cd834e3c040f08caf1962204477e400980120004549837c8317028c086810f00ea067c0d387cc8147181c03a805500a6300c25280a303163e9c1af824704762a62602c77f04192a66029819f033210a425184451c6238947168e011c2237aa0c5c22d1806181c0298305014603fc25281d300ea029402a8073033e127c250818b08522a647eb8517015a3f444fe81b91f89028e60184a503fe014c24f8c051f4e08ec051400d8ba2003400084e5064e101c7d2837c81470fe407f80a500e6014c0cf818d00a200940df80a304ea0c32607cf57143602c44f04c05845a3e72394c70d0e51300e303810d01fe015402984a5181e30346018fdb1c31300e02a8075021a181c0298c030852067c70f4c03883e067c7e742d1900a1eb20e9c10d021e029471081d3069a015c02c805500a60b4473d8e751f863e9a168c34d00ea03fc02b805900aa37c40f1c05700aa014c0ff86071f4e37dc2228429093e129425184a11f7230146018dfd05a2091c11d8243014637ec6f78df51fa2156426e8025009a078c1938de49bef37dc73c4fe583fa013c0124fe1883a130c20d4e11864e078a549c15f1fba1eaa0f1c00b000217a42e28fe083a738841a6810f00ea03fc02c805500e6014c0e98fa703c63b1c6458e0b191a078407e84ab0962067c0d38013003e39347628ecd033a142428b841f0ab23e3c20d85d70bca09a20f1c34d1f4e03fc2528e091816302425084a3093e) (ReplayFast.packedGroup 6 0x408e26c8558a02704348164fd99c06041c8164ed38b6600923e7c7cf048e3a4412e8ea5206a408a6fdc05900f91f3e6fd8e97020e04347018dab1d563b4c748902b03f6016480990391d5240343e787ef0f1e089c2f88fd8a073174c0248447206f124420c4ed39d5637ec769810d1b56041c70185f701fe31cc63881e51d5210143e588210e8640dc737805700f940de0ff836b0a3a08e478086ec9da704346d5802f00563aa472584910e4d37ee6fd8e911da640d62fb8c7318e2009c0178fcf1d52175c22384290832145428c848f09061562769ceab00b2408c7698ea4a0473aac02c807d0e861d2441087ef0f961e3c3d79023201701640fd85f704520df42d1831f201640ce75490098bae4022818c5150ab13b4e769807ca05701cc1315029835a01f40158e4a9c2b160c2ac4dfb9d5e091c74b81071c0612cc6fd4405805e0fcc0868dab080a101c23284e50e4e392a0f2c5d7088e07926fdc65f1d611c9e02280ff020e385470146cb839e011406741e5813607fc024841908360094247848309b215642c181e51c6e162411686ec80ff3ab4365859d0b321654393902b1d6a40a474880591bf63a9437d8eb30bf201fc2e6874b1d521ef4223881b085214243614dfb80b20d4c6fd50298e4e3aac000874b0f7a1fac814502d848e3a5a814c5fb205140ae39385bd0bee1bd47558eb30b9a0004754874b0f7a1fac2238f8ca00f1b342dd47278b3a16543938eb5200e3a4402c807f0e921fbc3c78229044e0d4c8098ea4a02f1a241db47278b2a3aac2ce87271d22016403f87430e9220843f787cb0f1e08a4113834d2026405c752851d200a39ba393c0010e8620843e581ff0b7a40ac75585f918e631c430a84471d5200bc2e68eb30d0a16ec30c861d205a40bc7d390170dd61464393502f86ca0da41db502d8b7a166c38a86bb0d720f1c270863f08ca100a815c5bd1d5e172475485f920111fce3de881a8e6f20843f985a48d2b00bc2718fed0d2a1cdc3e7501d89fa0cec35e50118bae3aa2365cead20221b2a7f5c5f91f1a111c75483f3005e3faa7c6c429203a3e32808ceab00021d2c3de87eb202217e4814c6130852409e2848528a03b138480e5011a0223ad48138ea504963a440fd80590be601fc80ac7490fde1e3c80a5027a0223ad400087490fde1e3c8008e91203f07ec02c8e098be63822040c6190c79000603f80010101404675585f90ba6401c748805900fe1d0c3a488210fde1f2c3c787af203e3a948069010a03f408c02c81fb0bf2174c1be8229063e168c80590119d5240262238614a00f407c800c247200d3fbe1f9802f080d1c9e1f4872691c319a4758480d9fde18e2365cead1d5e3aac8008e9100b21b2c752807f0e8620844068ed30df21bec75a8eb30d061a5427084e309ce3aa44708e4a9da71d243f7878f0e8620843e59011204e01640fd825d1d2e3b4c75a85f3044e402415d8eb09da717e47695027888e3aa41f9802f080e13948068e4b1d6a0d64812c1a31cdd40561139013a0123ac412e82bb1d2d3b4e8068ed31d5140361f9900ca02301640fd87490fde1e3c11482230be24024758500d805e101c7f684e520163acc19d8e4aa01312cc70182b91bd7097474b46cb80b23aac2fc807f0e861d2441087ef0f9620343c787af0d9637ac1a883531cde3ad428e90109bd707ec114837d0b4217cc75a86f51d660cac34a8e4b09c2138c75488e1888e175c6f546cb8d963aac02c807f0e8620843e587490fde1e3c3d790091cde23841a98eb50a3a405a470c05903f608a4470837d165617cc18f84471d6a402c754500980b201fc3a188210f961d243f78741103e1d843d7874b0f7a1fac1a8837d063e4032365ceab00b201fc3a188210f961d243f7878f0f5e07ec2fc834d0d9608a41be8e6f0b4617cc18f8eb5202640548059008a0470d341a8901720431474737501f84963a92800d0011d5d407627184e71d5237ac725501b83ea2d4a80cc76b0eed405e2fc84290dde111c3428ea9201e3aca6facdf50f9540560cc842883ab07540b946cb869a3aac02b807f0e861d2c3a4874110421ef43f7881f0f961fac3d7876106fa0c7c80690131d6a142c29446c78d96168436350138bf21b74808c6f508523acc2238ea9201f00bc7f6500d80ae3aac1bc8073201a3aa41f9802f080e101480584e109ca11cc75a8e4b1b56142c02281870282073c0b9500d82ea17e42238429132e14240d88527030e07bc02684e1028205ca805c02f080e3fb42708eb30baa1bc2804c4471d51401e1f78e96a00b07ec1a88dfb9bf601fa801c2b9044d400612386751d2d3ffe02681b09ffb10fc75542a18cda3aba14bc2a1052e0eda7fdc54909253fe62da86569fef0a94068846509223aa401784049feb004400c85bf1d5e170c1528ea9092203427f9c5bf0c153fa60158fe89fe30aec1134fef8b6a1ae27f6c3f30b9a3fae27184069fd3067c7254fe78afe07da6f7c4491bdd3f8e26a851e9fc31a142f085ba9fb706ac7254fd989663ac27ebc4e5080d3f5602b8187000a01f270ac1cf1c293f461ac8fb89f9f00b40148daa9f971ff403e8fc58fde1d227e1c60306eb0194214437386e60e8c1ba4fbb807a04747164a9983f22a627dcc1fb1f0d3ea63c58753902e1d4a7d2c1fb1f3b089c7c7cdf900f93e1e2f6805f0451))) (q (q (ReplayFast.packedGroup 6 0x3a940378e6f11c23a441a8806b18e631c422d8f1b095e156427a81b09e3701640fd8eb1096a17c42a3857f0b1608a43c3881f0e820fbc74b90011e3607da800c0ff02663f3c03b4fbd9ace23847488ea51d5a17e403f842b18e631c421485092042160c7de8eb30eba3ad428e85151d5610d475485d703623f66026841b083213ec3b14fbd9d4a23847488ead0bf201fc2158429204214246b3880100b21bd475a8f8d9c121e443de881b0d8d37ae21586148c533ab4314807e8ebb01642f9875c91c33a948008eac90033ab403f8d670c533aac21a86288f63097c74b476388b6156234ac3530b0e38222cfc81f0ea108ae79f8fda831320943d8839680ff3ab403f805300e201bc032806b1d2239bc6b38e0303f6167c34a86f90df63aac75a8eb306b217cc28586830d92206440d88050f7a1e343a387670456061c0c4800501be01e234ac59f00d6380c0328d6700de39bc0388e9100a637ac755810711a600041ac87430e923ad441087ef0f961e3c4018595201a18a66098ea88b3f01c474881fb00d6380c0328d6700de39bc029801100323a941a888d31d2e1d8c2cf85950b4606c434a82230f121e1c410881f10021f2c3a0800100fa03fc0178fcf1fee3aa40e780cd1d5e175c223841905021194314469580de01940388e911ace3a94008805300d6380c4708e6f0ec617cc75a86f503623acc2f88eb10b42165475585f9003a0adc34a86cd0bf2192430785ba8d2b01946b3801118e631c432b85a908be108c25786951d52106420d856b1d891d8e1a881fb200a08a407f81010f0e1e346d5881f100a1d043b1807d000a00bc01581831d52392c0ec85d7088e106424781cf0a0e07da470ce911d4a39bc1a888e10b2a17cc75a8eab18263aa4017807d0e861d2441087ef0f961e3c3d7900a982717e480448e186a207ec2fc82290f0e207c3a0807d005e40ca469c1fb020e0ae40008df9044520560a184e50072057a401c1fb2005141e2bf8592880b1a1437441e58ba6020203fcead00fe359c28381af034a3a947378eab0bf2113c2148509049a097c0468e911d2e408402f81ab1c9607944018f3f0c1e1b0c75a85f111a61b3c75882fb0b76193456541e5849a3a4402f8ea52042160c284844f18e631c4725840510063cfc2ea8eb50b2a168c2f8851503ca3ac475484a91825200e1268e9100be17cc79f44059c963a9475983470809141e03f8d671d5a06bc75285070bf2113c214824d1d2240840d28802900f3ea40744803849a1b0c3f9c08f12fd1d7670486830d921fcc3c846c38dba0dca283c44f011e265a282c5050a7e141a323c1af1acd16762fb8f468b2f38dc701440586562c220f2c03909ca050c20381870f92078640f876080ff3ab403f81e1080a40ac2ce859504963a4402c901500f9078681584050b3a165407f8ea503ca36ac00481012026380c7488fa500fa0adc3a487ef0f1e40b41148e6f069a40840f08fbd01f9079675281e5205617e4202859d0b2a165c748805900fa1d243f7878f1c1208a475a90210dea10a475984470b9a3aa22cbc1e5205617e420285bd0b32165407f875d1cde3e3475a864700fa015470185971006205c40a86c30a122382323c0ff0e961ef44038fd90b2f16542cb81e11c6e12cc15b86471d613e362fc851d11c3184c214475da056015c03e874b0f7a206c3ae8eb506aa1b242858eaa8ebb1d2c3de87eb0bf21bd47558eb30c263e320f2d02b080a07946d58009202601f474887490fde1e3c8168e091cde1d7475a41e583ca40441818e9683cb10140f28e6f0eba3ad4815807d0e921fbc3c78e091d22091c74b810711c2380a3aed02b0bf216742ca851d0852111c75485cd1d661a14377834d06d63a4402c903a83cb1014755902b0b32165402b807d0e861d2c3a488210f7a1fbc3e5875d10361e3c8168e91048e3a5c0f28eb50a160d54364502d8b3a1654393c351045107960838e03205617e420285bd0b3603fc6398c7103fe079475485c90b9a3abc75986850b761c9c72584e50286100c0ae815f08ca070418f80130c5a1aea393c1071c0603fc02281cf0e4e18bc75f4feb809240da7c7c45b096910162028f8f202240b475286fb1d563acc815807d0e861d2c41087bd0f961fac7f5501180b2091c7484e0983f638227f5cfeb1fda4042816cf8f080a183c309860d048e3a440fd805908524084815807d0e861d2c3a488210f7a1fbc3e587eb0f1e08a42f98eb50dea3aac7f58eb2a05740d47e7502186a60d448108eb49f3b1f2c27288210fce14aa7c7c405071e3a5c1f78ea491c312cc47047cf8286061a202cc7318e21f3c02c805700aa00247488e6f1c0636ac0ff809b048e3aac74b84ab096240ac75484050f9620843f38f8f1c9601140a34f8f89ca14aa3e7c7cf1d6a40b47488f9d1f9e40f47378f8f0be607ec1148353034e3a927ced02d1d221f3c75a90351f3a380c0838e971f1e17cc0fd822906a609747524f9da06a1f3c75a902d1d2217cc0fd80ff207e39bc0f08e37056e3e7281fd035207b17cc0fd835920773e3c114502da02636ac81690358bf231cc6388027005e00ac7548e4b0bae111c20c841b091e120c21484f51c2940b67ec90131b5607fc6398c710136091c74b84ab096240ac754807d0e86208475587cb080940ae2eb8049088e106420d848f004a) (ReplayFast.packedGroup 6 0x1f523d2c8250f491ebe40288188f23205c3ec474d90421d32395c81f0e5514ee3f6853a872f1ed41cb47858f6e0e5a399c7b3072d003e399800e8e631cc4007472b8e56003a39ac735001d1d960fe8ed08e4b1c3c708420d8b96083206bc1bb01ad0d9e385836682a306f40a846918e1e1a4213fc20104fd1c8638687208e3f1c3439241d78372075a10ec1fd0439188e38886228e371c2c38d47198e161c6238bc70b0e2d0c76101831c83cf06ec0f345278e161c7a279c58903a50da6301880086570f943c240d38e1a034a15ac0711f4d08e62b88f7c8457122420c422987560e941b7407f886608e2002c005034a01fa003c5ed03f6001c114407f80fe39bc195822b000a016c3dc8e02855f0abc1ce82b486573aac0028fdb18e6001463883690a4e10ac115860700c610a42c1807f08663aa42798eb30f223a942848e6f0f9e0cac3b287ef0f5e0df2279c0430bc237bc20c84f909e61d8a3dcc4b31d6209143328e968f230da4293842b0456181c00280630852160c03f84331d523a9473783551d6a14541228e97000a010c638807f18e619c43328eaf1d6217742548def15461062115c3690455049609280fc833710cc0cd422b800a39bc748805f00fe17b4752852708563aac11587cb0009149e7558e6f000a01fc75287b91d2207ec2f683511f0e1e443de87eb0ffe2a4c3058ea90b7a11246f784e10a4e1f2e284850b1f863ad23dcc7b9048a00123dcc07f0cf63a5a3d6c09701d11e1e01c819a8ee3007c06647678bd6001c7e847618c3218e23a8c5dd1fd51d261f08f708c8f1dc41cb87f10f71165e3de879086d306bc00242a188b6126214bc6190b7508e601c8a931f16066a006ce09000f37c430540059ace01fc7fe80039ace08e47488059001a0a8472590250542392c6b38eab001a08e4748807f0bda3fc474b82971d52000c3058ff30b7a17047578eb306d23f3c03e87490fde1e3c7e88eb50dee191a001c2a11c9601fc6b38eab000608e474885ed052e3aa402681fb0a121fe43fb87fd1042207c3f787cb0ec21e1c3a4822700fa000415b8007000a3f3c07f859703090a866b38eab000614241504365825203f211cc3650019066e1f985c31fad03ae017807c801b000c2848ff11d2e359c03f80eb00a6016402b80551d2239bc70181ff0c0e147416b8eb504720d340cd800d0f7a1d2c00080ff001238dc6d540eb8ea2067c03f860901d601c413440eb800601fc7558ea51ace39bc0758eb50ece180c7f88e970f5a1fa42f485ed1d623a4416c82390dce3fd23f4c07f052e404c75447ad9d56000c28487fb100a1fa4294476780fe18240ff82688ea33aac6b380030a12392c150d0010e961ef43f585288007000c0d382a086d301fc1528491202218f2150ce6f00060da47488d6700ae0a8481446c59ef20fc2150c07f0bda1d2c3a487bd0fde1ffc3c7860b1fa2170475a82a11d650da600183659fe2090c74b42a180fe0a8474887490fde1e3c7dc834d0c063d1a150c60506c23d1a14bc02f1f962a4a001c00300fe182413440039ace000c02a8e0309660a82001c0031ace3ef403f82971d6a17ac001806f0c0e3fc474b874b0f7a1ffc40d860b0b320a840ff82d904720d3436242a1a01a01fa0a7cb270ab2053c26f429780fe1824001806f0c0e10a422b81ff1ace3fc474b836b20060b5c7588e030bd2015480a8fbc80073aac6b38ea500fe182473780eb1d6a000c13440eb8a161d9a001c07f0c1201c4303842908ae07fc6b38e6f00ae3fc474b8c7318e20a8403e80011f9e03fc00190130bd23ac416c8e1f06d20d9414b830c80071fec40287ad0fee207c3a88d671d563a94150800101fe39bc02b807d1f9e000c01390011c9601fc30480710c0e10a422b81ff1fe23a5c6398c71039e40ac80e90312042387c15b82d7060a380c06680eb013e07647f384b4a06313f4383502b80e207fc16c84af0952387c7629020a03b073c3f487ad20564074810502b80e207fc70f86ed05ae0c142c480cd013e12d2810c34d06d20d941be8297063e033400f8172a03b138429550158e961ef43ff901285431d2c3de87ff00fe182403886070852115c0ff8ff11d2e404c2f48eb105b2387c150901d0e0e405280ec07f0dc219246fe866d0bba3aba80acff90dd13b1627d8ec4854301fc1508fe0a02701fc3058ff30b823abc7598fe120231864806c6611d611d9e1aa8767001b17ac006500b83f60b14113440787e6101a804c1fb04511c9e0fd85ed0e4d3fd632b82a18c320a822cbcff503b2037c2cb500385b20daa7fbc10100f50dae03681ff06d6387a7fac0ff1fe23a5c6b3807f00323fd47fb82a09fab000c03d400d8ffe206c00647678f7a1d2c3b38fd4a00300ac03e4ff18cf601fa7f4c0f500493ef67f4807c9e7f158c2c94e4d83f63fc23fac5ed1005191e34285e1203918a6726874a83a719540e9407f80fe0e3c03f86290c8d146628c90308b4b1e442d287bd0fe93c6e3c3881f1d5b1d0403b48e189621562400c06f0a3a10a23d8c10700ed01fe7528ead00fe0fbc3d8475d80be3cfa27ac56b0a0501fe4708e911d4a01fc2158ead1ace01647de801100de39bc1a884f51d6a17cc755850b086a1d7479f8ea91d66392c2eb84fd083513d67de80111d5a359c03f88011d5610d475485d70856106c20c856b0dea)) (q (ReplayFast.packedGroup 6 0x3f24107831f04863c7427c8f53153239a415a8071095e3fc432b8ff787ca1c7a7f8c5a90b6a12c425484af094618240188d391a6a3d347f8881708ae0134762841d0d7e15c42ac8ff58296137a7f8c7471f8e409a7f5c02900aa3fda004c00900013f9e027841a9fbf11946f24fcf888a3d427cec7fd1f8a0002258c4b11f3a3d3a7e5c5d102bd3ea62eb84511ea3012411548e18bae3dc2255c4ab11c139362f88e4c8ff717c43e344f986523f9a258c4b11e1e19a47a844b19ea200c46ce8fcb0962378c1238edf0be213e47d48e47012e04043fd4fa9806236742528fa91e8913e67a882471dbe00c46ce84b11bc63f2c27c8f450a363f3a7ecc4651f0f17446f2451b8be200a40808f8689f33d441238edf0be2097478e82531d7600c46ce84b11bc600a47e58d391a6a043c7ef8f8b00f6401472387431d1a01ac3f18fc905c23f6c28d851709563ccc2ac85d71fb239a4193820f0b9e3d4c27c818b0ae204a44cc4fe78b9e083a7efc42b006236742588de300523f2c087807b0e861f8c7ed84471e653f6e2e8881c9faf05c41a2481190220df27e5c0311b3a01641238ede89633d441238edf0be200c46ce805904a63aec7e584b1044e0b147e7c4a51c8d12c60188d9d005a1e3c7e2807d08563d3421a8f33009212c27e5cf450cce3d427d9c0311b3a3ea621d8f4c9f1717c402c81091f0f0b1403d8df9044d3df679980311b3a10d47a64f71888e1062019c033050a30126f3c039064e083a3f9c05f06a240223d4c53d0a3d1d7e0c781508e9f135470a4031811e00c239ac03b0ba2057c19387d10e72083a0afc4e5080d00c60d28f8b1e1e3a340af8e4700b601940188f4f089e09341708edf0a12098415c8f1d06a2088c3c6834b0f9e3eca018cf8b1e1e00c42f48f5109461d3a018c15f1f163c3c3af87351dbe00c4226874e8e6b14240328f8b1e1e1ea440b87348ebf3a343af8edf035639a43ae8f708f5310ac7be475f812600c603280311bc63d343f68249047e160c78e8ebb0a3e13543f9823f1d76171401e8a930c163ccc21c841709123d12258c5d70455057e7a680311bc63dc4746815f1f163c3c25887ab0f523f247b28de70ebe3d3c1268edf00be088c15d8f868ebf1d7c75d4de780c23e2c787834d06a23b7c1268f6b0e6a3d3a258cebb09620d346f383511e9e093476f4de786f201847c58f0f0c1209947b587348fe71fe47e4875f95323eca258c37d064e3eca0afc09b00c234e469a8255047e096478e8edf1e9e017c2f687271eca1fdc5498f330bca3f942248def095612c47e6856b204500c67468f4d0062391c0498fcb02be095411f82591e3a3b7c1b98f4f0fe610e47d4415f9f9602947c58f0f1d760abc0198285129e379c7998f71008606ac1bc8ebb1cd2050c193894d04120d1c3c085e10ebe106c270815e9f973e2c78781111f51379e2168fa88e9f19f47a247358cca3d42018cfb3035e00c2398c74f0e6100c60188e8d02863e2c7878103012e016c78e8de71d763c74746823f04b23b7c1b98f4f06a217b439a4de78062029410281f9050a0c9c15788311bce08227c5cf8b048a3b7a7bec4491ef93e962f68fc90ff2182a7c5cfa5035639a412f825b04a23d3c78e8ebb0bda2a647ef8f8a9f7b083c75d4fa59f7a3d147d28e4700ba06ac734825f1e9e17b412d82511e3a3aec54c877d1eca089c16284a31ea11fbe01c83f302861fbc40a4fbd9e9a10e412f8f4e9f6706ac7344fa584be3e947a74fa9894a3d127d2cfa51f4f19e47a24fa5894e3e763308f509f17094475d85c50c153e1e2598f509efb3ccc7a68e4700ba17b40d78f1d1cda01fc1a88e6903423a327b8c1af1e39127602c9000892f125c2a0849c9d5f00e47574f6b85c618047d841838286060a759c69d0b75187630e8eb29ed31e5c3c24f5d86361c927aac27b0b753d1e2a3854f09693b4627e841c9d7316bc31c4eb58b16079a759c09d04fd3ac62f68e029d5f13942014eab8aca164a754c45b09253a9e2b387169d4b19e40024e9780be1c9a748cf9d0f0d1d9e2e187669ce3158c2804e6f82f20a6a736c5c3000d392e2e0860a900b00d440245cd8b9a101a405c80b0cf23a6a71bce990a163a8a70fc0431c23175c20c4e0385721fc2403c8070445027e25a845b013e033a202c5f70dea10126f8c1ff004936ae2ca8de49acf116c24a47f386a21fca639c5dd054131c627e8f689077019417048258b1a079a411c5810b25208673683591d4d207e1a883531ce11cd60fd883b20121cd43c7481d88d637923fac05d0fe920662f68226902f17fc214480b8cfa19ac75c480588d6300a400c7070d0a1c123ffc5dd08311fee16287f181d23ea411347ef8ebe003a3f6c60708511fa6070829a8fb301647d247d7878a3d72006c5ed00191a5602c86948fab07fc7d947d38e223d523e5c0550fe91f1e02c88028f7b017c816414d83f205320c9c70b032507260da81c883b706dc0ed41df836e077a105c1f9041508260fc8208841f07e410741cb836a072a0e6c1b5039907160da81c4838f06d40e3440187e61002201c3f3080510261f984088f730dec7b541dd836e0772111c1fb0445089e0fd8226844b07ec112478788661e1a3b9c7c70ee51d2e3de874a8e6b1fbc39a47b790161f5a3adc80b0eb51ed640e87d28e67208c39947b39046) (ReplayFast.packedGroup 6 0x13ca78ec22d06e52cae3738f1c96132c241bd8b2a9e9f40bc1344f4d8b023d161f48fb69e6713740a84f3186d21fb41b74f1d83320dc2787c4611fa516c62d88ff89dbf1a2c26f4ebb8dae1c7a17ac27105ea0a4a746c3d11f3d39a6355871a8103176c0404e4788c203b47e94deb8c32176c31c4de38ace0f3c2c083e51f3e1c7c7db862d0fe934de05f8d369b3b09cc18380f10caa0fa41754d3984220d0269bc0b9004934ce35488d298e3177420d48d3879e20ee2b3871a8fff1e9c3bc47f58bfa0d7a3eec4d902a11dce3b987dc8fd305a41a247bd84220d0a3ddc4d509fd1ec61d282ac8f0b14d423c477f88ea1edc3b7474d855609dc31c47278a0613fc2e6c04d0ffd166e11682e48a771d6c3bd40338ba200ca291c44f107513ee2ea85d71e6112c602a87b0895f379c3bf8000891f00ec27c8f9b1fd9051e1c7861480cf019c0a34483806604346fb446d8b2a089a018c4b1096600c2233cffd076d0e5e0348f6a8587171401687430e823f247b2814d041e20641e0827105850d3e016810d1bee4032004c00900f90b0e2f680591032402418883db059a1e7c3c242218b021c7a0cdc02b200237d40cd40b589d21732018c0b5035a00c2074c5ed152500c678e822100623674723805501d23ccc01782c300f61d047b287431f921f8c7f88edf069e3a341a887270f7a088c4698f4f1bca0adc7879027026604f46f1846b1e890d3e0cf80b48587391c0188d9d021240a2110c0e91ef9070e04b822301ca05dc14d40e981d23d320c1c5c5005a17b402a87430e823f247b2814d041e1f2c40c900906220f0415f82c303121e4c14940e981d2378c72380311b3a060c7a78fa91e8a04247d982208307060c0748de3016a3fc476f80311b3a391c21f81c3044203fc08381091e1e3d140e7848900260a0414e8ebb005a3e940a64221830640420e1c0e91bc602d40268e47006236742de85c50b823aec7a9833f043a0a7478781070001060e7f88edf0062367472380550e823d941108f4f0bda1f2c0c190091e1e40940e18f1c844303a46f180b5009a12c469c8d350bae111c7b8841b090612bc76241839f8a1ff47f88edf006236742f6843f0c1503a605a804d1fe23b7c72380311b3a03a47a785ed030631c47a985c11e9a10fc7f586290c15060e7f88edf006236740748f4f0bda391c2158feb0e823d9402a90090386060c78e41c39fe23b7c05a8351033e3a320c1cff11dbe00c46ce8e4701d23d3c2f68feb0e823d943e38f0f1f8a1ff4812860a81d3175c05a804d1ee2116c05a85d7009a111c20d84fb1ee212c405280e78946126205acff11dbe00c46ce8e4700aa12c469c8d351cd200ac3fa8f1d016a03fc03b87430e821d1c0c187e30b3e0b4474680e70b2a17b47a7806f1e9a051479985d7088e205c25184af0952145c2ac81c31bc604fc04b80e90442094c1be83271d75070e024848f08310516015843502bd039e7f88edf00623674734802b1c8e015405a80ff00ee1d047b288031e1e070c7348ff11dbe07ec0188d9d0056391c3fa8f1d016a015407f80770e823d9480488031e1e119c7a782531d761d0c7e48327041e166c10483bd044e0afc69b834f1a660b0c3c287970526025c3958145072e1cec3a38fc70b3e060c7a6843b0a52144c2bd80e688cf391c7348ff11dbe00c46ce80b500aa00ac07f80770e823d944018f0f027a3e9a0e1c13d1e89060e3a081e11eca1d0c0fd87f306a2050c2d182230fd2060a05ace69006236743fa8f1d1fe23b7c0158e4700aa37ac2ca859b1f7a3d1408480770e861d047e48f651006089c8048f0f056e0afc161834f061a0a0405a82091d7502d60188d9d1cd200ac7f88edf1c8e015408480770e8e3f1c3a0859f0e861d340fd8d331a6e0a0414e8de3012e02dc05a829b08ca11ac233846d038605140ab8f330f763f3429d842b01ce15ec2918f4c84130c9c1044deb9bd640a67a28fbd894612c26f5c0311b3a39a40158ff11dbe1fd478e8e4700aa042403b87411eca1d0c3f18deb1e9e3ef478782b904463d3421d815f1e66111c131837b1ede08444b74fbd8fea3c747f88edf00623674734802b1c8e015408480770e823d943a18fc91bd63d3c81382b70446094c1bd8fbca04f0c341298281180a3aea6f5c0311b3a39a40158ff11dbe391c02a810900ee3f143fe85ed087a182a3face691bd63d3c7d380311b3a39a40158deb1e9e1fd47878ff11dbe3d3421f849d0e863f2472380550e823d9440c82b7027a0c341278281029a3aea812c5c5049e3aea7f3c5e51fcd1fd67f88edf006236740158e4700aa041c78d87f4a0473f1403b4deb806236740158e4700aa37ac03b810704ba3c3a6f5cff11dbe00c46ce82571d7612c42fa802b1c8e01543a187410fc63d9412e8f0f020e200c80a85951ea6175437d8f4d1bd600c46ce802b02be304c79950158b9e0cbc03b877f041d3fc680a8f4f1fe23c3c12583ef1e391a26344831ca0431d1c168837ca03b162438f50159fe240520eac04503a9405633d8f0ea027012420b5011806200046ce500d8b8a00ca801c5e5009e10727fec62104fd3fc67f882471e9d3fc62588e47006236747f88ffd0062367402a823b1d7600b403e4ff19fe208ec75d4ff1896200c46ce8ff11ffb10f42518f449fe312c416c80311b3a18042e2802d0e86)))) (q (q (q (ReplayFast.packedGroup 6 0xd8421587ec86c3282c5468aa08353331c0d48bb1087e00243148aa08493282c01382490c0a2ec421f86eb19560d840d38c48a05310ac2198439195632bc811c5dd09353996732843f08662ec4769c043195539962f68a0b17ca182c546c0270ff21ff43f18fc5151a00245d846eb847a002463387430fc63f247f68407041e330c270831f0bb61bdc378436180ae10fc5058027002e15341d3804f009a319c61490010e863f147e487fd041e0cbc6618aa1198e1bdc34283611fc21bac553c6191f6d2a862f5860a951b010c01f8cab0f0e30a2505c5c30b8a32ac0278c6693d7013c0268c67153230a23ecc1bd037e399224dc4870831049e0de81bf024e00940fe839f07620aac2db81ff024e126c07385d30fb218f42259031186d1f660ff8c8103fa319c1cf83b1055616dc2e981bd03720e9c2a283ad0c76185438d86fb0dea1aa43558ca506de331c0b9835318520c9c45f45b58d521c6a24dc1bd037e3b4a093c49b1956009c07385d307620e7c65981270c3216d45d88041007e0aac6338c290c7a1744272846508121f4439c82611bce32922dac12701ce174c30c849b094601cc6598cab17ca32bc61b87d90c7a084c02841279966126c655802717ca049c5d884350b6a32bc23587d918522a9c75747d9886a009c0258c67154e3f6a2dac49b195632cc0938bb1086a009c07385d317ca0ec41cf81b90a9a0e9c3ec804b0556319c2e880090e861f8c7e4900f1bca101c602820f1986119405984e1063e18f42da86bd1f6e184c50a47d9893632ac6598127176210d465f802717ca30a402880090e861f8c0a28595048232043ec82c5094a3032093ccb3093632ac5f283b1073e15142a98041007e0aac614850109ca282c1268cbf076206e41d38c8105ce049c60682c5151a27ac04580ad12c9282e24d8cab007e01045f28caf186e11ac6338c2907620e7c1d383ad037e06ec045824d04c20b9c652834101fa0c9c606810512e1126e0738be507620e7c02782ab088e17e40218bb1009a15142a9849b090e3b540c5863f0b931aa4281449b996632bc087843b00021d143c88caf037215342a28593141e2a8405984c081cf039c5058cbb17ca126c65580431762013c63380271966172421d8caf094a303402a8101204517260218bb1009e319c01390330419126e5058be51976039c01385c909360a2c633804100962ec46148cb3086a0514553c7d10e96002224dc5450aae0fe424d8a0b17ca32ec23980e7073e0ec41589029009630a41fc85450aa62a9c65950298a8a155c1fc849b14162f9465d847301ce009c1cf83b1056240a45d88c6708e6172410687831f2a379481fc435196540a6633803f185240a419381af194940a61cf83ad207d40362528c1a941719d40738a0b011a2f22505c675073e0ec415880e7201a33bc5fd8027205231ec0258a0b1a3e411425986651a55411633a839f07620ac4073900d19de009c5fd902918f6012c5058d1f086e30fc60d805503363452505ccef14162a7e21a8d149417411c3a187e3187e33bc0dc85450aa634542808eaf09ca11ac683844b153e02cc505502980661e0c7e28009096210c4822500d97f6009c0278043009a40a463d8bc9187e4034823d0471a29412602b8076a08f0024258843b208b306c821c4a51a0d40365fd87430e823f247b28c05201a08242ca8d1f19b2092c64b80591006393460d84b31a5541062158000a07f2a540d78340816f025c08180b6954f14042728aa6a04708348118782a07711cc21b8de4a0671e0c7e28008a05b37946facdf500f537c62528d0a825704ac07e4127837e06ec093489f887e339a073d03701ce0e7c1d882b1037a0e9c0df903b205a227c6f882e6913f40a40de81bf205640cc44f8d2b057637c464b489fa056227c0de81bf08de11cc820903f1a160aec6f88c8aa08306f40df8df1207940fe0de81bf037603f426580250b5a106432f8cf2a0672fec32f8bfea05340fc8148bfaa05b40ec073839f07620ac42ab81bd074e15140df8499004a07fc173902d207a40ac81f903317f540fe142828918f540f681e82bd0572326a81ec5570a9a15142a98c0905760b52816c1bf037640b281dc0e7073e0ec41588557037a0e9c2a281bf037632ec5f28cbf18ce40ec1458499004a07fc1738c8120560b14606902d898e03f2073c39f07620ac42ab81bd0a8a06fc8168cbb17ca40dc81d849b004a07fc2d680e6a077319c14581bd037e227c2378473195e32ac01281ff0b5a1064229845104cd40de0de81bf206b07f4012503397be2f645ee82b9050e40aa816c675205940be6fc807a913f06f40df889f004940b681681bd037e00940fe85ad205e33bc073c5570a8a40c40738418a06311242238266a05f0e7c1d882b103fa31ec5fd82850aae15141fc849b113e11ac2518d06824f049c07e502d837a06fc6f8502b837a06fc44d8024a0530a1c5ee41938ada0f2c0c950278166072a812c22d070609aa3e1c5dd0bb613fa3d3c7a70f854046388861f8c3e15627fec20103fe0b927fcc33f1ef9152635286b50b750a562a785490a3d0a4614a839105213fc61e280ad03953ef62b786a91f670f4438d4e8d8aea3a327d3c169068d3e961de82f49efb178c10e4233870608cc13142ed8daa161438f42e985da0e941744f6b8b06063c28f4f538daa) (ReplayFast.packedGroup 6 0x2a267ab89369297252c5448101020a2ef2544cb9f02122fc24a5cba117b2043c60a4807837206ec0fb458788e62a2a241c0b7090601ac5d04483976202dc0388bad05720e9c06c83b105ca2e7c093839f09060ac45e48289129604fc32f84a31799120e05b84230b0e120c2e985f9176202dc0388bad057201bc5d383a701b20ec41728b9f012e049c029839f0c2a201c5da82570df20e141558bd506b22a22403c2b9174e0d4440345878906174c5d880b700e22eb415c806f174e2e7c029801105020a145d58257043a2ed418f83510b0e088a241c0b7176201c45d68b9f012e049c0298eb11789049e093813b0906040c0838b9e890702dc241806b17b12a3601581ad17b5120e09d8127021a2e8403580b68277019405b4127816e2f940358c0d020201945d840b7890602dc09381b9037604ec4c7c4c503ed120e05b808d037a06fc24185ad0049120e0de81bf0906009224dc05d1c05120e07383b1073e07f42db848288a7177402184530935049e05b812703fe06f40df808d0049253e0cc86dd06e120ce60b82b919251cc663282b9180d103e0de81bf00860092095c98f125e02cc4a74127825602dc0de81bf024e07f40208024824f103c6458bf1016e049c1d8839f074e0aac002828502460b9460a82b9011640aa207cbf1024e18a460a8103081d18a61d883a7037e06ec07e84b305cd120e155863c881f322c5f880b7024e0ec40de839f074e06fc1728c15057220cc012804105560014142894a852f0e241314157873e151430a8fc104c504ae33f8126816f04ac14b8127081e340c05b866b1a4502de093812b052e103c5e28d0317ee06fc0de848303fe009401380b719d600cc63b823d07de3352019c431006502de0738619052e103c5fb81bf037a120c0ff80250c0e04ac09383b1073e15142ee8fe51bfa0aac63b81f9050a02dc320835f0a9a15141d685530d221a742c98ab8816f013461d8bc50c522fdc01381b908ca104c259813f182e254c494883100aa025c05b81570e61103e0df81bd090607fc012812b01ce0ec41cf83ad0aa6174c54686191bfa0904155863d0c7630dc2078c130fda1b3c69dc69d0d212f7e5ef8ce7086233fa5efc4350876338a546c127025619fc3348d0a8b9f164c0fb44838256049c2418bbd151a120c5cf812702562ef40888ed50b9e3dbc61b4a8d8cd62f32241c127025618a476a80e70ba6155c1d881bd073e15140df848317be016469d8ed3092a0cfc03d87411eca39345468bfe9da734ec2418bdf00b2049c0958629037a06fc7f28f6f1da62ffc03d8df91c9934ee2418bdf02562fc40938629037a06fc2188bed1fca3dbc7698eaf17fd120e09584831a76322c21d8c8e9a77049c095862909063b5469d8f6f1e36342c21d8d189edf0e7c1d881bf037a3f94155812b024e0e9c259813f05ca172278dc029024e04ac3148eae9a7700a4093812b0c52155c2a284950b9e34ec7578c8b0862321a757c0591e36393269dcd0b086233ca2e7c0e70ba60ec40de839f037e2a32241c127025618a476a80e70ba6155c1d881bd073e15140df8483092a173c546c6190c7a2a341554c458d3a1c6a2e7c029037a06fc62281fd004a012c2e7805900f61d0c3a087e31eca39346858cf3188211ac7578d18988b00a46228c8b190e3194019c0331f363f6a622c02900b201ec3a187411f923d947268c7d006633ca241c127025618a476a85f901ce0ec40de839f0a9a0e9c0df8fe5088e0aac7b7848300b2015c6328c45050a0da43948aa48907174c24185cf991619ac64d4483805201ec3a08f65037e06f47f28e4d18fa120c2e782631a761bec30a4f6f888e12cc09f8f6e9dab04ac14b8127037a06fc5fb8bc51a06324c76a8ceb1fca099a76ac66b1a460164086802908d610c403d87430e821f8c7b28de50b2a39963e38e649a7b129460b4a0b84da0e0c15a412b852e04ac09384a30cd2348a095c3b1073e282c095433f805200bc5f6412b824e40a409584a5067d04ae25183b1074e04ac25282ea825704ac09385cd898e172617c82ff129504ae073839f0a8a18fc38d844b01ce06fc0de85d30c7a16dc01280270b5e172425183b1074e0eb430a86f50df604ac1208051094a0bac7d8819f06e104ae07385c92052128c09383b1074e06fc0dd82e702560cfc3348d3d1936307c2f980550f8e17343c780971f8a2fcc5f6843500f5173602a8e028b93174c2a28553090e11442e684150c7a18fc2d785c91da940a62518bcd0cd2049a7fcc66917993f0637d871a9da700b40148bdc9ccb12cc60b4cc780963fe2546c1fd1f81282e15581fd037a06fc7e049eb8cca2f3244fc437113d1bae3a180768c53044c0868bf0867f041c0868bd8801300a400442978cf6049a124c33f02e506a630c8dfc824f039c5f28127196e32cc0d48ca504922ec4014843f00121d0c7e287e31f921ff43148cab0b863fb40748a931542330c64085e70bd2331c2ed868503fe0a5c65f4629837a06fc7f289eb18ce00942e281ff0c1617b46404249824e06a4124836183fa07fc1324249824e32dc65981a9194a039c1248361037a06fc01243618086010401f8cab18ce1cd4614424988663b4c81441a9824e06a40de81bf004a07f40ff81af04cd06a66598127196e2f94073854d0aa6009c5058e651902092466381a90a3e)) (q (ReplayFast.packedGroup 6 0x2141218bc9005a00a463d8bfb0bca08aa042c34f19de01840198d07010a03fc0738bfb02021712042c061010e00cc683834f19de02140738bfb012e13ec64b806100a62f2409b87410306039209bc06100a601da042c4fb192e0d3c677806100a600440198d07010a2f2409b8bfb012e04f465d88e7857220760728eac826f3ea411581370bca099a402c4a305dd060e16281828fe301ac60d473980523fac04b840f81ca1d021a7c06100e2103c65d8c9704862f24017834f00c2014c0198d0707620e9c035806f18360b9462e82b9020e01ec4b08741026a039404b8bfa881f018420785c580ca2f22207c40f192e13ee0388060881f018427d840f0b4701bc62e44fb869e34541fc839f0a8a154c0d68f9f187e14042728b4e881f0d3c1b2806100a633641a88e6d04a6347a1b2c34f00c231ec2e8802f00a600440de81b91a2a01f43a187e31f92101c0af820f09c230fc18f8172869f090c54f8bc885870ae41a884b11bf2088a121c06500c106ce0199042825f2534059897080c3018468f80331a0e128c3308d2a82433d9c602410580763e1c3e887391809039e02484891c25022e1d8839f037206fc0678013008e0ab2030c0331a0e04140198d0701163ea4677802f01ce32ec0908c3f00c231ec2e8812f192e092c66c8de70f063f14258900c825f022c0738121187e018463d8cbb0066341c02c812f0f923d947268183894634aa097c0331a0e3ea467785d1058504960fe80470049048607380331a0e0ec40de839f037e01140909035055904860dc81bf019a131c06a40e78066341c7d48cef005e06e40dd813704a6097463d8cd90ba2039c3c18f95058630fc022898f1c25039e2e881b9037e30146f38281187e0114066408b8066341c5fd80e7094a128c60d8d2b012e022c5e4810100aa091c3f88c96820b2f24045c3b1073e06e40df825904be02dc1568131007a0332019c12500662fec04584b707620e7c09082ad025a0412090c121024a097c68f84391a2904860df81bd00662fec0978049024a019401284490242306c04584b707620e7c0dd8887025a04147b982ad01be0c14457412580662fec09780490242306c0458c7b173a06cc5e4802d0212015416e8c9704863364092807b0e861d040c18fc91eca347c27c8e09182634bc37a8d3484872f2466a812f00662fec02482dd192e2f24121812118360154084808b18f600b45ce81b300f6060c12e8d1e85bb06f40df81ff00e20092121c67f197504be0458c7b19de174401d84b70a8a155c2498121183600cc5fd81b9037e090c07f812f179210c402a807b02561d0c14087e301aa011461f82c3828a3452097c3b1073e06e40df803d025e0ab406a4243896e15142ab849319de048460d808b18f600cc5fd81051c260a0401e8bc9021210c402a812b8ba200ec6fb8c04824300cc5fd84b7025632ec0908105037e06ec035830501f904ae045803317f612dc1d8839f05e20ab408f81058aae06e42a281bf002603340248492811700cc5fd81bd037e07f4023802500a6022c0828c9700662fec02384b70aae06e42a281bf00ca01ac0378bc918363174084812b19de124c01780d5053a32ec15c867d00f6347c3a08f6504460d4412b8cd8825701bc03580651792014c60d810918ba022c0828c970256347c2f6900519b2093c33e8cba8257317460d8c9707620e9c1d6844704a6095c65d82e519b20db415c83511595022e092806501150416038808b80662fec030c047206d00ce052808b183600cc0958061192e01a411d80e680c300cc0458c1b014a018468f806b04a6039a030c0611792043c014805900f61d0c3f180330116306c0de81bf100a33bc0358fe4806701845e48029021e022c5ce81b318f600cc68f843d020a325c02c866300f60d3c16141058116306c05281bf037601a407382d706c900ce63d803319de04ac1d880a5073e0acc082412b80c2049666a8bc8820b01845e485d7021e022c60d84b70aae151405284990372111c20c812b002204a4073403380c22f24014810f086200cc7ed8cbb0fa2091c3a58c9700b201ea030c08b18360294030812501ce0b7469586630b45022e1218bc9096e155c2a280a509320ec40de839f037e0194073840f19de11ac08284fb0116009402082b2820b090c5e4844f186d022e25b85570a8a029424c82431792103c677846b00ca039c08281bd037206fc27d80250116168e12f8d1e811710bc045812a89f7239c12f842f1a3d103e0328043081e11242d684188487029427d824300e202da121c24319b213ec01481bd0372335411d82471fd631ec68f87430b8a1f8c7e4820f1fb613e454c831f19de34bc61f804d09fa05ca121c24309f733547f58df9012e041402a8c97103a31740fd80291fd61d0c3a087e31f92039415c8cbb1bfa40247dc85a31a3e0a6c0a1825d187e336427d825318f513ee25b85570a8a029424c8fdb09f233bc27d804d1ee137f61a88cd904ba30de33c8d1e903b325c014805519aa3fac3a187410fc620747b29009069a30da40ec5950bda17cc68f8d3506d2111c40e8cee99ab10ec68a4c3780aa06f40dd806f033a14740188e09034e33623f8c2c50be21fc203cc42b00f103960fd859f1eca089c11180e50b4605dc3954125837e06ec030812501cd2f666578d0b1c9a322a545c7970f89) (ReplayFast.packedGroup 6 0x2f7c02c8033186231b4671811320023abc80a874119e633dc7b286190b761a1467d85f30f8e12cc60840b5800617e400880330ba60ec42a683a70aa6057c05a844b067a3efc30a82b50dba066428f40b582be02d40018011016e011c02280490456044c12583648457000c00880b7008e02d40af8049004e08ac12584af00021d0c3f183ef19963f2c63544af99ce31d466885d1095d101e2e88de6845702d400880b7008e011461180491862174401380030066155c0dc854d00021d0c3f18fc91f0e3014232828103ca08ac009436599c630d40028ccf0e6a33fa0afc0b50006004405b8047008a012401380730066321c6128c650ba2066c645811300021d0c3f1815f191d08ae08f84b4833717e400880b7008e174c2258615071e098a05ac0b5086a323c001801108560b842fc80b7009200cc2e983b1074e0eb45ef8fbf0c2a0ad4125894e816b004405b8049190e004405b8047009231b40228c310006009c1d883a717be092c2528fbf1996304415a832709620d348104003806608ac001842b0ea2227c001822b006610ac3a880b519d5049609a8084816b10d4688400380061e0c6498059045632dc05a8ceb005e00cc0dc81bf024a0044035819b06ca305c03d8c770e861d0415387e31eca035440184651b550496001822b037a06fc203812518ed101e11587830006324c65b8059016a33ac01785c500f61d0c3f185d106ca01142038c3a8f07000c1158cb7016a33ac16e8045008e30ec63b85d10b8a000468887430fc605122e2c113020e34f4681440782be34421b2c0b519d617440178033037206fc0cd807b02561d0c14087e31fbe03520cdc0ff0226021468140b5806606e40df8049092203547098281054e31dc05a82dd192502d601680ff00b201ec3a187411f923d946028e4d0b2a39946914003845601cc01981b9037e171405a8027005e00b401582dd0fa220cc06a8365054e000a05ac5c5045602d40cd87cb05ba01242518ce2833708ac05a819b05ba0124655866519e5066e11585c5016a00cc0cd83651a161994657419b9956321c3c1805919563044083819b00f50d962ee8fce833732ac81e8364816b17141158033037206fc05a819b0022014c03584070916128c04280d501fe0a04153807b0256319c3988364880f32bc2038c8a833702d42e2819b0f97128c6458059129a128c2598407982a041c81787ca833702d42e2822b080e320465780590ff601140cd8c288ff700cc24581bd037206fc042802501aa03fc0fe82810256319a203c783207a101c02a8365020e01ea1b2c7411eca20641b2478381b2101e3328782816b171411582dd008e02d420387fb00e60ec41d38caf094a239a3fdc407020e2072203c4b3094632bc0a6c107182902d611582dd008a171405a8c29186a19942518c40816b0b7411580470b8a00cc00087430fc63f2420380b50ff6186425180051a1e05342ed82810c7925362518cae8ff70b74023807307620e9c3fd88e785d6282a40ec7fb0f06199460647fb81b21e0c3328fac8f07155c2a685450aa637c416a45c58cfa08ac2e28049008a32ac6148783181a01540cdc19b19651e0e2598663197d1716473822b006606f40df82dd0f06119424887fb129a263c03d87430e821f8c7b2881d180631b464381fd0f96009403585c4931f06f40df805300b200940fe8c64929b0b74039820504cd1fee01981b9037e03fc08980cd0ff63e6c40e478385ba239c11581b9037e0354709828101fe25340a687831f8a01ec02c8055023e30224a6c033037e06e406a82a70cfa319a473c22b006619f439c483398da30c42ef82a7043a0cdc135440788ca101c3e8481d88ca122c2488caf180632aa3fdc03305020a9c0a68c668e7306e40df87388fe30a0406a47d18916124467145c5837206fc60885c5180d1ce6013802f005a32ac63385c58922168e15380d489f70d7c207c54d074e1c7a203c5c31bc908ae05b807300e208ac133434f888a408a121c5f11c9a089c1628c0c845702dc035807100de014c0938073006609ac11584a30366090c65f8cab1902303465b8be5086e146a121c34f0486307c3328c168487090c3a08f6506ca1f2c3fd8d2286cb324c3328c9a836711140d9434f806610ac0d9833f069e0d9421b8c87189e1f2c3c78fc520910d961a7833f17ee3164649883306c90d3e60b8437182108ae03980b700e209ac035806f00a6049c115834f080e305c21e8c14880f101c21e8c5317e2322c014809711cd101e5fb8c59192620cc0148365812e20721a7c06b00de01c4029834f17ee316460b8c9310661ce21a7c05300e201bc035867d049330546298bf11916090c01480970572103a121c07b1fd62a32115ccb70cf232ba0d9c4871f9904de3308bc481cf04b404180b6810b122c70940618ba618f2025c1bd037e16dc012403380c200cc683804b089a2f22025c08519de0d940428cef00c210ac0198d0701ce01040258bc9187e112c68a8d1f0f0e04dc0c1c7d10e96000209bc0e700822f240238bfb020206cc60d40e780c200cc68380e70896347a073c06101ce024c5e440e7810a33bc2e181fd00c210ac0de81b9037e00bc0128d1500a6066c61f807d0e861f8c203900f09c2092469740e5826a039a042c0331a0e1114030c0610fe201842d1834f19de018400880331a0e))) (q (q (ReplayFast.packedGroup 6 0x2032019c061179a00cc09b4061894600cc0308bc4810b0d4400340618cf22ef2019c003048e0ec41d38061094a20140018061089609745da8bad094a2e8402e84a3179a17c416282270f1a1ebc019806f06d20cf45ea850906a61b1a019cbad00c212945d0803309462f34162805d0be2089c3c48fc90006112c12e8bb50bf2094c5d585d30c2a06e42a683a7075a154c5d3836d06a2279c09e895f010a0044013833d09f22f4437a851e810b00cc228808517722e7c056805280c301842598bcd0cce2ef2030cbad17420174019854d0aae12d430c80c9056e195400182531756039c12e8bb5178201841118e0906a22f541b48ba680c32e845de80330f121e2c3a98061177240e44a587ad173d0186216806081cf00cc21584470846107c5dc80e700c21e22073c1bd0376089c11185f3069a2f540ce86ed0df22e9c1a88bb4819303242238bb9178210ac01986190bf2174c001854d0a8a094c12e861317562ed42478bd100c21e247048bd50d0a164c48985ba80c300ec3f18fc91f0e014c232828100c103262fc80330c32000c32b84af0ba6185440b825d0daa14245da8bd500f70d4c7c640038066155c1d881bd0a9a0e9c0df800300f6120c5d88bc101ce2e840648bbd024a40e45dc842d02562eb417282b9026204ec4578025095e12d209dc0e7025604940648033037a06fc098814d03fa04ea0a6c00300f60494241803320720e9c07383b102560b945d88ba1175a0ae40648131029a06b4131414d97722f040de85450aa606fc5d2850109ca22d409dc423004904c62ab854d045612d2095c00300f62f040648bbd024a120c0199039177210b416e8241008a2eac5d2873504962ed2092c07b000603245de8bb10cfa2f12064c0e707620e9c7da800300f6120c019812b026217ec09d80c9024904ee7fc8bb08263000c03d8bb1178a128c4f5412b8256000c03d80330906122c5d884a3179a19945e2844b037a06fc2e985f90336012c012863903fa055a095c07b0006120c01980110249039e03580e70c52129407382e300f6000c5e68bb10cd62ef2073c00300f6047c241407b81ce01ec09d4105835e099205ac5d1020901ee01980b500f606e42a685450376173a06ac1a50a3d02d6008803d016d01ee098808480a700ec2e88c04800702d400180330aae0ec42a683a705ba035405b806b05ca12bc25a80b505ba00cc001807b08a2014c6438435191d014e001824300f602d416e80d5024e02dc037806b00660e9c1d882e5095e114419f85d30bf210ac095805300e6053412b8e0102ae173431f414d829a10d47578cf2829b31541618cd0825730247578c1e81ab02d416e80d500d6057a06ac07b085600cc3a880d509462f7a06ac5570a9a12d401980b5024901ee12180b50066000c1d881bd074e06fc06a833f05ba112c25282e5094640f4457802500a601bc09283a707620b9481e88ad1162049c03d87430e823d942cf86690aae15342a2855317fe326c16a81c318bd035612480b505ba146c0af80b505ba035402c80551811035605a8243029a06fc0de851b004a012c3ec8249000600cc81c80d50cfe338a06ac1fd000600cc81c80b505ba090c017807b0e861d043f18f6506ca03542328f871bca1cc423640d5816a0b740018033207207f41b2802f00f61d047b285f90486174c03981b9037e035431c828102ae04ac20f8731044e088c30985f3069a1bbc63f4365837206fc63284fb06ca04aa28dc249000600cc81c80b505ba090c1d883a700a601bc035814d05ca12bc28d82570b2a00bc03d87411eca19fc5ec4595989e321c6798ccb0be24012257c01d0bf2174c30c86570b76108c25786148a37053428d866b19c62f64017902e8a3706e40df8c7d19e600b4095807b05021d0c06a87e31fb113ee6328c87005a37d47c34249816a090c05b812709f6014c5f882dd00de01ac0148c8b18a6092460a82c3199d13ee33f8242867f00b401781b9037e114419f8c6d0916168a171c1bf03760b8c03480fc829b044c0a644af8a9a0e9c397445188a2408a121c0b50066090c659843b086a32bc1a78caa848732cc257806b181a02d416e806f1892320402c81fb00e606ec121812717ca000401480970a361d0c65f84a3027e109c2118993127a20fc7374243895e0e9c05a82dd076201ac172801d1902016400185f90066174c2a68739207201f465587430e821f8c7b28fed0486330c65f86190cae16ec342871e895f02d416e8c8100b2000c01981bd037206fc05b80250e7240e40fe8cab18ce174481f807d0e861f8c7e48f87180a0d9623287f0816b004405b8049016a32ac81f8011016e011405a8c29008e319c0248cab00060d941258ca50e6a32ca1b2c0b5002202dc013800300e600cc0cd8c81195e08ac65f8f8b02be3032115c5f9002202dc1d883a7019212cc17241458a9a0e9c7db40b5802202dc0018073006602d410f819b0289057e08f8628828b01642fc8047008a012401380170066174c5ef815f028a308c61a811300f604ac3a1874105021f8c7b28f871c9a11940f28c40828b01245ef8059008e009c01990010e861d043f18f651c9a08ac0898365028a379463a8d1908ca04ac14081e486cb011c01985950ba2089c63e82b7019108ae0028fcb19fd032600b85d3073e151430c865709f618e4064863a82bf) (ReplayFast.packedGroup 6 0x35c355838d183603fc236871b0a7a15142b886890dc2058c0b681f707d6264c7c187d48dc30d1c1a285df07462a9c31e468986ca035c35583cb0e3615142368c1b01fe18cc31681f701a6120c1f585fd0d9a3e0c2dd455d84220d1a1b2c8e701ae2e6459f8a2f15f60efc17b855d157602b4138868902e230a45c0876f06ca157c3cb8a7f05260fac4c9867301b21f5a344c38d01fe07dc344861d8d5e08641a3455d95f628bc1df8917167e239c30e80a51516058c0b6855d06ca1b8453f4a8b871a03fc5d681f70d13245c06984830c92055a30ec8e7167e2bec17b8a2f077e245c30e816302da15743b487750dc229fc06f836505be2e740ef81db015e09bc5c6857902ea2dc47b684230daa147c31786350d111b861f58c228c3b245c1c680ff175a07dc069848302ae09dc30c8f6c8abb054c0b881c90abe2e0206bcc1b01ae06e41e481690aba0c4c1bf834103fa18741f083b704f21b842ba81d7008e17140ca818d00491b8618981b907920f840b4837f06821ce42f18b990dc208b41b7461d8aba0c4c06b837f02d20f241a081b918362e542ba81d71d1a0a9c30e83b707ca2e5a2aecb971e021572310c27b13cd157606b81690792239c1818b950aea075c0f480a503263a343128b3d15f229f44588b7f05aa2dbc0658ab9077a09c431082f485ab12f42ae82d4900f197408b462185be1e4a302c59b15163e9216fc77501be09fe1ab853703bd035e60d80ff01ae0c4c1bf827f07c2305c1e585cd0c0a0c0c16f8a31157a2e0c1df80ad0b2a201c3b783b70f2e09bc14986250c4e0d9c5b942df86fe0c4c1e580ff05bd181607f8bd885bf07dc1f081bb032212041db82df029909fe06b8c1b172a18145cb80ff06260f2c0fb83e50376064406983b7029a188413f46059836035c5ca8b9701fe07dc1f283cb06fe0c4c0dd848101a6120c7c183b70c0a18842a487349853054c0b881c9038a157c0568ab081af035c612cf01172d3046362815e81af035c5ca8af9145a0f2c608876f0f2e2ae40568fa50c4a189c1b38b6e9823064c55c859516fd0e5e2b8856d182101a603483971065035e5cb83c701ae0de45ca822b184a28b206bca2d01fe035c0fb4bbd815e3d6a06bc211077e0f1c18180d309060fac2fe8b9504562dbc60384bd015e1dbc3ad811701b2035c4c98bbc984b0efc18188e707e21f043b58c0698471f544c94c1f874a0aca60dc70d0e162e6260bcf01173130561f8859b077e277a608c3bf116a057c2ca8aaa981b0efc0af4c098abe072a603ca2d02be2dba601c19d03612ffe309870697f71a8439c4bf187f611da5efc205068d2f565ea81f697b3201c3a44bd583760f8c0c883710f8e1c4413b83b697a30f1c10d86af06850d5e0db87750f360d5c0c44bcd8c4a11da4c7c6d72039032e065898e97930d441f84bbd8dde0c5c1a04bb58d420d125d6c21b0d5e0d1a5d5c5891f6d2e9e7bd877a8fab03dc3ea4ba5842209925d0c0ff03ed2e7e1ef81de81f303e47f44b9d81be0f7c4064b5f9f4a2d3e3cb876e965703640a64a9f93de057c572427f81e609fa160cee719463af41608188951b064419a47d581e60092034c36b0faa01a40a64397872e1f5403681e694af0eac1ce83b1129d282e18b869093d722842dd41e3862e1a840f149e788be188a4c9c58d033e079a1abc2c706ae076a4c7c57303ad2076372881c8dc30fa438686e50dc2253e7c18f55076d25361ec83d514ad252e17b82fd1521239e1eb83d515a122d650f815f16bd22c657c80df14f916ae2d585a70ddd0d263e58348915f0edc7c182770b7522b67b083f0913f012420e483f8b121c82419c58d07d61ca2412c6510b75207637085ba90333c04186480d8af6077a402c3d903bd200e3e0876b02bd1f3626187cc8ff715cc1e680cb035a075a3f8c64501a51fb60bf87e98af607723ecc1710a091f463618b8e8593191416447cb87560aca3e3c6d10db616ea3dec07302351eb6108826c8f17160c25a478388663a4229dc45b0a751d962e08aa08ea70f94595474189ba3daa119c08704651ce61e487e88e6b0f1c3de449d887e1272104c03704111cc61e286788b3f15fc2cf42498afe0922236c3cb08d9108e2c48422867f159419f4557886a403a19ac58b0aad04ee2ef813a82570cd409541258bc20492397c5751f65115622a8e1e8d6f01c43f6404f809e1d92344c4db0b7519e62b090268c53158436290268b9f3f343a882aa8b9b0f2c0b886b7068917161168e748b4716047fb459f88b6131425a459b877a0bf41f845958abe3fc20afc56102bd155e1f380fb03cd15363018515085114ee63984948a372fd45f985588a2314440ee44fb83be14ec08c44af896a15042c9448f86021f5a245c3e10b35120e2c683eb0e3d12060c883e306d911b635587188847193c369872086cb037c17c87690ede1dac3ba879b0eb61f040ed811707e2199c1a882ce867f116c262849885c712f408b42dd8daa1c0216ac1170eaa1d5c3ba87b30f0a077a161c0691c4109262b284c50b25090e0268ec518e108ae31b8366838717fc0cdc6490b75057e05781ca82af1b4c803414d87d6209209dc047054e087209bc45b0ab2121425a4131890212342ac412b82921a22092c04d1da1039e2918583089e175c6f78e1f0ad613543b140c98ad6116c3a740618bb6)) (q (ReplayFast.packedGroup 6 0x35c4fc83c11946329c2cd87bf0f821e6c0c48311140a0644595821e822b075407f830d12960c3c06b80ad051a2b141eb8271022a0de416586050b3603643df87c50f361d6c40382cc822b035c56288c907d6252c1908069163a034c24186450d9a045406c814d034a264c307826a822b09c41eb80ad078a035c08a82cd0b2a0e5c3ce8b170f2a1aa414986250e2d0c8606b86e716390a360ea80ff061a0c3c1468321071e2be2190c321015a252c07f8db50d12239c0c8814d1d7e00f402281b08d1303fc05683211b6a004c2b883c50cba1f043e2876b0e7a165457580d30c8a2be435487070e2e189456d465d87e20c861bd8af90dce2b42146c1d5051a0b2c06c83d704e2252c190879d06471fc41664321815a1dac66885311fe10b2e0d3814c851b075407f830d12960c8208ac271015a0f143b4876f0f361d6c3cb8117022a0a34149865d00e6081462482ca86430f5c13880ad078a06d41908ff1038a14c466887c106460fc2190c27107d61da43b7879b0f2e1a241468771064e0c94653818883ab035c590830f03aa0e3c5cb41d594622bf405681b501fe0c344a5827107ae1e642b8873f169e07545f383211b692d3e1eb8271015a06d41e08ff1038a14c466887c1169e0c8e19383231ed20a325a7c3d70b35075605681b50782035c07f876f0ed61e5c3e08293051a189438b8b970d5207543b883270b351dc67278c2b06410756022877103a91e661eb8271015a06d41e080ff00262f9c6da832102be2dca190c3c106411cfe13880ad0782252c2b883670e36189414987990e7e16545c186a9172d19e617a8b4f0cf1313e6278afc99a30f140da876b0f2a1ccc0e28ccf864a0a32187c30f1741332e3df859a99871fb45124cbf8c2609aa4c7c48b07561712261c3e5131d0c3e55d8a2f17322e5417e83c5036a035c58f86e7167e0c441bd83d5195e18a43df87c116e21dac7f88531031209c42618afa843f09c41eb82c70e66087c187848099770dec54e4cb786321712659c4d909ae0c72657c3d50b350c863b4876f03121e5c190439580823df2190c39506420a321c9c319076d0cc67808a30859f081419842cb859e0e4c1654cab8bb20aba652c1990b063f8a3d3c7a70f71326e356869f1049325e2ea86be8f4f1e9c1f84c938d5a1c1a3ffc3c30abe056c0e447ed87ba1fb21aec17f0af60d743ff81dc991f0fc47ba83308f471e8c1994c8b8d5a16ea34dc021002e033a34cc047008a0d022ccc69b0b321a62147c3bd051d30de6da8c371c2d20963258824990303ec19a858b0ca6320431e861b096a053c643c41f099d320619a858b08b6156428b814e8987163407d833508b6195427984b509860da263fc3d507e131f613c8f0e98f7117c3a74c778bbe18ea329c64d0ca616ea63ac3cb1cd131ce57c8605157131c626e85588593087c1644c6d81620b8a635c8f5004931961f28eba80c7099413680631f61317e06f82d498bb2d3c1494c5984323156307826898a736d475e8ebf057e385a5efc15317bd2b6e30486130d0212fc56d4c4f87b62d02151c2a300f9312610f82629883067c1a04c3f8ede1e5c148451189a615ec2884c298c9230a261dcf59023530261df8c088feb120c3fa80d2986f04046b64c35883a400c02482aa8c03180432b4c318b123edc38f8649103930a6327854898470f1c35a86330e31071e05781c69837136c36786a114152f66189836c97ab1f5475a4a8b878e2a2a5e4c6b906852a9e1d582aa9517086c2ea834293cf137c2ac49938b12108c0cd8fb68faf09dc4f347cb8d5e1e7e30787068f270c4c36b836e8ea7184c134473984da09940318e208e6b2e54373c6d7090501a62c683eb00d11a2606989930c8a036416646438dce1ca22e6c17503b90f261df83bd13bd0d965168b6f077e304216fc5830d6d08e63588171068d08be1e387cb0681035e06b82df06ca1aac11c872f071a1aac7808abd146202b417e83bd123a0f2c07f846d0e3618942a08571072e004c3b7879705220a4c102826f068e0d0c0b1816d074603e47e98025045e021c17781e504d108e61b283cb01ae1aac1c6823902d215d47d381d7054e149a11cc0d705be0d947808a310d5608e45b983bf02be1dbc3db80af071a064c2368b830c4a12f423b83fb17fe2d5a1b2cb991e020b7e06b838d01fe0b7c18983650d560f2c2e68739068a0d0c0a981fd079228c457e8b83077e157c0e4876f0f2e11b438d86250bbe15c45b980af1f4a2f5455e43c98dae190c38d436597322bec1f287530dae0bdc1eb8b8d06e20dbc0c8821f14fe037c5ce877b0f3e0b3c322800a85bf035c1b282df07231aac39742df86ca05a41e488e701ae2e6459f8afb05ee0e4455d83bd04e21a240f48a7f01be0b7c3aa8793022e19cc17a4689814a02c40eb857316e10e4657d82f702d20f24473838d01962eb45b881e914fe037c1c886250c72186439a86b117020b5405281d70a7a3edc1d18d38872305a41e480cb16e22bec17b81e914fe037c25e8b3f11ce0e3439a86b117021a24052811705aa1d543ad865b0eea1e6c3e282cd03b60b3c1c88bc88d130f243448f6c8e6b08447d34689875634e21b2c0d706ca1aac1e5868914622bf439a8abd015a11b438d862516be0e5a39ac91d0d560e3423687350c6618b418b85bb0c1a1c1a344c3650796) (ReplayFast.packedGroup 6 0x18f45b986530599052639786931d1a0f442ba8b2107762bf418683d7054a0fc40eb87c102a61e84199831102922d022b7c38f0e010c8e1f0822d070a05ec1918a5703ca0b9a166c2cd18d913d60fd85a504490f9e25f8b4687c71f1c14641499d1a1cbc1e885750e160e140dc830d053e0a6415281d70356067c0a4859b080a3d3a0a4c385033e052438243c18ade1d3a1cac4dd02a20ebc2ac43658c0637b2190c27107821cca17bc60d071e180c38242cd84f63dfa160c38f07a203dc160828d8c1a1c12115c3850b890646643878a830307a4034417b870a183411a826b04ca010410e4149848e0dca05ac3cf188902ae1bd88ac80d30f8c78080ff03ee02d403483cf01ae2c7c05a83e300d20f3c181873511ce0e642c68fb70e3e1b041e783b9167e029c0ba84b30299029e1bd87a680d303fc0fb8069145a02d4055822b00d227bc17b83e30dce029a055ca2f00d303fc0fb83bf01560f8c38680b501ae06ec1f58f83029205ec56283e7161e0f5c17b815f0ede1dac3ad87c107e20de424184bd163a046c37386cd132601cc034877082f70efc0bd8a9f0ed61f041df818115f105ee17b83d702f60efc06b879d0ada1a243b587c107e206443cf833483231b9c0c8814d01b21e620bdc17b15f5060637388e7060619720bdc73505ee0f5c1df8b3f06f60fc44018b70829302d40a4822b01ae2c7a0a4c0b504562bec1f180b50292035c11582f711ce0efc59f87d10f7e1f043cd87a50ed61ffc27a8b8082930f8c05a86e704562e5208cc3c3023102ae07f80ab03ed04661ca87fe81a7008400e80fc8157052405a82f107c60c844f78365045628b4053c3e301ae27e41468a05143212f41dd83d707e21f143ad87bf0f4a1e6c43a887107d606ec38680ff05da0e3c0698483072e289432286c10d9a287c3dc8175030205ec0a680d905c6046416680ab014e0a8c137842b07f60edc267831d1e22005420b43658dce28b2190c3e307d61c340dd8f83029202d417880d706ca2b141eb83bf064201a411583e7161e057c25e876f0ed61d6c3e0811b07e201cc1bc833501a6120c3248157042a31521b2c3e3029202d417880d70f46239c3ea879f066a0d923cfc3eb0e1a06ec7c1838f09061b344c986a70f3d1f5605a822b02911e8e3738af90322053406c86e7078608ac3cc8c068f3b0fac38681bb1f061e747cf47998ede1d6c3cc8b6e8ec71b547f1414981fe07dc51780d7163e0f8c3d1814889eb15ac1ed858d07d606ec38680d30906191436087b902ea053406c82cd04de0edc659876282930f0c1f5870d03763e0c2c682f101ae2e5406984830d9a1b4c32286c115f62cfc1eb837b07e21efc3e0879b0f4a1dac3dc87ff02be05d45c08b71029a15ac06c82cd04de0edc18e8149196613d47d590111fc11f461bd83f08f471cd41f1479d8c5a1fd23ccc0af05c51dc610a82628e5b16242dd881d0c9e1ca21f1c0b507c62e5c5cc80d7164228c439687690eea1dc45a0833106f61e623b8c30504e608b42458385151a036454083d90ee11cb61e780d716420f0c3ff815f17061cb45b9479981ae2c841e1876b0f820c0c1f8477183be076c2bd81750fa11a3e34784dd06391cb631b872c866b0cd459e473f94fe1fb45c643e793f202bc58740fb87ce03ec7fe4725803e00540674715875a1c92171c2fb05c51a261e187ff11690f8e1f18ba089571c2c2b684d509550f8e57e83e3189e02d406b8a3116822c841df837b05ee0fc43e0876b02be2dcc2da8b988c870c441bd8c8e8c0b0dec59f43e3816a2e645188afd0b6a0f8c5b945b5879e08aa2c5cf790ffd0f8e17b83bf07c6162a2cdc3850d86091c253458b815e057c25e876f0eb6045c06c81911d6913663e38704894f1b7438243978ada16d21cac15b0f450d9e01e80ce8597169c32b40b5816a3c041658abc866b0dec58e433187aa2d02165c0b505960cc2187c29302ad0b2e07f81f70596309405a42cb85960e3c05a8f01061d0a4e2b88292861f02d418780d7066a05d45a08b2106f60f542cd87bf0f821e943b587b90b2a1b041678b82864709941ca826a859f1aa438042cb81fe07dc54680b485831b6c07b40b5816a2e82149c63103cf1a9c38b411587ca190a07bc57106ce1c6c31586311d6503ce2fc85ba816b045406b8a97157a02d465d86e7157102d62c5830f1296045454880ff061a0f5c06b8a9713be0f0c0da88a103761c2c60a87bf0f821dac3d0815f0ffe0e5c5558ab108b6156426b84d9157a02d405281e7153a01a41888293059603cc07b87d51f5e0234209850500a21a4c1674293994e3af41608189057e193c3248e1713d6129c29d41e787d606ec385858b08b6156426c819103ce2f542098f99092a18ac31884a7103a20ca05ac115061e1c2c0dd8a9112960f5c60a87bf13be035c54b83c30f821dac0af8aab0ffe2ac455e83eb072e162c22d855909b2135c3e2875b01fe0c340da88a1038a072c0a98531016a2a7418e8311031209bc03483b705260b2c06c87d5022e104c25b85050e2a124a149cdb518a602340238262816b162c1f18383032236d40f38bd501b2011c02481171d263b8425f80b4843f1aa438341d58d521c5a08ac94b01ae03fc18681d5022a27e44f7827107ae0a342cd821f0f7e0b2c3cd80d906450a361bd8a2d0dce281210fc3d704e2))))) (q (q (q (ReplayFast.packedGroup 6 0x106400b85ba818303040124315862a1d7a255c04308310f9e1e388ae87c707fc13143d38bba10521e6c5dd113d0e1605880ad13950dae1c48ba486b70af415c8eda85c70b1478542d383fa080c169429784220a5a169c5b90b5a2f22161cdbb05163a6215fc5f10eb901a61c3808f0c1a01a2152c53f0d210a663ff828da0321fb2133c01b002205ca09dc3df036e04ea114c69f1915075622d80c5098e0b4a0e8c56d0b120d8c38b8f9f0a5e0e643278fb6833715b40ea41818166189c61f873082d7108c2c4816b0c560d8a0bdc3d9150105ae07b830f07321c7a0b3c0b30c4e19e20b0c7ed1631020639780811d1905262b6852f0e3504ee3ba87a50312076c15f835a818f08b407882e4817b174c2ed86fe80c70c0c0314069846a09aa031c0d70302018c0b0816700d2031c3978e8d0bb606e40a485890aea3c0407f833502d61c7c39083a507a6192432780bd02f622c43978e8d0bb615d41e88625038206b40d381af03ae37a470e80a50276074463984e109ca1fec61a8e1882f706044588e16817b12b459380bc82d7176c2ba83d10372070434286bd09c205ac0eb813b02f6069c0d7819b116207466f48df31bfe38746a98143006e015c0ae8fdd0e8601f421584350ea238620cdc2c309561674133417b8e7217dc30a835d01260dac0d841678292162403481b90e1a0f9438f8fb70dca192406383d10aea3e0c1af416181ae031c031814902ce3c04034872f1d1a176c07f830d02c21af4034872f0aea06e40a485890e4212a4593416780d2031c3978e8d0bb6018c0a480ff0d0a1af440c816182d605ea069c5e30d75031e0318b94817b034c2dd406382923c0403140a7870a08b4114848a80db178c35f406380da035c0a48069017a1cbc74686a70d3a018c1f1838f0d1203fc0a4818102c202f43068167018e162405341678292385c71185890e4219240d485bb1c0a0d4c46d416181a6162421180a783361c82031c69d0d4e15d41e886d70da61bdc37a80630276075c0d58cc704d618b47038e2080db02f40c085c5014e0f8c59f838f02c2385c711835306aa38146f9806d051a3ec20b0c149014e16242598720817b052478080bc819738e430e8e26817b01a407f830d079a06040a48653017a108c32480c70196136439a40cb83021712063c89101be22da05ec60501ae0f8c1f380bd071e01a407f830d079a16d426c872f1d1a18b40bd869d054a0a640b081670e0a184c30684cf1c0e3c3c6358025097a232446d837b1c4d02f63028653071e035c07f830d07c606040348149167e2bec1ed87050c26094c12f860f0cba0bb42c283a5018e063c32480bc818f1c0414a81b11fc6074435f40bd879a05d40cf8197019618e417182b30eaa031c05e8775004a076c448465d871e18140c083e30e0a183c129861315f6194c03480ff061a0f340a4870d0cce1624324877b0e3e1d6c1d282e30196116c0b081d10cb91cd6759872e87cf12cc32942e38c720acc052811705c60f9a0e8c1b903a22c9c3804689871e1c12333c73f167d19761e681b90ae6032c22d816b13cd194e0a48605107d18761a98e0a8c0b03fc18683e300d2052436686d3014e0e3c1e684d90e5e3a34316817b1c0e1bd414f81ab1c4209a2053c1490daa0f8c0c08b3f171a029c0bf8a7e814f0f8c59f86c101ae029a0bdc3cd0aea05ec74645c595f6037c53f45a58cc2196c7204467803e0c64233459b8c0a2c7a2c6c38b0c39029e58f8afb07ae0eec05344fb87aa029a26cc6330d4e1c621f1c4c302910d76132826301261852199c329064e395a198c389042e0234131432386220f741ae42d5864e0012166c18d196d0b063588fd684f702bc61d815e8463037c27d41198d2604620c8c311023105260a48b9682f70a940eb414980d2035c590891d02920de41bd8b4117321cbc74686a70d3a05ec31683e30b7505ee1e8839717063a34312872f0d4e0c0c48e80d701fe2af40c88afd061a0f5c0bd80f716e602c426c4191957a0f441cb8b831d1a189439786a70606247411683e1058218f45b9861904f602c417780d903d22a041ec82d482930c0c06b8b21077624740348b9907a21cbc74686930d4e1a740a4819115fa0c8c2da82730c5a2dcc2dd84bd0c1a08c4166833116820fc432187c5040a1d6c1558267014a1ef2191c3d1072e2e0c74686250e5e1a7435386930aea0c0c06b8b2107762474191833116820fc418887bf0f821dd43d087b30666054c0eb80a5071e07a454087ed171e194c2c68ee71dca03dc33384e508ee2dca191c69d0d4e1c2c191817b01ed06460a483d1072e2e0c74686250e5e1a7435386930aea0c0c06b8b21077624741eb83f10f821e543d081910b6a18b45b985bb059a2d04188833302a6075c05284d983d2317c54042cd8c1a0e1426c41919d1a189439786a70d260f442ba891d16422af417a80a50162075c5b9815301ee0ccc0bd8311168105261e8872f0d3a1a9c746830301ae2c841dd891d01fe05241828abd059a0cc45a083f10f7e1f143ba875b03d22a043f68b8f0ca6163407b85bb16e6186c63680d9032116361c786d905190b3607f80d7060605241828e8d0e5e1a7435383d1072e15d4385891d03720b341ec8c8115010b3607f80d7060605241f0822d060a2af4397869d0d4e3a3459083bb123a0fc43e2875b0582) (q (ReplayFast.packedGroup 6 0xd40048bb7190a0164626804104a6335c7e8878f1eca3f143fb8047010a1d9466f8cc7200230ba023c04104a6002466b829f008e19bc66d41238b8610dc30540478082094c0048cd7190a31347e887890fc600d45db829f053a336c5f58027008d021621f8cd2808f171c32c8cdc804f00a42df903a8013010412980850246002464a8059203e1e243c78fc514ae33b41f9802f00fa01dc2188d050d2a0c7c02380270be607ec7be821d1a4e16f42ef86831a421cdc30b84a31a49011e0238bf902022a362528c1894af094c64a901f0f1e3f14013804f063e1a52013c253192a016414e8bf9005201dc080810f1832129468240098082021401382150012196464c4009842a048c02c901f0f1e3f1432c8695063e00240758cf080130854027829d17fa00a40048077087a04044afcd09094a30723e4cc8d191206cc64c4027810a010409185eb042a009c64c8c47193a16fc33780570f92182c3fe8fc501d6171a3e4c4370b8d0856388870b0429009e02c8e091eca1fdc3c78fc50bd61a5418f87c9001a01f40048ff30b7a009c10e829f053a2ff23e4c0591c121e3c7e280eb0f5f10fc3b345c78bfe08942e3476799d2346c3a1c5ff0449048e1298035178e2ebc5d481230d9217fc5e746c98e221c2c32c8bcb042b0a7c63b4123806a1c4438781fd044a2eec3b3842f177e16ec2ef8bcb0cb2128c5e740858082094c01a8085178e2ebc5d48bd70bda3a5c3018f65044a1fdc5dd8a93178502163888555076a152c2a181fd010a32546238ca100ae180c1b282250bc6322464f80eb19221b243a1408580b202142f386031a52318c74b878f1eca3f143fb8123087e3472075c43701d5021602c87110e1e07f411285bb0b7a178c10a87af0bda0164042860b18a2318462b86c90ff11ebe10a8ced1a4e00bc03e87431a261b263f18556842b085467684f5886a344a10ac43f086e33a2091c00900fa392c600802b1a820a746638c42808300d413585f903fa00d413585d90e221c3c2dd40358e2215541da854b0a8607f41288035042a01043018365044a177c27a84a3024513d63e48ce9085e3402091c6c9086632b4088c67119e1010611f83af075209540d2836d042a00d4215825100820ecc2a5855103fa019428f881705ce1ebc3cc812303560544012809b09ea10e46488cb519a6347468d8bf506a60aec088895e8f9310cc21c8ce48f5f10ac032854b0aa2147c40b84290b4e179c1d98555075e12940d58151004a3f4c7a886c9086633f46288c89199a30cc285875c8d9332d43328d1a8b8f128c67244f59962114e3328d0c842b094412c8cb9047e325401a8255034a085464a8cd718b610ac22984b31a4a17c40d58d13187a1d74284850b1f8634a2229cc9519ae316c1a883af07520db41d982e50e1a2b5a10ac2bb08a500d612c823f04a2095410a8cb9006a3d9466b8c9509ea069462d44f580be0d44726822308a71b246924215847e095412880350cf60852226c6030a3a1bca10acf6507520ebc6418ca90bda3a5c625821506de33241a9870d196a113465684491659113603f81a1185908567b28ca908a61fe43f18e9718961c442aa83b50a96150c0fe8cb50c060da41b28225089a177c2f18cad196232f410a8cc4806b094411f82590fee00d465c8c8308a717b43058ff30b8632f4656822508a632c4200c6630bfe330201ac7c90cf600d2112c7110e1e07f42f285ba842b171c2718469080100d612c823f192a09541288711076615541da854b0752150c2a881fd14ae33b41128d2906ca16f42ef85e3042a344c27f8d211a4e138c7f68401006a11942348bf91a0a3eec22682e518320ae456c422584b208fc128825514ae33b41f98c9519ae1c4438783a9075e07f436085f306a60dbc54685bb0b7a177c2f18d211a4e1a0c27a8d25044a1b2615c84b31831089664a83530be60194112878d0f5e1b242848093102d13d615d861709e92a3664a835307660ea42ff82e71a4a0aec0498aca94af325466b87110766155438783b50a960ea42a183af03fa179422483650b7634a41b785ff06a60b9c69282bb1595272e3388c98929719c47258d3091cf19f468645c18b86170467c48db850e36b2464c5e10fa122d62f6860a91631bd4745413b87b20eec18883f102761efa457c3cb0ace39a2456c45b154522861d683a706d9227e1948f26912319d478c48719e2210d46c0483380c626ea40cc2491649201e1cc839b06d21adc1b6458b8b160fc2401c1530a091fee2b184ff0feb151c2c947f1827a04cc24b47d58aca3fec2c947d18ac63d8a187c19b090618ac187472387d21c8a3e2c6310d66149a3dec3c303911e4e1c08792838f15840e3464d871e2ffa26cc3cf09b10b361c182cc81eb03d463e46218c9a18821d8c3b1000618941cf82b08f7300b40024629878a18a23d3c06f1e610d6e6c2842f1b210b8e1718e0d1c7e0aec70e42e386b60b8c76047a5878a072a11cc38d04711e8e00a801118050c560b183148f43178420e479f81be2e7a3ccc54b0aaa12d23b8c06f08511d7e30385ba8e7f012420c44918f1610a21e6c49107991cd613e86228dcb0e8c1cc83428cf3007c00a80d08ccf15d4293465d886e3c7a329c3bf03950c5626e83148c3b0a1c1428dd28c0b175c20d45c58bd21d721f1c1fd07c5167605789c4895b) (ReplayFast.packedGroup 6 0xe2c2ae40f38d621f62074c3e50f25034e2b38506814f159c4114085827a04d405b407f8d7e1c1a03bc57d0b2501b60d28e86809f0a1c0294047850a3762020c5850ab100d60b98c0280630c2407880a6804f02bc3bf400d8b4e16bc31e4009820201da003c619059618e2000c035000209040038607044a002400684f5178d003621b8433178500265dd8ced087e33a2003c009000e000411d824103fa00c42ef800d0082009c083867112bd010665c8d05020e2a32006c1fd000200c42ef8009047609040068cb9004f32f4658865909463302006c0010482001c00481fd0062177c2f1800d004e34143388d08804f009c3388665094634b2013c02f1a4e344c0c18fec801b0034000823b048207f46768cad0062177c088400d800207f42f28030801300040fe80090bc600c2004c007000208f411d8241006a07f40048607006208942de8219001a19bc65c8ced18b6044c017846900ae40b2006c4b70c0e01c422b836908521c0c0068199161100363378cd68013009c0048007000208ec02085df197a00344a54041800207f4018c7110e1e1d7a013c00104821c4438781fd1a42181c2ef85ba80130004120823b0012000411d87110aaa0ed42a5854303fa009c33e85eb199232f42ef8364804f000411d82410e1e32e4690866b0bbe06a469240098cee19bc65c4007800208ec12080350e221c3c0fe8bc70c0e16ec2ef8bcb0ce22eca000c0350002093c003800919062ebc0138c8919221c442aa83b50a96150c0fe803119420d942ef89ca806310dc2e1802f0e1e1c2c2f58aa100fe1fe461387e3066e00c47f684e100da327a013c0090002093c6418007044a17fc3328c9c801b044c7ce400980020e3c01a80090002093c0068bd31786150c3858551004e08945dd84ff09c62e12013c5ff17660ecc1d4870d05ce2f3c15d8b00801b1c3c3858026801300347b287f70f1e3f143c487e3000e00041278009008e010411240098012011e023804f195a32d42ab8cc4809f170445a843f086e19943b340478e1e1c2c19c85e30d7e1384018867b195900c62e184371fdd0026004867b006100260d984450bca0ecc1d085430aa23f9c7a8850305620022020c0410cfa1002020ccb10bfe114a006c059000e0004127800d087e10dc65a8e4d0ecd00360038001049e003433d85ed00b20a74656400d800e00041278225001a17fc3308cc080631794387870b06721afc27e8c2d093a32d2006c059000e3934006874311cd009e19c80d2801b001c33880591c9a08942ff81b31a59002619b804e800f001c0008257006a2f1c64a824f1972003468280090cd612cc69240098002095c1278cb9006a2f1c64a8007001a3414004871107661c3c1d4854303fa0b9460c8799057217fc11285bb19da177c6908ea908d22b9a006c059094612946928c190be23934083878f09363f147ea40078002095c01a8bc7192a01641278cb9000e33b401784311a0a128c6928e4d0f1e3f1425284b11831001e0008257049e001c1c4804e80130e3c0004007844a32e42ff8d25000e2fe4153865f1a41001e11285ff1a4a32e41d983a1014a0ac40d9866b1a090006004800700021c142a5800d03fa150c3888555076a0d92006c5e30c9a0da2000c00700020104004870f0e1a009c006851d0dd100360068c94804f180c0008007192a0104006c3a9075e0dbc69483530e1a2d0a003c1fd0bb21c4438780f28003010400480350c1209ac0068001175e2eec003805d17461b242598bce800f00d42f6870f0e1a001c3fb8f651c1240245eb834d0899001e01a80e91785000600680350c1209ac020800903fa00046448059000e407c7b287f7006210f467284a319ea196401340318bda3fcc013c21519e1001e387870d19fa00c428e860306d216f4379842b069a001a000c0350c1209ac2e1843700021f8c3fc860b116a17a410a8c9d1932128c3378c8c8003010400084370b86011c7e287fd116a009a023c0410002011c013cc9f0aae3242000c4370b8600bc388870f0e16178c04285eb0c161fe43fb87fd0fc63d947e28fef1bca407c27084650d7e085c10886411932009c03e800117c2015407f8e2d181502162f184370b861c442aa870f076a152c2a181fd0b760d942f3860b0ffa3f14650804780b203aa018c7110aaa0ed42a5854306ca33f2006c5e5006a182402087110aaa0ed42a583a90a860ebc0fe800d175e0d941b78bd706a6152c2f281fd0a861c442aa83b506ca1c343828b42801b010401a860904d6085411285e50e2215541da854b0a8607f41b285ff001a34fc32c8030801b08942ff83f9008e34b464e85bf00b21ebc00640478bca0fe432c86630f92342480f8fcf0f1e2ff47e280291a2e10fc6fd4041806a010466682250bf217fc135808519ad0106388870f03fa010466b85d901e5010664281fd001200d45db805900823384304826b008e17fc042ccdd0cb2085466d40478b8617cc01a8bb707e601640fd87110e1e1c340fe85bb0bbe178c66d8cdf02461a0c3fc87f70e6e3d9430b822719ba0adc32b40418e22155438783b50a96150c38683690a3a180c1b2842b0de61ba42de860f069a001c66b4009806a01041298009176e321466b80590bda011c670821d010a333414ec29d0b86182a14ec7fd1f8a03aa10ec437199a02163018224808f))) (q (q (ReplayFast.packedGroup 6 0x7f4178832f079e0aaa07dc3bf0ac2072205bc921016e033c492838d0afa080c0fe86d505da1c841cc8c4108dd03a62698058816f02dc0678920816f243c492887b03fe0a0c1e380b7112e0f642bd8249057e1da43ba87ed03ba238c0ba80e901f50afe47e8561077e16dc2d6820103fa072c052863905650a0e49288a7121e21ec490833911c6092447e87310ed21dd43f681ed112d03ee0ff820303fa0dfc5ec8399068205c416940cd85e60fc205bc1bb0e1a0fac7c1402181f60e2407f801700420ccc06680fb057e06b40d380b706f216cc0ff85b903fa229446f88cd0a9621dc1de82fd07aa32bc1888be317d236a46d78da117ce368c31487c106b2056c39988f91b82241c141856b0dde13546df89130afa04c4280433383e2018a15fc38301f716cc2d681ff03fa03ec1ae41b38aea06ca07dc36107c611440d581a5065e03ec0ff81fd07be033c19c8347115e1bd41a988e281f703ec37a82be865f0c0c17f882e857f0afc1818850857f07fc1b9835311c903ee2db85b303fe16e410181fd068e1c0406789250e5e07dc24080fb0de6100432b850911a20afc7748e93065e393a15fc33303fe07f47478e6b1d3e0afc724440185f20bfc44d435388b210041a98e7688030d642008ebc88b33bac2008e80816f005c00e80210372033405b4451871e0ee604783e2819f0ee40fa80cf109a07c40f6887b112e0f64181845107760fc41bd88e306722492228c7c10ed6303412488fc8773233c067c1f1019d0dbe0cd86a9090e1412067c38f03da033c42a81f5105611341b785670b6e16cc2d685b904920d3c4448887095a02bc07e8dc307f62232067c1f50ace07b41b783b90b6e16cc2d68017004616e41c780cf104e09241a78841095a20f407e81731086056c1fd8e58889b005c01080cd0b6a1a6a067c3b90ace07b41b7838f07b20eec0fa8249069e033c07e85c1077623bc181858a81fb16dc2d6839703360f3c31e40cf8b6616e42db85ad095a005c01080cf07b2080c434886706060fc43df877501fa1134437857b173a1fb40ee885b10c605d411540fd8e0a0b3c43683fb1dc2370c07e825f1c4a04046bf444d8daa21fa1b7c3790772159c0ff81fd089a21541b78399072e1c6c446869306f622142ca888f09a60164290888701261d4a1b7c37906f6221410181ff06de0db40d281ff03fa09a423f86f511a511361dc845903ea15742c0833905da3edc38f8645089a0dec41c88d9173a3c04455444d814e12dc19c83790b5a07fc00b81fd0eee1dec3b5873d0b86066c3548451043e18945ff81ab0c12140c226455d88b207d41dc870b002e008c0fe802110a2157446985b5079e1aa40678f8302e6163c48080af10fd163e5ed832717b915762df837903fe080c1b6836f034a11fe2b385b70b5a07fc0fe82690dea1c5c124863c88b30ee42b3850703ea0e641cb85b90046157426f85671f3e18941d3870b0b6e16b400b820103fa008425b858f0ab2116423f80cf0c7a0aac2f285c70ede1edc2f3830506f6236441c8b9d1155179e19c887f1212157c4288901015e11e22f2c7770ed6171e2e1833912121ffc43f455d8ace15f42ae85928b870dec43187ff11ad15760ff83790b2a15742dfc37b11c916560cc86c28abb1b5425184688a070bc434043b98ace0ee446285950afa164c25b81f110be07b40fa88370a061dbc3ad824911820c0c057811711a23d4c2ae4595918e07b40f888830b2a1da43ba87ed117e0ce4468459590be0ee4462850383ea20dc2ca8c0d0a050ee62df837903fe005c10183971f7a11441cc83b9079e217c0a9889d03da07d40cf8883106e08741b680ad118e22fc14681c48b7f16fc0f688828b7f07c40fa885f106e0f641df85bf113a16d446085c186063042281c89d0b6a2302228c56703361aa428287070a0611443fa45bf83da07d4441883707b20bf43148249118116be2c287628b470c9c4088a988abb220c06f88a881fb007401080fd1e0221fa2aac39906d9152e43b80ad114913d61bd832289971b8c234419186f60642258c08d0426098a11cc0b1015e279200cc0190022033a079c0f31f9a08e224ec4c70541126e0ba81da88f71b8c36f85ba88df15fc28f84a30a7e164a142c6d50d3a070c23441a984e60a1418382e51f0206a415544698b0a1c82229c567069f1324283421d8ace15f42c9819b0d521f443dd804d069d04862c085670e3e0ecc7db40598abe056c10e402d805a01640909008889b17dc30a86f904c510061aa83511d850d4e74083531ce50f7e0318844879b00bc21880592059019e04d804500cd0ed61e780b509b23e7c31685ba876717f423d8f9e86731b5c2d140298c3217fc2dd400980aa00a40044337831a065405d42e78b12117c32484b4809301241e6841d0bc2149a165c5850daa1c8215dc043082d0a9e19087c0853f04d400940c187560e741a040bb817603020d4c5df03510a7614e829f1b9e11a46e4429f88de11cc78f429d9e6e37642358f2a8517132c22b428584e60c1c175424f8b021c82120c3e51f6d08f614582851dfd059e1e2816684772e9c0ef423187d60bb2112c3df046108763ff877309dd085e35583cb08da31d41a3853d0ae2084437041d78ae6030c0eb42158aea04d40d9c3d103ad060e6b88d6f08d235da091c57118e9044e1e583448223) (ReplayFast.packedGroup 6 0x25d41bd818912ce0fa47a6864b136a1c7c09c82ff052618a44cf4189936226dc19c898506f60c441df81b507aa0bcc138862907e2267c3df87c103121dac29887ff0f7a26d44d4815306de029a20ac9b1115e26d21fbc1f113610fd626c81f38b121c7c36681f287d70e345d6438188460ed21b0c08f027d0c3e2c28399073e3edc8088360854b161426a856d0e161c5c7cf86b307320e7c1b0861f1f6d08de2f0841483a70a1415281c282970c6c69d40d18db21b3c01240a3898e3e3a013c027123e009c48a802701a2028c0138919046e24341c08893061e24140a5829911961aac0e940a3804e08dc4868381112615ec1fb86c10dae028c46e4381804e2454013891909061b341f5814b02d607cc78088f709b222e40b388a2861f009c48c8915072e0f3c45182ff0ada31d44658237121a0c3c449801d01a10c3e0138919122a0e5c1e788a305fe15b463a88cb02960c3c37388f711ba0f54169434988b61f32183c20508fd0bd626d8a0a846f08dc2c280270e3e11a41d1839907d222e417a802712321c6c29f85710d2223dc38c814b004e246431285c1114618cc0e142f5804e0bd4482814b046e0cac46e846912321a4c0c881fd11950bd601382370b0a1c7c1cc8919072e2452145c61b1f3d086e1e786e3077203f4319821b069108de01386d51229085622f862d0fa504662b5811883a70e34380414b804e074c43a412d811a0b34043802281a3130c46e40a382fe1fb438e8512809317542e98236803f16242ba870b037205ac3978e8d08460ed4024869d0d4e028c0e182850ab21c8426f86f5003e005400d814b0366034410a811f025a0a2c24841d380c607bc423404987a215d402481b3009a049420e85dd046d044e1c081128233116c3a784d5037e06f421381310046104c280402783da07c412480270232222a0afc41507a6178438b402783e2009c0f6815f03e2215a0afc1ed060e07d44164119804e23fc435890311f6159c2c088af0672230c46a837b0622057c47982ed07320e5c38d811911e1057e00e84f505f21b040e988b2804f057c17a888111da12e401381f510a50bd60af82f507ea23a425c802703ea213a1fac567014e0fd401384cd10963c042118835076a059c41842f587b221f443c8567014e22bc19c886110ca0eec1bd84cd10520c0c780842307e221741da87c110b21e54058862705e90fd625b850682430e9c1cf812082bf057c22981ed11310fce2b38592860f12f4013c3f307ea30342b08026802f0c1c00b415f88a607d40f8884f10fa0efc49382491e0223fc45e815f0ed21dd45ce841f1221024604881b0805b0d64016445181ae26ea089c3130225106e03582e0847b187411e440b860a122a0f3c56707c608840f384148443159c1f18f9f0e2e0e641e585e10de208821f1c48707a50f7e1d18f848147176c30d8024802f005c0514361802e0d82033c01700cd0cde00b83368053005c01441c3802e070a1dcc01708f50ece00b83b2876b005c1da4285802e0a12090c017024102ee00b80ba861f005c1874149802e05220b5c01702d5074600b81d08453005c1144365802e0d921afc01708a103de00b80f68567005c4124201802e326a0fec017185107ce00b89928377005c1f140f9802e03e20abc017103904f600b835e8273005c0ab4133802e1f1a098c0171f5d03f600b85488193005c69b40b7802e378a055c0171fc100d600b852e804b005c2dd4023802e0092010d0170e35005e00b838f03e6244a00bc0170772008200ec3bb0155005e2db85ad0266005c31c8249122d005e010801703ea247200bc0b7026603f4246802102721c2c2d68017003a008c2dc85890192106c20f84df049204c40dd83a703720e7c38f871b1226130c63a86f700690326010813d01fa1c2c05b85b3003a102c214807701920e9c176891281fb02dc2d680170832107407e858b122504ce1008021026607f424e8571122d07f610081fd122d080605b80210b5a005c2668e1b02660a841ef8418816f16fc01080b70fe207f6010813303fa07cc2e141fd840207f415945c39d1a23d42e18f011239170e2db85b30b5a16e445b887302ce27aa0f9c1f5004102de010891703e602da2dfc021027a00841858021026616dc2d685bf0c7917060598b5f0e6116fe2db85ad1ace15c431d43df8b161072067c129096900861ef802103e202da010c021019d16d60a1805b0e55165626b88ac8727183c649423787a2199a0d4c14306aa061a051c3e104e60b9411b870b079e028c69b81bd0725028e1e7870b07c209cc1d880a30351163e36e8ca4847b08f46dc447f877611fa063c3e1018d01de2b180768b17158c1a7455d870e16522a5c5630f75140e2b887c489f7175445844ad800231ba253c00118f112060008c6886af0f6c1ab4467837a119a23fc3d50c85031e18480c688b30eec27d445187ca1cb2160c38d058111361c384a688030f3c3ce43e387ca30c21e6c09105150dfe22d84c70f150d862c2847b0e3d0d7618c818d1ce90cbe2e883cc81570f6405587ec819f2114067884885670f3c15942d386f618a2010c02101fe0f7a010c1f1004107fe6dc86731b7d008606789231e0207b407f80cf03fe16d4186802083ff03fc0678877089a07fc45d889511f20afe06f8283897a080e5de8c0c819f22bc06741ff8402)) (q (ReplayFast.packedGroup 6 0x8ac0708a8116822e0c5c787ed05321ddc590876b0d5603ec0a9811081c313641e7842307ea0e041d180e106c60e5438c40e18a7e18b4248871306961a42063c1eb03de01640348b8b172e3c0457c83bf03d6253417c8a7d167a1fb400e87770eea2c743b587bf0c7a03ec1f880a502a60de418585b880d3195c0348ab3171e059c7808af080d301a45408b41051a2af2034cf0100d22b44548828d148d01a60b382f9147e2a7400e87ed152e1ddc1c6876b01f6054c10b4059929a27445188a25140a162478089ef05f200744fc8193143e28b421186ab18ea11b429f862500b2277c234862d0d9a03f202cc01d13f228b41c687ed0eee1e540bf8271051e081432686e5141e1c7c3608510802f07bc0f58059070e130c540817b14622e3c0638abd002e13641158afd17060be408987690eea203407080e300d22c84355846d0c5a0a42034c1eb150215ec0bd81ef146208ac5c181130ed21dd40ee81790eda1f6c26984d9079e158448d815b0616023c03483b50a7e052c012849104ee1c6461a82b10d2604d427784f1030614841ff82a2822703ec3ff815302262c82063c3bf05fe059c3138afd016609bc06340598c862e2c32b83cf172e16240dd83e50b4e16a461186330e3e052458e871901562dfc34985d509a6016429083cd16a5195e5cb86459e022ae40b38af88c8707bc516428d851a1cc21ebcb1d02b62dfa188cb7b0ffe2c62153c41b096903361eb837b06220a9c066464182f20a8a31ec5610ca518ee22f85588c73127c28c4527879e18cc2ea85268c6b3c8479a84351b1918be73c850b1df1187e25282e8822f158408b45118a421442237c6d508de0dde36a824e85930f9439482c906ed0d7e35186b306bd18764c080ad153503361de83d7019917267808ad4829b0c0c2e4412982520532305cf5d06bd044e35581128c0f3c045bb456d8ada1f0c15245eb884a08a22f3c4db1a75179649680b113b517861df89d4802f03c400b41cd839a0fe440140b38e6202cc62e459d816216721cac69d004903f607e8a0a847308e449d80b312b906f60de83948bbf207c41045bf8b6216fa1e0c1b907811656387859482971b440a5440b84e6102a093c0ff024d04ee1bd813a895f15fc25745d187ae0f6452442858d4e0a12231c4630e6916fe73180288007000c2df83b086d71eb4108836b03560d0418982b48b9f1c4463d45c79f9a173c156410d9b3e04346aa45c3883e1852093c003024e16fe312808a8b771c2c2b6874e80831c3402043ab8ba632aa0a8c3ab02a2383a2dcc211018303047bb450184ea3f4a01fc043007e140208ac583094604522dbcefb1dda10d46b8456b8e0a15ac38345b58b6a138c27281ab1ccd16d679381ab09ce39722d9c5a71d710ede2a983b68b5b1d34157407f900201fa2b5c5e301a10aae15885df055515465938c96876f154434783b68a9310fc2198d8283a70bb41d182cb0daa074a297c3cf0ada0a9438d862d006a132e32784ca86af0d5c0e143218aea0c82283c42508d1074e26c81d3070111a6248846c85170ee4234413d851604f2274ce5509d23bba24cc3bf127111fe0de8c7088f73b341a88f14805b17cc2e8802c880314fc3d443f78c6a18bc0124243892a090c24c436f9fa60a5423180d086af0e2c5e84321884a0ed20cbc4db0a3d063e0cb818e85a718cc35e42cd96ea2d641fd8b84831f063c011412b8aea04aa15fc19b059e18ac099429182661c020d9c1b304920c82115c3cf072d06ce0d982bf1e022e420d9c2bf1e022db419082bf03e2062425e848b1e02159c1a788af03660c0c5158b51163602bc60681ed0ede1dac23d875b0f2e1edc3e0811b07e201cc1bd8b3b059a0b4c1cd83cf0456004c55b819f032a03d4313829100450b4e1cb8f9f16fa18945f842bf857e2da415f8b6d057e122c190818906062b8c16981ed14ca22bc5868a17077e159c19c8381165e0c34009847f15522f9c1ab42d3857e122c5b4801f16d90afe29782d303120c0c1b78a2715e60afc53b436f89160c842b38a2717222bcc0b3840115690b4e0c483030a5e141c1698a2b15ee0afc53d42d387ee122c19088af03120c0c297856706720e04186801308fe2f9c1b7854913da2b0c54782d3159d15260d980df050627dc4ee835714050dbe1b789ce8a5f07c4190401f87a20e5c00f450783da0c821a5c4d902710a4623b829107f20814028432180c6062218ec79507760f5c1388ccf064106ce1df83bb13ed04ae05a83e907a206e4385839106961cbc746869d0d4e0034159894f001604ac18e867903650d2e1e8872f052603dc34e834a816b13641da80b506970acc3698722801f061c1a5800e892318cc31680248917122c1818188891b0e4c09c448b89163c045c9448b95ea06245c681ed14f2037c0f88a29050609245b541cb8786072a243c69309e104b6096902486af09c406f83d706f60d5c66544158d06105223fc47f016202bc4ee447f955202b450b440d881a3aa223dc3d914f5114e20e877c804f009c2da42a3804e0a8a007c027001d1076013872a8537009c14d4415804e204a1fbc3d907ae291208bc0af022d0dbe522816714790bce79b83d31e3d045e06f81170eaa1d5c3ba87b30f0a1e7a0c4c9b307ee26c44db8189136a159c1c0418992aa24cc4d889b7067226141ea8581082a) (ReplayFast.packedGroup 6 0xe6c2aa4059863205943ee40418186075a018c03100d22aac55e816b157100c6020803103d62a02020c01702d607ac53e80318082005c2b880a90062017c00b85710e1601642bc845b098e03c423f842701760c241b040598062017c02083d9002e07bc1e48a311642028c5a0805901b2077c3bb876b0ffe2e0c0a58b9681470f6417f870b06f60fc40b087c080b32c840f78a310e16016408c40318082005c2b880a9006101661ec87ff0ed21dd42e680588063055c02f8041002e0bfc0188b8f164200745a04031898e2e5c149814b171e2c845c187ff0abe056c269876d0fb600c4051813282af01040f78a3080bf017c02080170ae207bc1e4870b1462116c263858308fe055c06c80ed01de008c05d82a1092a18941fc841302f60f6417f81830a5a14cc57e8b8304e21ffc0ad876f0eda1dac3cb87db0f820a3c278832907e1060e1ec81df0eee05863b587ff0231055e263837f0b7e109c10b411982322e0a02fc04107b2005c2b881ef171e28c40ab8b4100be20343bb876b172e052c63a8b210ffe2e0a0abc2ff003a05ea02fc041002e15c402f80a998ea2e5a02fc0d903de01045c78a31002e2c8402f83870152052e1c38293057d03463b587a5038a14c418e40a98af60f645c184c70ffe157c0ad84d30ed21db43ba87db03ba05d414980a302660dcc11a8601004a3d1c0a540a38ae218ac22e871707f2121a02fcb970083017c00b81ef0792028c054816b01a216142b8870b08b6131c020847f01de02ec150853b0c56060c14540d18e16086c068811907b20bfc1f887c10ed61efc3ba81df0a5a0f5c0e440d181b201062c285710e16116c2638f8f08fe0b9c21380bb0a76070c1dc84db081e0102054c16b1459028e195805f802e07bc1e4805f014615c41e5871b1f3e1ad435281fd0c56162401286030e41028e00b821b05fe0f6400b83f10f7e1f043ba876b02c2090c3ff80a307b215c417f845b0b12131c0b58b7f01a203647c780a9073e16540e186310822124a068c775101a2bc459c827101a102a628185890ae23e3c173864f0766070c01a87150b29017e00b805f0796081202fc01700be028e2c480f10145017e00b805f015215c419b84c70a7606ea054c37907ca15c42638205073609d41b8811f02ae0a8202fc01702d60f6417f81ef07920fc43df879b0eea005c02f8b19158a15ec4068589098e09c40ee80d905ce05d47c7827504dd017e0f782ff07b20f241f886430f821dac3df879b0eea0d340db81b901b220340ef81db12162bc429b81d304e20c74163815902aa02a402f800e8373005c0f782ff07b20f241f886430f821dac3df8775037209dc0ee85790a5a15ec0e58311014a131c13a8f8f06920654327842884ef06e400b817504eb131c17383830b12116c1cf839b07ca15c41b683710d6e055c20683648373005c0f782ff07b20f241f886430f821dac3ff87c10ed61efc3cd87750b12131c7c782e703722bac18882710af61734137c58908b60f942b8870b08ce0ecc0dc82c9075a0c6c4f341b98ae20ecc0dc4243998628120b0c1611609086e0b5833482af18ac3188156842f02ec15042058ae2078e38d8f9f0bb606ea0e9c52d0af6072451241b98a060d7c30540c38b06030a0bdcb9718ea2c82061c0c30372116c263841f0485028e32a80a280d3119400bc01716e2002e00b800b03d6299a005c01716e6005c00580e116dd002e00b8aab05fe0ef40f78a1916de01a457283e900163d4c5988b67003a1fb4587877718ea078c3b5853d0ab63d140e482b302a61632034caab05fe0ef413884c300d22cc45b3801d0fda2c3c3bb8c750d5611b41c6876b0f2a156c31281c917be0a3a02cc30900b105e607780228223054c0d840838106008a014c40100523e7a07dc29b0dd503463ba827e816b0fa405a853d1e8a1c7c325834a817b13542b640598706263a005cc650dae002c1c385470a7a1944325814b004a1a9c05e8716802f07bc00b8059145e03445cc40e3834e1c02068cd9d03d60344195894d172a0bb41658a7f15f62cfc1d182f901662c7c60d835681670efc1bd83f10f7e1f043ba876b016503466ce81eb018e29fc5c68afb167e0be43f6801d0eee2c7c3b5863d01f602940a980c0818f130c5ca40b38ffe2e0407185ae80b328bc60b8abb02ce2bea00bc01700b2031c0598111168203445908b971836141a060c30b018103461e78b9709b208ac5c181910d261c6431680d10add04466ce81d309960814265817903a636741df81eb129a05ec57c8b1d05f2308c1f887c10ed618f407d80a502a60442102c3cf06f20cd4611830b0b860daa088c111030719240fe81c307720bd2088c4cb0b06044439040c184220e24060417b83d6253418f8335077e2be41eb82f90d8a03ea0bcc3cf054a18b40a4411384ea391a088c6df043612443eb40b3818e0efc0f5801700b225340888b41157a0bfc0b3862701fa2e5c0c08afd01660de41bd820501e209bc590808f06121aac236826d0dca0794175411180d2191207ec2ff0c51031e00b81ef1462031c0e98a2c81c705d40ee85370275031e0f78a2d00d30bb436a82cb050a0e6437e81e50e3101660cc8059065601a455e80c70dba109420083b4818f0cac5cb40698656059c5cb8afd045a157202cc1ef065628c200bc01703de07ac02c8069018e)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc0f480df1e022b2a0aac1f51651053e20c88c9082d048e0318994801f05640aa800e815326e4091814f015106d61c687ca829f0384419412383ee048c37382428247048c4c38957126a06ec1ea89bb048603f40b589a0824724d44ab82431376048c4d081671e0225a2077c211029d02a6054824281db002c60b40d1811e09ac2fc858904c608641988cbf01a212d407680ef03ae106a068c649038604e460d877106a502b60da83bb0159031e00580c6815b02b406840b9850202e40ce41498e160522141c70b138509ee2f8900a84af152c02687d0849f19b43308d9a846b158c3a740c9932e2d240ea8a1080431c6c7cf802105a502c605780b1019105e60f6817884272c441bd8b32823b139408e41e9964a27f40ea897e82f307ac0bc81e8838b010c7ff418f85b6105c02181b082f307b40f58231048501fe2f1807e82c73bec79a825f1b1505461298068829f0f1c18b86a1068505263868b9a827f0e6460f413b8ace149a063c0c7173104d617c8afa82533b2479682c51c55047e6ca8d6b058a355a078cabb0016255a064c0c9138a07b44ef40c993c2278c4ef88af13b2279419c81f513b624a41bd8303003a27747a9802913ae0c340ba81a7194e04ea060c11b1eb2071205fc4bd04f502e611c80ad143902461d780010681020e13a85831ec6067c7f1405185f60892020c00b172a002c5cc8051010a1f2c1e381ef0082002c3868589018e108c05c81f307460e9c1608577017e020c0b1880109be18ec0124083878e1f2c0f983a305820e9c05c85890e1a05241a28721010606c40488fc2817f0f1c3e581f3074636742c480bf02920a0c1a240bf83560c2c15a82968173306c16582ed03be070c1d18a8a810b07bc042812b002e0144020800b15f62c7c17c8b99172a0bb419581df05960b741cc83a5167e0a2c34983070559021600580848107162409c845f029d0146028808303de04aa042cd9d1731020e005824e80a3002c028824f002d01460d381ad035e01040058085083e2d5402880bf026a0abc0418f3301e202e42ed85dd0a0a109c06440bf8b0602e409f80bf084a109c01184dd0182147c3a880690ba61be430a4051801601040d781a7010a06b408f82af01063ccc0bc80510bba03c62d6876107322eac0544085883e084c00081a7035a06bc0f78583008202e40058fcd16aa095c0348427093e04d40428023037a0c5426e8f33080205441cd82ab0a3215dc28286850dee1aea064c0c900460abc1f18050818b127c2ac40c189ba3ccc0a8839b05590106047804081070e6c55340418182020c18581ef0256160c0788425018a0ec4263804107ee0314094849681e3002c5ca808303de131c062830b027e03c4095870f0762136c11a80b90d9e10040d38199031e0ad425840c1810607bc20f812a81070c2c06284c7018202e40b68163010605e409f424f871a2e52094cfe7025105261e383eb03860c5c1c68bb4823b10cc7c98786817b13542b3870b0afa048415280bd0ab2186c18783b9029217fc127409b813604741b3428b8ba61d82144c70f0e2200920adc0ff02b50a0e37a8720847b159c1da41bb930e0dec4bb412b825607d4005828303d62c7c5c68a2f14fe08f42cd8b3f06460a6400e86c117020be457d8723071e06ea141c1f5015109c63548727033508f600580c6825704ac0fa8b94825707d4005408183e2020411e40f7835e1c1a040c081025606cc13883d1084a03da13ac5cf0bd508f619989ba810308f41388275066607c409581b3010226f213fc22d07bd028e244901280d301a4051827f0c6a10c4794427f887a197213bc295164d09d60f8812b036609c4190883284e307c40f4426f85f225b20f1c38d062e2fea095c1f103d2078c60b81e30256090e03189bc83d3018c4dc41e383e2078c12181e907221142121c1e3163a035c4dc41e980c625da0f1c1e903c501f6215807c83c7078c11ec1f11065078e0f181f100c625a20f1c1f103c6018c4a141e380c60be40f1801d130d078e03183d10aea078c4de423588b6385210dc5972011085e1e081b2840b0c0c17f8952840317ec1b941fd86f6076a0ddc64b04021234380415b82b606ea0efc6d50e09076e1dd8c7e8227135420f872680530bb41d1811307321b54165802908021a9c38d40e98d2603a20ebc315004505e605c817882b703fc0ad41d586060a0a089c6cf0bcd02e605c8112827b150409e40218e1e00820e9c23d000903e607c83de837717944ff4047808e0b0c14488da808f3adc0238f08810302041654039807207e42298406831b3cf479084731ba101660c68058832b0e1c0ca81b08373303c544419d8472269a0c1cf19050e3b8a0bdc3831e39059600980f482c316741c28a3a82b702bc30e415789460ba2044c61304d9020e04480828297026c01140c38596306c1c680c305b904a606282ae823302bc0568a9481871abc0e140bb88f63a1a059c30d0e7101060ea859507ed005e0058b1f00162e545cc82f101860c240058b951732005c1788a7f15f602ec1ec870d001600745c682ed01660e6451785730081030e09484830dce05d43608459167d02ee2618b3e8153002c5cc4069814601a200ac01500220672051c0a30a9218d2051c42d087210ec6c3406986b6362a018c04d0831002e018800b018a18dc2b8849c80bf) (ReplayFast.packedGroup 6 0x202c75080ab1d39019e0208d65035a392401580091cd6015c74c816900ab1fac3a5807c80133a640208d6500123a540aa80550e8e3f1c073816280ab3a640208d6500123a540aa80551d36112c002806f1b5200bc82081091bfe019c72484e502c61f9c3f184bd02cd01be0aa846b021e41043a287910301002602a8e9b0082359474c848118ce175c06880f1000a3d44252806f1b5237fc25084a3067a142428b81370012062c3a384e101d73f1c29240d180aa111c74d405580823a6430480d11d2a01a40d08a930ffa3f140208d6501d601542528dfe8343182402080690bd20752068c0411aca3a6407184451d490106020844901a1039e27281de81a33a54020844f1d363a640d587831c91010674c848118ce039c00284a31d3e005c26284a51bfe010474a81351d36148c2fc850903d61854130824d1d1e0ba416280d10f1a3f1c2ae852509c613940548ea11c922b3437a81a10bbd07ae74c8c670902039c0028017098a010474a81351d36175475084e3093e148c11a84a51bfe128c74f824d0c1e3a3c17482c515d9010602184190576169c02040e79d32120463380d301ae3a540738e9a83d31a1437a816902c614242708405014e1ae20f1c4c9002d077e0cf8e4880171a140058fa283b7138c2ab8f9102c5002e00586bc8157186405541d7898e00a2062c4a1018907562518e9e82d7038c0aa8e9b00623a5206dca7103aa250453781f1139a05ac5318c0d0ed61f0453a8a7303ae0ce406180da82d729d4538816b14e5075e0ea8303128102fe1e180be83ab07d453740ab8bfa02aa0e0cf0113e106ee2b38b9a834f0efc18180be830310ac2604169885614a20b3c42b0805058e215852a803f110c00f41598882007a0aac435003d054621b801e826b10cc00f407580ea007a097c4bb003d04ae25f801e824710c400f4119885e007a07fc3fd003d03c621d801e81db148400f40e3887e007a06bc439003d02e611c80b881ab1c3414140d180ba09ea048c3a10121032e0f78080818722bc005408385120f9a018c5d70061019600b81f501963d4c0a680e1002e09240658f53029a030c04182f105da0e941cc85c700c9030e17683a70186161436a81af01aa077c16e853f0a9e13542a84083802e1b543098705034e11ba032c065002e032c17683a706ee030c2c286d501a21644041846f0952035a068c069051619fc33a8f371b1e10d479140cb802e0bb41d382311ea60ddc19c80c30b0a1b54386846f049212a40688235050a035c2c882b5083e12cc00f819f03ea069c0d281df0c120a2c0c580cb0b6e19cc779842d1e11032e18681510502032c07884bf01c603b2078ce5f1cba10d46b040cb819603c425f8f1502c6001479d8ecd064e1a52078c97b01da0b5478a40ed8ce612e475b8d931db20cbc79540cb819610ec21686731b11032e0028871064e08243c0897b05a20df40658ac901be2942071c43b085a357a06bc1a702a9034e216801e81a3005c23786d501c5033e3678196819b0334067865b0b4a365c0808ddc819f366472181011bbd033612786610cda39140808de0818f0bf455640b981722aba056c0ff023101a60348457003d021625c801e80cb107c00f400b801602b2031c4a31b350106032849f046a10a200bc01700c600a4005838f1729005e03180290082005c031802900162e645ca80f105fe021457d80c70846033431f8b7106c6033c0f181690b1a0092067c0630052002c0b38a2e819b018c014800b167e0ad404780cd019e31640f980d10385033e263845b0b12033a068c6cd0d421b9412986fe819b131c22d80d0818f018c0638028810b018c0768028802f018c014800b163e005c0f58a7f036e2e645ca81ef02563d4c1958afb026a2cfc2cd8ca7019a021407840c980c600a2056c0d7005102a61fd801e80530204054401f825e048c064801f005206ec091401f803e02b2014c029024607c456f80ad019100a6780815902462d740c080291336034c26681228303048c262812301a62d720accf01024607b453040358fa2109401a41238246002c5aa41558e02154438240c982aa056452e901b019105661248b5282ab07b45a940c98192265a097cb5703da2d5c0fa8b5714c2266c124802980522d3208cc92b016227d207fc119025d011e77782e3008e161c78440db94aa07f4526402987b203fc181833302b20efc60681d5017e1da43b580d901ba037c06d80c90eea1f0403181c10ace31d401488eb15c22c2c0fe8155045a102c2ae8aa50366060410386410fd1070656f8f0116b903260eb80c9038205620ebcf0116b507060f88b52819303fc0e08add01be03220ddc1ed03e207d412481591332297c5a580df03a902b60ac8029915e0ce40aa81ed03ea00a47808abf1486258418181fd003a1f040d9876b017a1ffc56c4029856e07d40f688af014e3e24014896f1496037c0ea84c5160d00a60fa81ed067205541bd81db0f821dac3ff8029127a264400e821d036500a619c815506f6076c3e0876b0ffe1efc3ba83db03ea07b405681bb003a037c01481b28377296c6998a3882b3283c5098a11115e27cc0ac89c903ea24bc1ec8303142a0ce40aa8f0106f6076c00e89e90f7e283406f87750053126c014415983da283a0aacb2902b2294c0aa881882b307b45944155965207c42328b2d02aa)) (q (ReplayFast.packedGroup 6 0x147c38084d10aa61a4c2ea802502f6093412381b102a60114011817308c6030c31280aa81930c0c13740ab93860c0c5bc8b03146e15840e381170eda036c3ed80a909e101160b680450aa208f40a680ab0192055405c8dba819302e46a240ab817236da02cc0170b0602ac2c9403f802e01dc6528199002e1354213858f0ac6016424f81490a3206fc0118131007e0e0c0d840978706002c04182010c29020e0058808810304f428c4029934600a44b880c3134900a64d189a5010624fc01480811262269c19c80651302062414c801d133a0bfc6998950810707b4014404d809a034c09a8efc809b3bb406b8ef080932f44041404789ee3fd201dc47d009a3b14302400b8016183c2ea85d30c22052400b8ea7173615fc25182410e4216ac213857f0946127c1708721028a164428c400b801604242e9803b11220fbc01dc1090bae174c30880470076005a023cf231dfe097c6c781551e6d00ee2eb81090016184401d8ee304be012201dc5d30bae1f542ea8ea70bb20424002800b0c22183c2de803b0202097c12380d1008e083427c8c05041e375414083270026073c73340478f02203c3be8f650ba6175c2ea8ea70bb20424002800b0c1e16f40238f271d8e0ca434b8b230b420d1c3f9819f1d09011e2e985d70faa175475386110c1e1fec166403b9dda3c0c01d83290f020b3440784e10b3100ee01d8047050e3bb2031cc210ee101267888f1502aa3602023c03b0416227c788403b8076014c0c184f91e060a1c7a1402f87321ec2016cd5b1c7e0554718400b8ba60984005802f012e011c01681070cd2018a016c047012e00bc005824b0ba6128c01682bd05723b72016c02f094a092c12e84a305d20124064810100590326064859f099a258a064c029098e2b9204bc049005e129400582610ba6184433a810a81170d640814049805e1294005824b04ba09842eb85d30c1e005c02484cd008e3b2c71782b9020e055c4b540498cea3622023c675001500be08880168017097413081090bae1844005802f1df5002e00b84cd0bb2097413085d70ba61754308860f012e002c777802d01923a9c2628b74805b184423284cf02220404232824b04ba098430884a5094600b4024813b0026011a016c1110b220444252824b04ba128c24f860f0c2205242bf810108ca09842ec85d303e2011c04580130032156414082e10a9a30840878009001635cc7608f0d005a39f2023c2e90bb2175c2e983ab029a002c0238dba82470c0c17c896a822304442e985d51d4d0446080861104ba09842eb860f012e043e18189be821735640aa8e3c8213005c2e985d51d4e175c308860f096e005c3ea808516e9040e36385f30436206a080c1f5002d03ee1f086b70f4e39d2078c1bf0045039e801844704d1034600287b90076360a055c32b015606ec00b40ab8dba0664200409f81522e2204cce7f1cf6035c73e4097805e3bbc77d81231ae5022605484ec80fb1c1c7b180310a9501e66e78d4b01c63742038c10b0206016a037c15501c6372a033c0a91b09016e6e38dd1026a373a020c57f102e027a015c1cd08ed002e2fc802b0082129400582e10d6e1dc400884a1093e128c17480671aa635e46b48d63058a016c0378af915e21be42858d7c80df2ecc5d88563099a15640d984d70a1635f437c82330ddd016e6a98d791ad20b14174860500b635bc07680a915e2167c571406782aa128c037815505c200442fc87710df2005c25184a50b3e1334470862f0365002e02084a50056002424f84a30016055403380710df6005c2a5859f04ae3842038c4a302aa01ba033c4a3094a019c037cc131dea196c77940678a1207e437c86fb002e167c0c58ef51de63be477b86170b9601ba005c58300ce002c6b78fa903160cfc00b40679af2354c5d98bb10b7608d412582e91ad20b1457d400b80ce35740d1800b1af6138c125805a80df17bc20a405b9af2016c6a9400b8baa1bec19d800b0d7a1a1c28f40679af2354c272824b00b70ba46b482c515da2bac37d8ea715dd015e272803b0b9607e402d81430a4a1f9c3f287e31fba0a6c0f08409102a057404b80990f9e06142388325065a072c1ee8646808300bc2eb804105c2004420c80558492005a020c02f002e01dc2be8eab031500be01780f101a635ba017cd7102aa3bb2015c5d30bf2051a005c6f910110026020802b04da00ac74980411aca002473580571d32002c7518e3706aa01540b4844708961f943f58e95000a3d940f0874b005e407c0d4818700f23a3c7248141021e04240388da91bfe01140a540559d3201046b28009001600ac0788155000a3a547d484a51b5237fc08082631f520b7c35b8fe307c6062c19f81d6801700ac0208d651d32098c0338e49001601540b5400b808200ac0448611089601046b280091cd6015c74c84471d2a00bc0ed807d1d421d1c7e3816303d213840054067808200ac004811080ab01046b28e990902319c0788155000a3a54242847d0a321ada015c0411aca002473580571d3206b4724802b0286015407180f102aa3a6c0028e951f5212946d48dff012e040412580fb03f63a3a02ac0091cd606b472480411aca00ac02b8e9900ce111c74a84e500aa058a033c0411aca06b4724802b001239ac02b8e991d361e0c74a8445000a019c71b807d0e8e3f1c0b184e70cde) (ReplayFast.packedGroup 6 0x15c253400b9a2e348409a8cf0800300140d7800f00121c141328001009d00260d2814b001e033c03280050222024c04681ab029e000c04381af019604ec08085090016097c12c824d0c1a0a24012845f009611fc2ac802304fa1294251804f01560dbc31183ed053e0aa41408491076e0c7c06483530012009c75e8e771dd6385c02e808a804f0df43d58fc900a60824728400f812606b40498101000a009c088808d0356053c04381a50196052c01784250046005c0074027804e032c080807316ea26fc591810f017e28ca027c111010e0234017849f01e21462017c111034a06ac0a5849f0379009e00281ab0126023404381af0196040418a8027005d00de28c883f173500be0a781a3035a008c0078211078e0d041d184a317562e6a013c087011a0c5401181bf035e06ac04880050222024c0a781a1019604040a581ad08c2156426d800f04220d1c2ed86b9084a1242007c01301ea053402f40058356024c046814f0342000c04381a5035e032c09d810100c200bc013800f006e013c18a81ad00460254002807314362d842af808f00da01c402d82450351023e1288211018e0132038c26505e201b408d8f590ca501b6052822f037100e61828164800b3c7c78a8e5f1d0e050c5348b33017605f411f80390009013e02782131e29013e0d082131e22396c2728b60806f024c0958027805e06ac049808d029e0404014809700c206ac0d08093000606940d78101004e3c447428f1f1e4626241a88ec7035a09147908671009900be032814b030e06ac049808d029e06845bc80650296061c007808f1385009e0078093011e052c05481871359003e04984650576023c0468061019604bc007825f04b20984126800503f200dc07f80a9009e0a0401782af00a61c941b3809b013a06a43be8781012a0b940b98fc700da389c72d81a5004e3a0a036c06d1c663b3472f832715820ae477d406d8a121492027c09301960184046808f08ca0aec097800f04be09641308037015200142848013053a074c02980eb0f0100de2328f11006e371c15780b0806f3c8c0028eed050e07e43928367013606a404a8e2902e6397401b8209034a1df40138e84801f024c0978465057601840b384b3001e013c14e81351c52034c03882450099013e049816708ca0aec097800f02f2032c03084b3009e3c8c069824500d9034e0308093025e3c8c2848ec70bda034c082825b1e2206ac0d28e5d0eba3a12069c25100db19c4776404f811e1194009828106ce02543928093025e023407f80a9026a036c71980dd01be013c76681fb0bda089c3c48fc90536014c002821102e6397c0a1806c809f3cdc12286711df5003e06580610126119415d812f02ce12cc047808d1e6a06340698f211c6a1c941b3801301fe02a404a817901b6003c7678245047e01340d48005009e05cc0fc877d1cc206940138e88801f037c06e8f3501263c841408003019614240fd800f000a014c3be8f65083a088c11381770be63a2428e8f40801f07ec790808d04aa084478b81731cc2069474487ef06a2003c50041678126119415d80610196052c0b88093025e023c232806101960d9c0b34171825e119423084b50136059e14e818d026a3c9432c8f228227052c0d08167033e05c427d8fe2810b06ac0344061829606ec0e381010c4a018408981cb0052107c1e98085035a01a40e689aa8397052c0c381ca839b02a42da82f28397018408981c70202032c0e5841f07a604ac5ba806900e628cc60680af0ede1d6c087811a839716cc20f8044822705040894061838e052c02a8077030e01820e3c0cb00ca052c0c38a37038e18940e5805516f1072e60684bd015e1dbc3db8077083e027c23b41c780ca052c0c381011385068626a81a08377042408a41ad8bf201120d4c013013a3d7a069cf491e5e034c79e4081809a3c1a00bc081002d068e7d0801680fb01f400b41a19ce2005a020c041002d00d601a8016829f053c00b4199846a005a0cbcf3f002d063e10e8016817b02f400b418787e6005a0c2c23d002d048609080168307088400b41819046005a0b6c1e7002d01de03b801682d7162c00b4169895e005a0b3c54b002d029e053801682c71f4400b415d91a6005a05bc0b7002d055e70d8016829715f400b41478afe005a0a0c563002d04f62c08016827707b400b4137899a005a096c4c5002d04562c980168223164400b410d8ad2005a085c567002d04262b2801681af035c77781511ae5035e07181351add03461d48fbe8157128c30f4097825602140144059869e005a022c00b0c29004617080111c2100fe20f8044805715843b587b3005500860398c37020e0432001c199002e040401f842500b204540228097000600845cd8591098a032c2c1815f00be02061e7883b1f3e1244342819680bf0a7c18681b91b7a36dc09a8dba8043066400b8059008a05242c8842501560e0c0bd822d1142017c04040038332005c02c8045012e05242c884c50202045401f82f101a200840018b9a80430bc4065829f01ea04b2001c3e100061d2413983cf00410346178801700b216442628101033210942c1814d000602ac1e7883b1f3e124434282768157016402281151735011600b80590b2213140808199022a12dc212803f019605e42c183870aba1b743a080cf089a063c21384a3093e))) (q (q (ReplayFast.packedGroup 6 0x3f0c14488a1032a011e0238056809305ac1c78055000a01f4089804b011900960ba819f0fd2068401e4007800e0bdc0c24007800e0154004838f150e006451b8b8907b2158404c80ab01521da43b7876d0eea1edc3ed847708ea189429a8539015e07740ba8b030c420124076803d000a109406780250c1e15ac182826c8093018c1c78f1309da13ac1f78153060a13a2003c05503c6013c5438019146e02ac3b4877501ae037c06e81e3009e06d41c683c707b201642a28055101a1fb406c8b4502d20c4c21085b1000e012404a869902ae024c7cb40df80b215142a181e3009e1d2420f8b450fda00f206bc05503c6013c00c80ab0ed21dd454383d901ae107c01e880d0fda03642058b4481af078c0278a87071e035c06ec41f0079035e0f1804f00aa006405587690eea0f6440680d902d2398c2d886bf17fd025e16b82d9012d005600a87a0801b069c0064017828e005a06ac20300190086010800c8173040405c40cf828e033a066c0cd001901d603a800c816302c400640ad820202b2060c0c100190146028800c81a7056c00640d18202085a064c1610019031e08081b8817f049c00640bd8476003205dc225001902d6080848a8167051c10a40af8f3e0032055cc0d0019029e5ce800c814b123c00640a1828e146a04ec1010d95026e06f800c813302bc0064097828e12d2009c1010025024608d800c80c3041c006405d82020c32014c3010019007e181800d820200a404880c3003e04ec00680db12e626bc26180651306062400e8205016a0182006c0910052066c02a822b001a063c1cb83990d5205ac1c7808100da0b3c26b860f007f07cc40386f2805304044e080cb020204ec4a28091003e26ac0c9897900aa00a449b81d11e0218944b581230b82256429780b7031200744c4401f8122042c02c8101007e02444e08f0112d6138402a802900be02a4053801f031203b425286b7094604a201fc1010122042c02a802900b202a4270805f071e030c065803f031203b478983ef1dde0174070815d12fa03a449d405d82020154009830d1b923c040ce403f828e040404880cb0276042c02c80c3030e0154014801f007e01744be893b131a06441bd869301fa05744ae40918276032c08089390202251c08080550052158404889c3137e130c032898b03121fb43bb876b03921cc4329815312b6029404c809712f5026608087ed0eea1efc27a81fd0d8213cc0644097828e0e3c1e3821107d608bc1a0876107463eda04ac211027d0246080849880fb050403e408f8892039a022c3bf008902360a082748037145400d4011888e0042045c38b01dd011e3438046810f050427f4081821609c202ec3d902022522022c3bb0bc2030c4e3401f828e042c3858121017a019478084cb005e00140c1801f1842005a01dc5c9168900e60808f01061a05340658013007235145f28dbb027a1c340f1808101c636dc6de803b008a062c0b1805c8107040425b8a0715a6048c52c8117131102060808013029a0c3401c80719b7605546a2406d871e1c1a031c38f031608dc383406182020c0c17c8964801f003c0948151023d017602a8010809f042c011401f8202007a026c5f900c5010e0a381968033010c0808b7916ea00a409e8065032e06cc5b1804d01da04ac78081810a8204f4032810101960e3c027860f03e6006414582a680333cdc33a8efb061a094c00c813e809f3cd438386610cda3ce46f58f36809b04f40cb84c30c263c041c7809308ae0ad4073404396ea2de409b80650366130c0148b35060604ec535857b003a1fb40bf8b130ef21cec0f180f316c603b4269850e8073024c02180710072013c0808005035e3f0c35b81a506a601740304039896e013401c404380e206ac040806d03c6010a040c4490087010c0968101000a06cc0388efb1f860694782850b0131010e03881ab000a01fc03680430832169c1ba407f828e001403884a31f861adc0d281af00ba0d4c3828721168501c6002852280db3bec7768efd0f06394a030c12b1311006e2a6801b1dbd017e085815e80bb06bc1b940538dda0f8473a835d00a603e2017c083005e20fa02dc0a91e25015e0a3855880830f64542403d820206ca00cc101003210a417085a70e7e01a404d803d0081014e37685fd0dd21a341b6404f80aa010c15d8e1108321ab407b401f861a053400f404b8096013c688815519d5013e071815119cd012e5e28bc1026a2ee201dc03b0061011611b8147093e028201cc08102323bba017c5f50089009e0858f9e8047051c08a401f81ae3bc478381551ae9003e76b8f4b058a38ea005c1110c7100260808096800b000409680010212052c08a4001810e02340498005005e008c00781af00121c1436c87070006032c0808001030a030c0098f7d01ea02ca000c001010e0234002802f004609e408080cb007206bc00780090e0a03440274001835e003c00487070356024c046814f0342000c08082b500020bc40a68265042201fa000c09300060ad40808001061a024c0808005001e06bc00487050db21c1c03284b7011a06ac0a78087034a04ec0398509094600bc24f804f094a008c06a82890a022a1c2ed80a5036e046c3ac87b50016007c01381591866314464484ad199a0d442d1401f803e346c61c8c571922171466940278e1204d460c8c5b187a) (ReplayFast.packedGroup 6 0x774030817507e20de40d88153002603b400a4013801600040098f0115d900562698088801b0044004812d0196002c0f180011442286c5198a3501da02a402f8f01027600bc4f889d31e52026c25184a50cc200b2001c0cb000204ec00189d30af6005a001c009025a032c001813b0016078c02f8011000200342bd80151e02181c00980ed00cd0036004812d00020032008c009025a032c0008073027600444e9800d801a29a2008c0730012078c2bd8017002a004478080ed0025005e00480cb096e000451a8051038100462bd8073001204b400080150c0e01cc2bd80151e02002409681e3001606bc15d800903c612dc008801307de016a00ac009025a12dc000801f017600345734009809e0022009c00b00022e1a004c005000202d40658a3317360154780801902762a0c00487690eea029c57f40098132002c0008c091709000e0008002800b107c00081ad000a032c00a811100aa005425184a50036012c0048013002e00040a4849f006d005e21280208013005425184a50036012c212805500121424000801d0032286c085870b1842005c0638aad00460f1401480250182353c08e8d4c803b005425184a50036012c00e8023004a353c3308d50804b01bc0a88dd6804735240378dc8803b109402a8001018e026400e802182161c2c6108016803b0004519401b8016028c1f180cc802b0154004800b0002008c085810d00320014034901300f20264519400b801601dc251816b001601dc00084d5035a01540a480150a12050424f8427033203440df839f028a04c40028b9b006a009c0598625018e00cc05080e317ed005624f8199037e039404e81a08017015400f800100163c0400a80cb14690056000800b02d600f47808607027601045428009077e02ac00887690ed601cc3ba87c10fda1fa41f88b4302ea0de40d8816f045a014c78e4011813202ac7ac8090801700f40b580090002007c065813b00162dd45198a8301aa026c57f400b800205ac004813b000e032c0a08023003e064c0e88625001629245348a4f13a617040558a410ed602dc3e081fd0105002e00085d1000e032c00f857b00162b9c588809b003a02f459980b7018d002e00080070196007c00580c7013202dc4fd801d140d002e2bd80010ba2001c065801f007202f405b809b0106007456340078196007c5428a351602026c06a8b76800728cc00680188003001c000800302d60e3c02a801b031e01f421280bf0c7e08a4310805c800701540b5838f0006006410f8397059e020430785f707321a2c01f4003803e00f402a80cb002605ac02180b1000601146dd807f1a8a038c0088dbc8007015402180cb016200e41c7805d000618fc10f839703ca091c1cc839d094a0bba001c13b01960e3c0cd8621146e2a1c05583d90ed21dd43f487ed02ea2d140bd8393026500060038055019600040f18059009e150400c801f01263e5c001805d012e0e3c04740038162013c31f801303fd000600380550196004c1c7800900c6000c058803b0056002c0008091009202a40028d488003032c00983ef0002351a005c00700aa00240658003016200ec0158063002600941c784a5001600841f7804480170e3c24f807500e614240058dc91b862fb45f7806f022201341238519002a36c46e683550205002e03a850900aa00240a881551bae371400582471bb601ec6d9402b80aa002406580030162018c009803b004a0e3c01e801f00622e24085870b018601240488073008e37245f6802b00dd01263ab876b0156288a023c0cb00e605440aa8dd717e600ae026802b0679011603f80711b6d00ee02a80cb00263c0401c801f00ba36e2001c055071e032c00c813b0186013c00f800300ca130c01c803d01a6032400e80ac8007007c00480cb017229b45578b65162a28742af8653014a1dac06c809b0f822ba425181fd166e000c13f80fa806303b40548dc8804b013c04f8dc680370e3c02a808d00f9002e6e78bf517e6002a00acda71a8605546d240078276032c00380e10846009400a883f00360e3c382860f0386022c1c780650ee210a41ba802b84ce06c200dc6130d11005600380e1004a108c032870d00aa006c00a806308523f0c035802b0c1e07cc09c83a705ce117c0888056805701a4025811101890056261806500aa078c309809308ae01b437b802b002a06c2015c1250109006e29f805900350096032870d00aa05040b58043071e0094015870500da3f0c24f83690362012c023402b80aa05ac01280f3071e019401e84c30c1e00c43808087027213441b186250a0a054c0b5838f0e021b0402a8009003200ec022801f13aa158404c80ab018200ac3b787e10f6e11dc23c81550a6a143201dc57b00761ddc3bc876b0e7602ac289817f141100ee05387ed007500c634f84fb038620fa012c38f09860194012803108aa1e8c7084025871e130c032806d072613f425587a30831001e02a8007045605ac5438019146e0e3c00483d90ac2026405587690ede1dd43ef875b0f6e00941fc84750a6a07740ba81c508323844649402587b208ac0128049007a1fb45a2816b071e08ac02480950c1e00f42bd80550012006402180af0e02021c360813309a2007c04884a30a1a1f5c0aa8bcc815f0e3c20286b706e502560b5838f00860504382806d0db60e4c24f86b70852)) (q (ReplayFast.packedGroup 2 0x4ec54140078022002409680050016078c000805f0276036c54280ed1e0200bc0068a4880070044004812d000a002c0f184b7000207640018b610c0e03b40038ae7005e00340b68018801b078c35b84a3094a003a001c3d90af600341df8003002200240f1856101561da43b6876b0eea1f6c3e080a7100a) (ReplayFast.packedGroup 0 0xa00f40008003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29147 : (runProg 6 (evenMask 217) (s29147,get4 s29147 0) p29147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h32 h56 h64 h76 h80 h84 h96 h99 h103 h108 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u56 (R u32 Z3273 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 Z3282 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 Z3284 32) 56) 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5131,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z6096,Z1733,Z1733⟩,⟨(R u113 Z2614 113),Z7085,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4187 u63 63),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1095,(R (R Z5306 u48 48) u63 63),Z1095,Z1095⟩,⟨Z1956,Z6402,Z1956,Z1956⟩,⟨(R u56 Z2863 56),Z7341,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z354,(R Z4618 u63 63),Z354,Z354⟩,⟨(R u56 Z1217 56),(R (R Z5585 u60 60) u63 63),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2184 u108 108),(R Z6604 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7663,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z532,Z4840,Z532,Z532⟩,⟨Z1443,(R (R Z5845 u48 48) u62 62),Z1443,Z1443⟩,⟨(R u109 Z2411 109),Z6831,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R Z5175 u60 60),Z954,Z954⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6156,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2720 113),Z7114,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4350 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1135,(R Z5468 u48 48),Z1135,Z1135⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6444,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2976,Z7509,Z2976,Z2976⟩⟩,⟨⟨Z382,(R (R Z4722 u60 60) u62 62),Z382,Z382⟩,⟨Z1309,(R (R Z5646 u48 48) u63 63),Z1309,Z1309⟩,⟨Z2244,Z6656,Z2244,Z2244⟩,⟨(R Z3258 u128 128),Z7742,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4871 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1488 93),Z5958,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2496 49),Z6905,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),(R Z5219 u60 60),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1841 u35 35),Z6218,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2785,Z7158,Z2785,Z2785⟩⟩,⟨⟨Z286,Z4434,Z286,Z286⟩,⟨Z1161,Z5514,Z1161,Z1161⟩,⟨(R (R Z2052 u39 39) u48 48),Z6480,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2999,(R Z7571 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4777,Z406,Z406⟩,⟨Z1354,(R (R Z5701 u48 48) u63 63),Z1354,Z1354⟩,⟨(R u109 Z2315 109),Z6704,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z7806,Z3351,Z3351⟩⟩,⟨⟨Z671,(R (R Z4902 u60 60) u63 63),Z671,Z671⟩,⟨(R u29 Z1505 29),(R Z6002 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z6980,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),(R Z5276 u63 63),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6284,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7266,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z314,(R Z4503 u60 60),Z314,Z314⟩,⟨Z1191,(R Z5550 u63 63),Z1191,Z1191⟩,⟨Z2136,Z6528,Z2136,Z2136⟩,⟨Z3038,Z7633,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z486 76),Z4816,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,(R Z5799 u60 60),Z1395,Z1395⟩,⟨(R u45 Z2338 45),Z6756,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3422⟩,⟨⟨(R u80 Z755 80),(R Z5099 u60 60),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z6052,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z7027,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z904 u20 20),(R Z5136 u62 62),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1737,Z6118,Z1737,Z1737⟩,⟨Z2628,Z7097,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z178 76),Z4218,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1111,Z5419,Z1111,Z1111⟩,⟨Z1963,Z6412,Z1963,Z1963⟩,⟨(R u113 Z2928 113),Z7371,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,(R Z4670 u63 63),Z360,Z360⟩,⟨(R u84 Z1233 84),(R Z5614 u60 60),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2189,Z6612,Z2189,Z2189⟩,⟨Z3105,(R Z7668 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z537 u12 12),(R Z4846 u60 60),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5852 u62 62) u63 63),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6843,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),(R Z5181 u62 62),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6186,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2759 u62 62),Z7129,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z255,Z4370,Z255,Z255⟩,⟨Z1141,Z5475,Z1141,Z1141⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6452,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2984,Z7523,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z387 80),Z4753,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1322,(R Z5667 u48 48),Z1322,Z1322⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z6668,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3263,(R Z7748 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z599 76),Z4883,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1492 93),Z5968,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z6947,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4038 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),(R Z5232 u60 60),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u99 Z1848 99),Z6246,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u103 Z2827 103),Z7203,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z292,(R Z4450 u48 48),Z292,Z292⟩,⟨Z1170,(R Z5519 u62 62),Z1170,Z1170⟩,⟨(R u103 Z2061 103),Z6488,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3023 u60 60),(R Z7590 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4783 u63 63),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R Z5758 u60 60),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6721,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R Z7818 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z694 u16 16),Z5063,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z6010,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),(R Z6994 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1039 84),(R Z5282 u60 60),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1936,Z6356,Z1936,Z1936⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7285,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4583 u62 62),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1197,(R Z5558 u63 63),Z1197,Z1197⟩,⟨Z2156,(R Z6544 u108 108),Z2156,Z2156⟩,⟨Z3046,Z7640,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z497 76),(R Z4821 u48 48),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1404,(R Z5804 u60 60),Z1404,Z1404⟩,⟨(R u109 Z2359 109),Z6806,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3451⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5105,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1594 93),Z6056,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z7041,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),(R Z5154 u60 60),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨(R u84 Z2670 84),Z7102,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4234 u48 48),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1118,(R Z5426 u48 48),Z1118,Z1118⟩,⟨Z1969,(R Z6424 u108 108),Z1969,Z1969⟩,⟨Z2942,Z7493,Z2942,Z2942⟩⟩,⟨⟨Z369,(R Z4687 u62 62),Z369,Z369⟩,⟨(R u29 Z1255 29),(R Z5622 u60 60),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,(R Z6630 u108 108),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7689,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),Z4861,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1470 29),(R (R Z5861 u60 60) u63 63),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2476 80),(R Z6863 u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3991,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z969 84),(R (R Z5186 u48 48) u63 63),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1831,Z6194,Z1831,Z1831⟩,⟨Z2777,Z7133,Z2777,Z2777⟩⟩,⟨⟨Z263,Z4383,Z263,Z263⟩,⟨Z1145,(R Z5489 u48 48),Z1145,Z1145⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6464,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2988,Z7542,Z2988,Z2988⟩⟩,⟨⟨Z392,Z4759,Z392,Z392⟩,⟨Z1329,(R Z5675 u48 48),Z1329,Z1329⟩,⟨(R u45 Z2300 45),Z6680,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,Z7760,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4889 u48 48),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1496 93),Z5982,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z6961,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩⟩,⟨⟨⟨Z87,(R Z4046 u63 63),Z87,Z87⟩,⟨(R u84 Z1027 84),(R Z5245 u62 62),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1856,Z6256,Z1856,Z1856⟩,⟨Z2831,Z7228,Z2831,Z2831⟩⟩,⟨⟨Z296,(R Z4466 u63 63),Z296,Z296⟩,⟨Z1175,(R Z5527 u48 48),Z1175,Z1175⟩,⟨Z2083,(R Z6506 u108 108),Z2083,Z2083⟩,⟨Z3029,Z7607,Z3029,Z3029⟩⟩,⟨⟨Z455,Z4804,Z455,Z455⟩,⟨Z1368,(R Z5778 u63 63),Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6727,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z7844,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z710 80),(R Z5068 u48 48),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1536 93),Z6018,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2532 49),Z7010,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4169 u48 48),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u29 Z1044 29),(R Z5295 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1941,Z6370,Z1941,Z1941⟩,⟨(R u56 Z2853 56),Z7318,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u103 Z336 103),Z4595,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1201,(R Z5572 u48 48),Z1201,Z1201⟩,⟨Z2161,Z6552,Z2161,Z2161⟩,⟨Z3050,Z7646,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z501 76),Z4829,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1409,(R (R Z5809 u48 48) u62 62),Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z6821,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5112 u60 60),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z6070,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u49 Z2588 49),Z7055,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z924 84),(R Z5160 u48 48),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1761 u97 97),Z6148,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2708 113),Z7108,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4247 u62 62),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,Z5444,Z1125,Z1125⟩,⟨Z1974,Z6432,Z1974,Z1974⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7505 u108 108),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4703 u48 48) u62 62),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1292 93),(R Z5638 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2232 99),(R Z6638 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3206 u128 128),Z7707,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4866 u62 62),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z5868 u48 48) u62 62) u63 63),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),Z6870,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,Z5212,Z988,Z988⟩,⟨Z1835,(R Z6208 u108 108),Z1835,Z1835⟩,⟨(R Z2781 u120 120),Z7150,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z276,(R Z4403 u48 48),Z276,Z276⟩,⟨Z1154,(R (R Z5500 u48 48) u60 60),Z1154,Z1154⟩,⟨(R u56 Z2042 56),Z6472,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2993,Z7553,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z396 80),(R Z4766 u62 62),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1348,(R Z5693 u48 48),Z1348,Z1348⟩,⟨(R u45 Z2306 45),Z6684,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,(R Z7799 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4895 u48 48) u60 60),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6974,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1031 84),(R Z5255 u60 60),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,⟨(R u56 Z2841 56),Z7238,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z300,Z4490,Z300,Z300⟩,⟨Z1181,Z5544,Z1181,Z1181⟩,⟨(R u109 Z2116 109),Z6514,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3033,(R Z7613 u108 108),Z3033,Z3033⟩⟩,⟨⟨Z476,(R Z4810 u60 60),Z476,Z476⟩,⟨Z1380,(R (R Z5786 u60 60) u62 62),Z1380,Z1380⟩,⟨(R u109 Z2328 109),Z6743,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3394⟩,⟨⟨Z724,Z5089,Z724,Z724⟩,⟨(R u32 (R u29 Z1556 29) 32),Z6030,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u113 Z2552 113),(R Z7017 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4179 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1082 93),(R Z5301 u62 62),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z6380,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7333,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4610 u60 60),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 (R u32 Z1210 32) 56),(R (R Z5578 u48 48) u60 60),(R u56 (R u32 Z1210 32) 56),(R u56 (R u32 Z1210 32) 56)⟩,⟨Z2179,Z6560,Z2179,Z2179⟩,⟨Z3087,Z7650,Z3087,Z3087⟩⟩,⟨⟨Z525,(R Z4835 u60 60),Z525,Z525⟩,⟨Z1413,(R (R Z5816 u62 62) u63 63),Z1413,Z1413⟩,⟨Z2382,Z6825,Z2382,Z2382⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5122 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7060,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5132,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z6106,Z1734,Z1734⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7087,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4202,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1102,(R (R Z5310 u60 60) u62 62),Z1102,Z1102⟩,⟨Z1957,Z6404,Z1957,Z1957⟩,⟨(R u49 Z2895 49),Z7345,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z356,(R Z4619 u63 63),Z356,Z356⟩,⟨(R u56 (R u32 Z1221 32) 56),(R (R Z5586 u62 62) u63 63),(R u56 (R u32 Z1221 32) 56),(R u56 (R u32 Z1221 32) 56)⟩,⟨(R Z2185 u108 108),Z6606,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3102 u108 108),Z7664,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z533 u12 12),Z4842,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5846 u48 48) u63 63),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6840,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z957 u20 20),(R Z5177 u63 63),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6178,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2731,Z7116,Z2731,Z2731⟩⟩,⟨⟨Z244,(R Z4351 u48 48),Z244,Z244⟩,⟨Z1136,(R Z5470 u60 60),Z1136,Z1136⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6449,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2978,Z7510,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4726 u60 60) u63 63),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1310,(R (R Z5650 u60 60) u62 62),Z1310,Z1310⟩,⟨(R (R Z2264 u12 12) u48 48),Z6658,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R Z3259 u128 128),Z7743,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4873 u60 60),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1489 93),Z5960,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),Z6920,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1020 84),Z5225,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1843 u35 35),Z6228,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2786 u120 120),Z7159,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z288,Z4435,Z288,Z288⟩,⟨Z1165,Z5515,Z1165,Z1165⟩,⟨(R u103 Z2057 103),Z6482,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7576,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4779 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z5706 u60 60) u63 63),Z1355,Z1355⟩,⟨(R u109 Z2316 109),Z6715,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,Z7809,Z3352,Z3352⟩⟩,⟨⟨Z688,(R (R Z4903 u62 62) u63 63),Z688,Z688⟩,⟨(R u29 Z1506 29),(R Z6004 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z6982,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1036 84),Z5278,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 Z1917 109),Z6288,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2846 56),Z7267,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z317,(R Z4506 u62 62),Z317,Z317⟩,⟨Z1193,Z5553,Z1193,Z1193⟩,⟨Z2150,Z6538,Z2150,Z2150⟩,⟨Z3042,Z7635,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z488 76),Z4817,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1400,(R Z5800 u62 62),Z1400,Z1400⟩,⟨(R u109 Z2356 109),Z6767,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3427⟩,⟨⟨(R u80 Z756 80),(R Z5100 u62 62),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1591 93),Z6053,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z7029,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z905 u20 20),Z5150,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1749,Z6120,Z1749,Z1749⟩,⟨(R (R Z2652 u20 20) u60 60),Z7099,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z179 84),Z4219,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,Z5422,Z1114,Z1114⟩,⟨Z1966,Z6418,Z1966,Z1966⟩,⟨(R u113 Z2933 113),Z7373,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z363,(R Z4673 u48 48),Z363,Z363⟩,⟨(R u84 Z1239 84),(R Z5616 u63 63),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2199,Z6614,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7669 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4847 u62 62),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u84 Z1454 84),(R (R Z5854 u48 48) u60 60),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6856 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,(R Z5182 u63 63),Z962,Z962⟩,⟨Z1818,Z6187,Z1818,Z1818⟩,⟨Z2768,(R Z7130 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z260,Z4374,Z260,Z260⟩,⟨Z1142,(R Z5476 u48 48),Z1142,Z1142⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6454,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2985,(R Z7539 u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z388 80),Z4755,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1323,(R Z5669 u60 60),Z1323,Z1323⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z6674,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3317,(R Z7749 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4886 u60 60),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1493 93),Z5974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z6951,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4039 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),Z5237,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u99 Z1850 99),Z6248,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2828,Z7207,Z2828,Z2828⟩⟩,⟨⟨Z293,(R Z4451 u48 48),Z293,Z293⟩,⟨Z1171,Z5522,Z1171,Z1171⟩,⟨(R u103 Z2063 103),Z6494,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z3024 u60 60) u63 63),Z7592,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,(R Z5759 u62 62),Z1359,Z1359⟩,⟨(R u109 Z2320 109),Z6723,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R Z7819 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z695 u16 16),Z5064,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),Z6012,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),Z6995,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4155,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1040 84),(R Z5283 u62 62),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,⟨(R u56 Z2850 56),Z7308,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4585 u63 63),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1198,(R Z5567 u48 48),Z1198,Z1198⟩,⟨Z2157,Z6546,Z2157,Z2157⟩,⟨Z3047,Z7641,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z498 76),(R Z4823 u60 60),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1406,(R Z5805 u62 62),Z1406,Z1406⟩,⟨(R u109 Z2360 109),(R Z6811 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5108,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1595 93),Z6060,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z7043,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z921 84),(R Z5155 u62 62),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1756,Z6132,Z1756,Z1756⟩,⟨(R u84 Z2674 84),Z7103,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4235 u48 48),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1119,Z5433,Z1119,Z1119⟩,⟨Z1971,Z6426,Z1971,Z1971⟩,⟨Z2946,Z7501,Z2946,Z2946⟩⟩,⟨⟨Z372,(R (R Z4698 u48 48) u60 60),Z372,Z372⟩,⟨(R u93 Z1281 93),(R Z5623 u62 62),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2215 u35 35),(R Z6632 u108 108),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3201,(R Z7690 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z545 76),Z4862,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1474 29),(R (R Z5862 u62 62) u63 63),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6864 u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z970 84),(R (R Z5190 u60 60) u62 62),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1832,Z6196,Z1832,Z1832⟩,⟨Z2778,(R Z7145 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z267,Z4387,Z267,Z267⟩,⟨Z1146,(R Z5494 u48 48),Z1146,Z1146⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6466 u108 108),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2989,Z7543,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z393 80),Z4762,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1330,(R Z5677 u60 60),Z1330,Z1330⟩,⟨(R u45 Z2302 45),Z6681,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3323,Z7761,Z3323,Z3323⟩⟩,⟨⟨Z618,(R Z4891 u60 60),Z618,Z618⟩,⟨(R u93 Z1497 93),Z5984,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R Z6964 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591⟩⟩,⟨⟨⟨Z88,(R Z4047 u63 63),Z88,Z88⟩,⟨(R u84 Z1028 84),Z5248,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1857,Z6262,Z1857,Z1857⟩,⟨(R u103 Z2832 103),Z7230,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z297,Z4474,Z297,Z297⟩,⟨Z1177,(R Z5529 u60 60),Z1177,Z1177⟩,⟨(R u45 Z2084 45),(R Z6508 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3030,Z7608,Z3030,Z3030⟩⟩,⟨⟨Z459,Z4806,Z459,Z459⟩,⟨Z1369,(R (R Z5780 u48 48) u60 60),Z1369,Z1369⟩,⟨(R u109 Z2324 109),Z6736,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,Z7846,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z713 80),(R Z5070 u60 60),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1553,Z6020,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z7011,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R Z4170 u48 48),Z141,Z141⟩,⟨(R u93 Z1070 93),(R Z5296 u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6372,Z1943,Z1943⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7320,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u103 Z341 103),Z4599,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u32 Z1203 32),(R Z5574 u60 60),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2170,Z6554,Z2170,Z2170⟩,⟨Z3051,Z7647,Z3051,Z3051⟩⟩,⟨⟨Z510,Z4831,Z510,Z510⟩,⟨Z1410,(R (R Z5810 u48 48) u63 63),Z1410,Z1410⟩,⟨(R u109 Z2364 109),(R Z6822 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3458⟩,⟨⟨(R u80 Z818 80),Z5117,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6074 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z7056,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z5162 u60 60),Z927,Z927⟩,⟨(R Z1762 u97 97),Z6150,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2713 113),Z7110,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,Z5445,Z1132,Z1132⟩,⟨Z1975,Z6434,Z1975,Z1975⟩,⟨(R (R Z2972 u60 60) u62 62),Z7506,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4705 u48 48) u63 63),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1293 93),(R Z5642 u63 63),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2233 99),(R Z6640 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z3207 u128 128),Z7708,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z557,(R Z4867 u63 63),Z557,Z557⟩,⟨(R u93 Z1485 93),(R (R (R Z5872 u60 60) u62 62) u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),Z6874,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),Z5213,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1836,Z6210,Z1836,Z1836⟩,⟨(R Z2782 u120 120),(R Z7152 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z277,(R Z4410 u60 60),Z277,Z277⟩,⟨Z1155,(R (R Z5501 u48 48) u62 62),Z1155,Z1155⟩,⟨Z2043,Z6474,Z2043,Z2043⟩,⟨Z2994,Z7559,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z397 80),(R Z4767 u63 63),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1349,(R Z5697 u63 63),Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z6690,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3333,(R Z7801 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4896 u48 48) u62 62),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5992,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6975 u108 108),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4134,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1032 84),Z5270,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6272,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7240,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z302,(R Z4494 u48 48),Z302,Z302⟩,⟨Z1182,(R Z5546 u48 48),Z1182,Z1182⟩,⟨(R u109 Z2121 109),Z6516,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3034,(R Z7614 u108 108),Z3034,Z3034⟩⟩,⟨⟨Z478,(R Z4811 u62 62),Z478,Z478⟩,⟨Z1381,(R (R Z5787 u60 60) u63 63),Z1381,Z1381⟩,⟨Z2329,Z6744,Z2329,Z2329⟩,Z3395⟩,⟨⟨(R Z745 u16 16),Z5090,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z6034,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z7020 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4182 u62 62),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),(R Z5302 u63 63),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z6382,Z1950,Z1950⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7335,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4611 u60 60),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 Z1211 56),(R (R Z5579 u48 48) u62 62),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2180,Z6562,Z2180,Z2180⟩,⟨Z3093,(R Z7660 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z528,(R Z4836 u62 62),Z528,Z528⟩,⟨(R u32 Z1414 32),(R Z5838 u48 48),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2395 45),Z6826,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5124 u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6082,Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z7062,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R Z5133 u48 48),Z883,Z883⟩,⟨Z1735,Z6108,Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z7095,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4206,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1107,(R (R Z5311 u60 60) u63 63),Z1107,Z1107⟩,⟨Z1961,Z6408,Z1961,Z1961⟩,⟨(R u113 Z2921 113),Z7354,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z357,(R Z4655 u48 48),Z357,Z357⟩,⟨(R u84 Z1228 84),(R Z5593 u48 48),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2186 u108 108),Z6608,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7665,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z534 u12 12),Z4843,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u84 Z1448 84),(R (R Z5850 u60 60) u62 62),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2420 109),(R Z6841 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3496⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3881,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z958 u20 20),(R Z5178 u48 48),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6182,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2734,Z7118,Z2734,Z2734⟩⟩,⟨⟨Z247,(R Z4358 u60 60),Z247,Z247⟩,⟨Z1137,(R Z5472 u63 63),Z1137,Z1137⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6450,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2979,Z7514,Z2979,Z2979⟩⟩,⟨⟨Z385,(R (R Z4730 u62 62) u63 63),Z385,Z385⟩,⟨Z1315,Z5663,Z1315,Z1315⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),Z6660,(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,⟨(R Z3260 u128 128),Z7744,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4874 u62 62),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1490 93),Z5962,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z6922,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z5229,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1845 99),Z6242,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2787,Z7163,Z2787,Z2787⟩⟩,⟨⟨Z289,Z4442,Z289,Z289⟩,⟨Z1167,(R Z5516 u48 48),Z1167,Z1167⟩,⟨(R u103 Z2058 103),Z6484,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z3021 u60 60) u63 63),Z7580,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4781 u60 60),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z5707 u62 62) u63 63),Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z6719,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,Z7810,Z3353,Z3353⟩⟩,⟨⟨(R Z692 u16 16),Z5058,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),Z6006,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),(R Z6985 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4143,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1037 84),Z5279,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u56 Z2847 56),Z7268,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z321,(R Z4510 u63 63),Z321,Z321⟩,⟨Z1195,(R Z5554 u48 48),Z1195,Z1195⟩,⟨Z2151,Z6540,Z2151,Z2151⟩,⟨Z3043,(R Z7636 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z489 76),Z4819,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1401,(R Z5801 u63 63),Z1401,Z1401⟩,⟨(R u109 Z2357 109),Z6794,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3428⟩,⟨⟨(R u80 Z759 80),(R Z5101 u63 63),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1592 93),Z6054,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z7037,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z906 u20 20),Z5151,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1750,Z6122,Z1750,Z1750⟩,⟨(R u84 Z2663 84),(R Z7100 u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4226,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1116,Z5424,Z1116,Z1116⟩,⟨Z1967,Z6420,Z1967,Z1967⟩,⟨(R u113 Z2934 113),Z7390,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,(R Z4675 u48 48),Z365,Z365⟩,⟨(R (R Z1251 u96 96) u120 120),Z5619,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2210 u35 35),Z6616,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7671 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4848 u63 63),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1455 76),(R (R Z5855 u48 48) u62 62),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2424 109),Z6857,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z967 84),(R (R Z5184 u48 48) u60 60),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1829,Z6188,Z1829,Z1829⟩,⟨Z2769,Z7131,Z2769,Z2769⟩⟩,⟨⟨Z261,Z4381,Z261,Z261⟩,⟨Z1143,(R Z5478 u60 60),Z1143,Z1143⟩,⟨(R u103 Z2019 103),Z6456,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2986,Z7540,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z390 80),Z4756,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1324,(R Z5671 u63 63),Z1324,Z1324⟩,⟨(R u45 Z2297 45),Z6676,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R Z7750 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4887 u62 62),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1494 93),Z5978,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z6952 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z5240,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u99 Z1851 99),Z6252,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u103 Z2829 103),Z7219,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z294,(R Z4458 u60 60),Z294,Z294⟩,⟨Z1172,Z5523,Z1172,Z1172⟩,⟨(R u103 Z2065 103),Z6496,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3026,(R Z7605 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z446 65),Z4800,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R Z5760 u63 63),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z6724 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,(R Z7825 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z696,Z5066,Z696,Z696⟩,⟨(R u93 Z1534 93),Z6014,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),Z6999,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1041 84),(R Z5284 u63 63),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1939,Z6362,Z1939,Z1939⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7309,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4587 u63 63),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1199,(R Z5569 u60 60),Z1199,Z1199⟩,⟨Z2158,Z6548,Z2158,Z2158⟩,⟨Z3048,Z7644,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z499 76),(R Z4824 u62 62),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1407,(R Z5806 u63 63),Z1407,Z1407⟩,⟨(R u109 Z2361 109),Z6818,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5109,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1604 u96 96),Z6062,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2579 49),Z7045,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3853,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z922 84),(R Z5156 u63 63),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1759 u97 97),Z6138,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2675 u120 120),Z7104,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z194,(R Z4242 u60 60),Z194,Z194⟩,⟨Z1121,Z5434,Z1121,Z1121⟩,⟨Z1972,Z6428,Z1972,Z1972⟩,⟨(R (R Z2967 u60 60) u62 62),Z7502,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4699 u48 48) u60 60),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1286 93),(R Z5624 u63 63),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u99 Z2229 99),(R Z6634 u108 108),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3202,(R Z7705 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z546 76),(R Z4863 u48 48),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z5866 u48 48) u60 60) u62 62),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),(R Z6865 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3995,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z971 84),(R (R Z5191 u60 60) u63 63),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1833,Z6202,Z1833,Z1833⟩,⟨Z2779,Z7146,Z2779,Z2779⟩⟩,⟨⟨Z268,Z4394,Z268,Z268⟩,⟨Z1147,(R Z5496 u60 60),Z1147,Z1147⟩,⟨(R u103 Z2027 103),(R Z6468 u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2990,Z7544,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z394 80),(R Z4763 u48 48),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1343,(R Z5678 u62 62),Z1343,Z1343⟩,⟨(R u45 Z2303 45),Z6682,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3325,(R Z7797 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4892 u62 62),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z5986,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z6971,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4122,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1029 84),Z5251,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1860,(R Z6266 u108 108),Z1860,Z1860⟩,⟨(R u103 Z2833 103),(R Z7231 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z298,Z4479,Z298,Z298⟩,⟨Z1179,(R Z5530 u62 62),Z1179,Z1179⟩,⟨(R u109 Z2110 109),Z6510,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3031,Z7609,Z3031,Z3031⟩⟩,⟨⟨Z465,Z4807,Z465,Z465⟩,⟨Z1370,(R (R Z5781 u48 48) u62 62),Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z6737,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3392⟩,⟨⟨Z714,(R Z5071 u62 62),Z714,Z714⟩,⟨(R u32 (R u29 Z1554 29) 32),Z6022,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2550 113),Z7013,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩⟩,⟨⟨⟨Z148,(R Z4171 u48 48),Z148,Z148⟩,⟨(R u93 Z1076 93),(R Z5297 u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,(R Z6374 u108 108),Z1946,Z1946⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7324,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4602 u48 48),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 Z1205 56),(R Z5575 u62 62),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2171,Z6556,Z2171,Z2171⟩,⟨Z3080,Z7648,Z3080,Z3080⟩⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨Z1411,(R (R Z5814 u60 60) u62 62),Z1411,Z1411⟩,⟨(R u109 Z2365 109),Z6823,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5118,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6076 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z7057,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z5164 u63 63),Z934,Z934⟩,⟨(R Z1763 u97 97),Z6152,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2714 113),(R Z7111 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R Z5449 u48 48),Z1133,Z1133⟩,⟨Z1976,Z6436,Z1976,Z1976⟩,⟨Z2973,Z7507,Z2973,Z2973⟩⟩,⟨⟨Z380,(R (R Z4706 u48 48) u63 63),Z380,Z380⟩,⟨Z1304,(R (R Z5644 u48 48) u60 60),Z1304,Z1304⟩,⟨(R u99 Z2235 99),(R Z6648 u108 108),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3208 u128 128),Z7725,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z564,Z4869,Z564,Z564⟩,⟨(R u93 Z1486 93),Z5935,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),Z6876,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z5216,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z6212,Z1837,Z1837⟩,⟨(R Z2783 u120 120),(R Z7153 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z281,(R Z4415 u62 62),Z281,Z281⟩,⟨Z1158,(R (R Z5502 u48 48) u63 63),Z1158,Z1158⟩,⟨(R u56 Z2046 56),Z6476,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2996,Z7567,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z399 80),Z4774,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1351,(R (R Z5699 u48 48) u60 60),Z1351,Z1351⟩,⟨(R u109 Z2313 109),Z6694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z7803,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4897 u48 48) u63 63),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5998,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨Z2522,Z6976,Z2522,Z2522⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4135,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1033 84),(R Z5274 u60 60),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1905 109),Z6274,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2843 56),Z7249,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z305,(R Z4495 u48 48),Z305,Z305⟩,⟨Z1184,(R Z5548 u60 60),Z1184,Z1184⟩,⟨(R u109 Z2122 109),Z6520,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3035,Z7623,Z3035,Z3035⟩⟩,⟨⟨(R Z481 u12 12),(R Z4812 u63 63),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1383,(R (R Z5788 u62 62) u63 63),Z1383,Z1383⟩,⟨(R u45 Z2334 45),Z6752,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3413⟩,⟨⟨(R Z747 u16 16),Z5096,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z6046,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z7022,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4183 u62 62),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1088 93),(R (R Z5304 u48 48) u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1951,Z6386,Z1951,Z1951⟩,⟨(R u56 Z2859 56),(R Z7336 u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z347,(R Z4614 u62 62),Z347,Z347⟩,⟨(R u32 Z1215 32),(R (R Z5580 u48 48) u63 63),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2182,Z6564,Z2182,Z2182⟩,⟨(R (R Z3099 u108 108) u128 128),Z7661,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z529,(R Z4837 u63 63),Z529,Z529⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5842 u63 63),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2409 109),Z6827,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5128,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,Z6084,Z1725,Z1725⟩,⟨(R u113 Z2612 113),Z7064,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z900,(R Z5135 u60 60),Z900,Z900⟩,⟨Z1736,Z6114,Z1736,Z1736⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7096,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4214,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1108,(R (R Z5312 u62 62) u63 63),Z1108,Z1108⟩,⟨Z1962,Z6410,Z1962,Z1962⟩,⟨(R u113 Z2927 113),(R Z7370 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,(R Z4662 u60 60),Z359,Z359⟩,⟨Z1230,Z5608,Z1230,Z1230⟩,⟨(R Z2188 u108 108),Z6610,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7667 u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4844 u48 48),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1449 76),(R (R Z5851 u60 60) u63 63),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2421 109),Z6842,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨(R Z959 u20 20),(R Z5180 u60 60),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6184,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u56 Z2750 56),Z7120,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z251,(R Z4362 u62 62),Z251,Z251⟩,⟨Z1140,Z5474,Z1140,Z1140⟩,⟨(R u103 Z2013 103),Z6451,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2983,Z7520,Z2983,Z2983⟩⟩,⟨⟨Z386,(R (R Z4731 u62 62) u63 63),Z386,Z386⟩,⟨Z1321,Z5665,Z1321,Z1321⟩,⟨(R (R Z2266 u12 12) u60 60),Z6664,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3261 u128 128),Z7745,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4875 u63 63),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1491 93),Z5966,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R Z6925 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),(R Z5230 u48 48),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1847 99),Z6244,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7165,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z290,Z4446,Z290,Z290⟩,⟨Z1169,(R Z5518 u60 60),Z1169,Z1169⟩,⟨(R u103 Z2060 103),Z6486,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z3022 u60 60) u63 63),Z7589,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4782 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R Z5756 u48 48),Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z6720,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3355,Z7813,Z3355,Z3355⟩⟩,⟨⟨(R Z693 u16 16),Z5060,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z6008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z6993,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4150,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1038 84),(R Z5280 u48 48),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1928,Z6354,Z1928,Z1928⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7269,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z322 u39 39),Z4554,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1196,(R Z5556 u60 60),Z1196,Z1196⟩,⟨Z2152,(R Z6542 u108 108),Z2152,Z2152⟩,⟨Z3044,Z7639,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z496 76),Z4820,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1403,(R Z5802 u48 48),Z1403,Z1403⟩,⟨(R u109 Z2358 109),Z6798,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3430⟩,⟨⟨Z776,Z5103,Z776,Z776⟩,⟨(R u93 Z1593 93),Z6055,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z7040,Z2575,Z2575⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),(R Z5152 u48 48),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1751,Z6124,Z1751,Z1751⟩,⟨(R u84 Z2669 84),Z7101,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4230,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1117,Z5425,Z1117,Z1117⟩,⟨Z1968,(R Z6422 u108 108),Z1968,Z1968⟩,⟨(R u113 Z2939 113),Z7489,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,(R Z4686 u62 62),Z366,Z366⟩,⟨Z1254,(R Z5620 u48 48),Z1254,Z1254⟩,⟨(R Z2211 u35 35),Z6618,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7680,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),Z4859,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5856 u48 48) u63 63),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u80 Z2470 80),Z6858,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z968 84),(R (R Z5185 u48 48) u62 62),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1830,Z6192,Z1830,Z1830⟩,⟨Z2770,Z7132,Z2770,Z2770⟩⟩,⟨⟨Z262,Z4382,Z262,Z262⟩,⟨Z1144,(R Z5480 u63 63),Z1144,Z1144⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6462,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2987,Z7541,Z2987,Z2987⟩⟩,⟨⟨Z391,Z4758,Z391,Z391⟩,⟨Z1327,Z5674,Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z6678,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z7754,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4888 u63 63),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1495 93),Z5980,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z6959,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4043 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1026 84),(R Z5244 u60 60),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u99 Z1854 99),Z6254,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u103 Z2830 103),Z7227,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z295,(R Z4462 u62 62),Z295,Z295⟩,⟨Z1173,Z5526,Z1173,Z1173⟩,⟨(R Z2082 u120 120),Z6502,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3028,Z7606,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z447 65),Z4803,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R Z5772 u62 62),Z1362,Z1362⟩,⟨(R u109 Z2322 109),Z6725,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z708 80),Z5067,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),Z6016,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R Z7009 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4166,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1042,(R Z5293 u48 48),Z1042,Z1042⟩,⟨Z1940,Z6364,Z1940,Z1940⟩,⟨(R u56 Z2852 56),Z7312,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4594,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1200,(R Z5570 u62 62),Z1200,Z1200⟩,⟨Z2159,Z6550,Z2159,Z2159⟩,⟨Z3049,(R Z7645 u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z500 76),Z4828,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1408,(R (R Z5808 u48 48) u60 60),Z1408,Z1408⟩,⟨(R u109 Z2362 109),Z6819,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5110 u48 48),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6064,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u49 Z2586 49),Z7054,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z923 84),Z5159,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1760 u97 97),Z6146,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2682 49),Z7107,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4246 u62 62),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1124,(R Z5438 u48 48),Z1124,Z1124⟩,⟨Z1973,Z6430,Z1973,Z1973⟩,⟨(R (R Z2968 u60 60) u62 62),Z7504,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4702 u48 48) u62 62),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1287 93),(R Z5633 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u99 Z2230 99),(R Z6636 u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3205 u128 128),Z7706,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4865 u60 60),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1483 29),(R (R (R Z5867 u48 48) u60 60) u63 63),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2491 49),Z6869,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R (R Z5192 u62 62) u63 63),Z979,Z979⟩,⟨Z1834,Z6204,Z1834,Z1834⟩,⟨Z2780,Z7148,Z2780,Z2780⟩⟩,⟨⟨Z270,(R Z4402 u48 48),Z270,Z270⟩,⟨Z1148,(R Z5498 u63 63),Z1148,Z1148⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨Z2991,(R Z7547 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z395,(R Z4765 u60 60),Z395,Z395⟩,⟨Z1347,(R Z5679 u63 63),Z1347,Z1347⟩,⟨(R u45 Z2304 45),Z6683,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3326,(R Z7798 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4893 u63 63),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5988,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z6972,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4123,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1030 84),(R Z5253 u48 48),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1870 u108 108),(R Z6268 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2835 u120 120),Z7235,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z299,Z4486,Z299,Z299⟩,⟨Z1180,(R Z5531 u63 63),Z1180,Z1180⟩,⟨(R u109 Z2115 109),Z6512,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3032,(R Z7612 u108 108),Z3032,Z3032⟩⟩,⟨⟨Z466,(R Z4808 u48 48),Z466,Z466⟩,⟨Z1374,(R (R Z5782 u48 48) u63 63),Z1374,Z1374⟩,⟨(R u109 Z2326 109),(R Z6741 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3393⟩,⟨⟨Z722,Z5088,Z722,Z722⟩,⟨(R u32 (R u29 Z1555 29) 32),Z6024,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2551 113),(R Z7016 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4178 u60 60),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1077 93),(R Z5300 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z6378,Z1947,Z1947⟩,⟨(R u56 Z2856 56),Z7332,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4603 u48 48),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u32 Z1209 32),(R Z5576 u63 63),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2172,Z6558,Z2172,Z2172⟩,⟨Z3082,Z7649,Z3082,Z3082⟩⟩,⟨⟨Z524,(R Z4833 u48 48),Z524,Z524⟩,⟨Z1412,(R (R Z5815 u60 60) u63 63),Z1412,Z1412⟩,⟨Z2381,Z6824,Z2381,Z2381⟩,Z3462⟩,⟨⟨(R (R u80 Z827 80) u96 96),Z5121,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6078,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z7058,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R Z5173 u48 48),Z936,Z936⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6154,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2719 113),Z7112,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1134,Z5466,Z1134,Z1134⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6440,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2975,Z7508,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4707 u48 48) u63 63),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1307,(R (R Z5645 u48 48) u62 62),Z1307,Z1307⟩,⟨(R Z2238 u108 108),Z6654,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3209,(R Z7741 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4870,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1487 93),Z5954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2495 49),Z6890,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),(R Z5217 u48 48),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1838,Z6214,Z1838,Z1838⟩,⟨(R Z2784 u120 120),(R Z7154 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z285,Z4422,Z285,Z285⟩,⟨Z1160,Z5511,Z1160,Z1160⟩,⟨(R u56 Z2049 56),Z6478,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2997,Z7570,Z2997,Z2997⟩⟩,⟨⟨Z402,Z4775,Z402,Z402⟩,⟨Z1353,(R (R Z5700 u48 48) u62 62),Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z6696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z7804,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4901 u60 60) u62 62),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z6000,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u49 Z2523 49),Z6977,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1034 84),(R Z5275 u62 62),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6278,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2844 56),(R Z7265 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z308,(R Z4502 u60 60),Z308,Z308⟩,⟨Z1186,(R Z5549 u62 62),Z1186,Z1186⟩,⟨(R Z2133 u97 97),Z6524,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3037,Z7625,Z3037,Z3037⟩⟩,⟨⟨(R Z483 u12 12),Z4814,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1394,(R Z5797 u48 48),Z1394,Z1394⟩,⟨(R u45 Z2336 45),Z6754,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3417⟩,⟨⟨(R Z748 u16 16),(R Z5097 u48 48),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z6050,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z7023,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4186 u63 63),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1091,(R (R Z5305 u48 48) u62 62),Z1091,Z1091⟩,⟨Z1953,Z6394,Z1953,Z1953⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7337,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z353,(R Z4615 u62 62),Z353,Z353⟩,⟨(R u56 (R u32 Z1216 32) 56),(R (R Z5584 u60 60) u62 62),(R u56 (R u32 Z1216 32) 56),(R u56 (R u32 Z1216 32) 56)⟩,⟨(R Z2183 u108 108),(R Z6602 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3100 u128 128),Z7662,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z531,Z4839,Z531,Z531⟩,⟨(R u76 Z1442 76),(R (R Z5844 u48 48) u60 60),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6829,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5129,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,Z6086,Z1730,Z1730⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7083,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29147 ok29147)
