import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 1008889887736987672) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523358271) (lf 9371864833728054919240) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 8707601867903835865096) (lf 8523604055) (lf 8523604055))) (node (node (lf 40134926016521) (lf 3227975) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 100066161770526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 137997836746760) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 10201096216) (lf 87420906365063) (lf 87420906365063)) (node (lf 131953073684624) (lf 14362001448) (lf 131953073684624) (lf 131953073684624)) (node (lf 62128917192721) (lf 1107970730551590934) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307900154029) (lf 135251071254566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 83572547584016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 11677958190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1130534361507938372) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 1107986671322398776) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 121506572181645) (lf 963856087935942684) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 963882478765523020) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 891787498379329544) (lf 6510288977) (lf 6510288977))) (node (node (lf 900799099506311300) (lf 3539287) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154485291) (lf 131951999451166) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 10403020812) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 8560172037099036901396) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 109964249595944) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 15570526312) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 135253084520516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421443301523) (lf 100065222246416) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953443865) (lf 139650057355316) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441666201) (lf 138004682096720) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089087) (lf 9003056051943247773766) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 13221568645) (lf 13221568645)) (node (lf 999886538786652302) (lf 1008892084880932892) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 123159664394326) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3228009) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 963870381587218472) (lf 11611234445) (lf 11611234445)) (node (lf 59928820162573) (lf 10403037198) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 6789140491931134230550) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 1597504) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 954857687324721196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1044925283906158628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 135255903092846) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900690) (lf 9664692240) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 8855446061760190873654) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 1099009161364930670) (lf 1810635) (lf 1810635)) (lf 7584096321))) (node (node (node (lf 4764917767) (lf 3473723) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 10469998620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 698136016694919176) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 8707691942095406694412) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328850567594852366) (lf 1008916274136809512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681615) (lf 972862741596012564) (lf 16040681615) (lf 16040681615)) (node (lf 16040943787) (lf 101166076067876) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1008901980485582894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 1130522266074546232) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415221) (lf 8560262117887677497380) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10330573028832560988168) (lf 7379508360984463310872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575901) (lf 1008922871206674496) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 675614716265152520) (lf 8389402717) (lf 8389402717)) (lf 3260681)))) (node (node (node (node (lf 155659) (lf 3408153) (lf 155659) (lf 155659)) (node (lf 221203) (lf 139648178307096) (lf 221203) (lf 221203)) (node (lf 4228243487) (lf 8855401035659521736776) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 8707610875103090622472) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 1008893184392560670) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 1130531058946473992) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 118757188632596) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745239183) (lf 963856087935901724) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 123153624596520) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755344) (lf 16845668388) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1080994218402152652) (lf 118759604551736) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 30238247673875) (lf 8264843985735028801552) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 1008905279020466228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 138001997496390) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365750) (lf 1044942872669454404) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873420) (lf 774704906136551452) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 131955086458956) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 972852292208951304) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 11543085096) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 882790748511567884) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911047) (lf 90170020102166) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250851336) (lf 1597480) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93089501971846011145191444) (lf 918828887084367916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 15973179502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718383) (lf 129755660517446) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985504407) (lf 7822320286348798918672) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717040857240) (lf 1008906378532094006) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622395033) (lf 1130531064315183192) (lf 123709622395033) (lf 123709622395033)) (node (lf 1148555360443547838) (lf 1099005860212703312) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 7822320292945868685340) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 91268860657676) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3195245) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218149) (lf 109955995140136) (lf 15906218149) (lf 15906218149)) (node (lf 112713566560397) (lf 882790748645785614) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 9076536757075279380502) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 1080976073842098252) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1008900882853265452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 1130511269750145062) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507124990184) (lf 8707610890496253411364) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 131953610063926) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 6789032397843495747592) (lf 1827019) (lf 1827019)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 810742502000967812) (lf 1008893184392364062) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 698140414741495816) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 101164599672846) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1144024264971190312) (lf 12819226791) (lf 12819226791)) (node (lf 122059348295822) (lf 1071941933398343700) (lf 122059348295822) (lf 122059348295822)) (node (lf 68726792478797) (lf 118758262374436) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339658901) (lf 1335420) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 7896107279136445759534) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 1071957876786708536) (lf 119311441649815) (lf 119311441649815)) (node (lf 134705544077493) (lf 8707691956389057855526) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119307280507029) (lf 954846689523925016) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107765) (lf 1144031961552699456) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 101164197019656) (lf 6241820701) (lf 6241820701)) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 1269899) (lf 7526983236581629083676) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 13422788680) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 8560117987306438590472) (lf 17114587351) (lf 17114587351))) (node (node (lf 110510650499207) (lf 3293521) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 7896125284738862252062) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 1130537656016338952) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 135249863294996) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 900806791724818462) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 1144046255204073512) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 16845832248) (lf 14430150867) (lf 14430150867)) (node (lf 1067481769849749676) (lf 134152767569976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447000599) (lf 79169132494864) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 1130531063107223622) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9372058511608756486326) (lf 8560262135479863541828) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 2483134469) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 810733699129049116) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115943860034904130) (lf 117661971955796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1107960283043332104) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 900818886352863272) (lf 59926403964965) (lf 59926403964965)) (node (lf 5167996939) (lf 972862741059141644) (lf 5167996939) (lf 5167996939)) (node (lf 15503777959) (lf 108861718052886) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 819750800632234030) (lf 9731956873) (lf 9731956873)) (node (lf 99517816152213) (lf 11543248940) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 16510050422) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 15838576720) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782161559) (lf 8265060158517142978576) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416630936) (lf 7896107283534492270646) (lf 12416630936) (lf 12416630936)) (node (lf 1008925627905540248) (lf 1130537661385048152) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523849825) (lf 9003074085033454960744) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 116558702215196) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 139653010145376) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892547) (lf 9395896332) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 123151745286184) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 1130531059349127182) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110461640) (lf 828744800177422358) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801155093) (lf 112161125793868) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 139649520484396) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254295) (lf 1130531060959739942) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 8560118002699601379364) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 819738698689347608) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 13422362688) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 81372987424776) (lf 2056403) (lf 2056403)) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 747682759421771784) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 6125057700878335901710) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 112158508154920) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770662473870) (lf 10403102742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722466349) (lf 134151425392676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136316053) (lf 17046683715) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 8265060175009817395246) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130512371275055172) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 9003056034351061729318) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094446217) (lf 109961363914776) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 1144037459110920256) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 118756383326216) (lf 15101305045) (lf 15101305045)) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1335431) (lf 1335431)) (node (lf 10478164998020038606868) (lf 810733698323644444) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325151) (lf 954875279510765644) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 7969876220142187741192) (lf 17114587295) (lf 17114587295))) (node (node (lf 110511187370117) (lf 3359063) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 116558836432926) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125705) (lf 698139315498287116) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 828743700665794580) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 1144003926154002462) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 783720897457799212) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 16845946950) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735787) (lf 118760409858116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 1143993478645350416) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772715033) (lf 1008905280899776564) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441764553) (lf 138003205521488) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056435) (lf 1044943972181082182) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 4630814725) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 7527091322972686172188) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 9371954912317672259668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 9003056017858387312648) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059428) (lf 100059853537320) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663115) (lf 1098963530625744908) (lf 1663115) (lf 1663115)) (node (lf 57731139051561) (lf 129752439291926) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 109962706092076) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 828752495148040219) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194665) (lf 135254426697816) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171532423) (lf 8855446040869469945872) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 8265060179407863906358) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 1130537662458789992) (lf 1007711) (lf 1007711)) (lf 8523620417))) (node (node (node (lf 1543626759) (lf 3277113) (lf 1543626759) (lf 1543626759)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 1144046255204171888) (lf 14430052551) (lf 14430052551)) (node (lf 1925283) (lf 7969732107153134878732) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 3228021) (lf 95118293082253) (lf 95118293082253)) (node (lf 61027123585063) (lf 139646432968744) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854107422429315212) (lf 10403086356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 8560172038198548529174) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 14362001475) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 8264961095818015064110) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 1130537658029604902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 7969876235535350530084) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 10200875032) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 1080976068271767616) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 8559955857719852957704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 9371729702649489375262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 882790748243132424) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 82473304375316) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448974183116652550) (lf 734172511369134104) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174669969) (lf 116556554731560) (lf 16174669969) (lf 16174669969)) (node (lf 62128917192781) (lf 137998776270870) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630434348) (lf 11140726822) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 6641530511650192507012) (lf 6641512492847125954576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 123156980039726) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 1044942876092203076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 8560181064089500958776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828746454143238280) (lf 116558433779736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 17046683712) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (lf 3490067))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 1269787) (lf 9371954879332323426328) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 7896161336625625464904) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 9002749773083725561864) (lf 6376054815) (lf 6376054815))) (node (node (lf 40134926082057) (lf 3260743) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 819742001921966110) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 972862740790706184) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 107762072190996) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 89620399226904) (lf 9731956871) (lf 9731956871)) (node (lf 16107552912) (lf 117656066375720) (lf 16107552912) (lf 16107552912)) (node (lf 12396716473473078755400) (lf 11006148635) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 107764488110136) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309060) (lf 5829873768000938803216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 100067638165556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1098986071620747332) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323383) (lf 8707908139066776682552) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 10469310492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 123158993305676) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 7969885227341442498568) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803497552822404) (lf 3178841) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468587) (lf 10604216350) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 9396248588) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 891794095449096212) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 112155286634531) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 810742499248603180) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 16846225512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194287) (lf 13288210502) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615582834835) (lf 954842291477413904) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511025036863824265240) (lf 900819985864589366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622493385) (lf 138005084799056) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523800687) (lf 9076897071433748742214) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 10000375941) (lf 10000375941)) (node (lf 999903581552459926) (lf 10469507100) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 131955757547606) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 82472767504396) (lf 1892581) (lf 1892581))) (node (node (lf 81000833945388945089052676) (lf 3260777) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218155) (lf 1080963973643681832) (lf 15906218155) (lf 15906218155)) (node (lf 59928551661581) (lf 738675560569667598) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 7231862349700968775702) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 13087244352) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 117659287601196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1071946881670430756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 135256305746036) (lf 16175194349) (lf 16175194349))) (node (node (lf 7896026202252887867526) (lf 139647641436176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 123157516910646) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1108016360619688046) (lf 2056413) (lf 2056413)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 139648446742556) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 1130481580922486792) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 82472901722126) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3277175) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1080973869248479272) (lf 11745452199) (lf 11745452199)) (node (lf 14966907023) (lf 1130522263658627092) (lf 14966907023) (lf 14966907023)) (node (lf 9224444023324234301610) (lf 107763145932836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 16107462768) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 11677466670) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 1044936279022436408) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329169461) (lf 8707908128071660404772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560971784) (lf 98966247473176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8389140541) (lf 14227767360) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 8559964864919107715080) (lf 6510321693) (lf 6510321693)) (lf 3293449)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 711654505716105244) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 9002758780282980319240) (lf 17114603743) (lf 17114603743))) (node (node (lf 79791760605869320014209030) (lf 3178833) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 10603724830) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 1130533257969762312) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 127553281785876) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 1144037459110920232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078722576) (lf 11141341222) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1080994218402152620) (lf 127555697705016) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47830433718291) (lf 6715326490739862650896) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653868811560468630) (lf 12080119860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 972886381565771846) (lf 53332287332377) (lf 53332287332377)) (node (lf 1144050111280234678) (lf 1062957271447371844) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 783712101364776988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1080976069077368908) (lf 1728707) (lf 1728707)) (node (lf 15101313244) (lf 1044909887320621064) (lf 15101313244) (lf 15101313244))) (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 95661806960680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 1130511268005314572) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911015) (lf 91269531746326) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250834952) (lf 963864884028997667) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93091568025198314593337380) (lf 954857684640202796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 16846274670) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 134153707094086) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171548823) (lf 7896107262643771342864) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416630964) (lf 12214337590) (lf 12416630964) (lf 12416630964)) (node (lf 1008925627905638600) (lf 1071975468972752984) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1148555359906676926) (lf 1099008059235991632) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 109961632350236) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 1080987064193646688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 101164465455116) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 3244397) (lf 112709673787531) (lf 112709673787531)) (node (lf 12684992653) (lf 112155286831144) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629957) (lf 1130511268139532302) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388489) (lf 6789149499130388987926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190509587) (lf 13691543628) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 9371954890327439704108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 137999850012710) (lf 48934106587159) (lf 48934106587159)) (node (lf 1990771) (lf 9002758795676143108132) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 711652306692849688) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 12214829110) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 630578719991365640) (lf 2056415) (lf 2056415)) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682631049378) (lf 1080950779504033822) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 10402988040) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 107761669537806) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745419407) (lf 954875276826345512) (lf 11745419407) (lf 11745419407)) (node (lf 130855441318030) (lf 1098963531162615828) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792478765) (lf 127554355527716) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525703317) (lf 1015875) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091751) (lf 8265042160611307880494) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1130534360702631992) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615636) (lf 9002839861568947552294) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715094462601) (lf 1008889885857677336) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 1080987063388209216) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 107761266884616) (lf 8389369933) (lf 8389369933)) (lf 3293453)))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1335429) (lf 1335429)) (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 8707691939896383438856) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833158153) (lf 8265060166213724373022) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 1107970729612066824) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 6789140490831622602772) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 1015848) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 13154607172) (lf 16309199059) (lf 16309199059)) (node (lf 1080994217999302828) (lf 135252279214136) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 30238650327059) (lf 900799095143464976) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 116560312827956) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438467608) (lf 1130533262130511942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024123) (lf 8707836088069808390212) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 4630618117) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 7379508363183486566428) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926090784102505085681668) (lf 8855446078252865290324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 8560262102494514708488) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 954862082686615592) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679563) (lf 1044920335097200652) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266164902) (lf 10066984982) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940489) (lf 954862087988478004) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 94566322012204) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 16509788278) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946257) (lf 16375513168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 112159850332176) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416614552) (lf 109963377180726) (lf 12416614552) (lf 12416614552)) (node (lf 778333) (lf 1130538760896692312) (lf 778333) (lf 778333)) (node (lf 8523849793) (lf 9076897090125446414440) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 1543577607) (lf 1543577607)) (node (lf 1368227) (lf 954848891231698972) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1144037459111149664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892515) (lf 129751768203276) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 131948912050216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 1130533258372415502) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108541542600) (lf 7969822184643240591382) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190509573) (lf 963886874261880867) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1130533259983028262) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662547) (lf 8707691955289546227748) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346057) (lf 900803493189976088) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 109959484866624) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 7231790284410349322248) (lf 1728667) (lf 1728667)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3195205) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 7895990176750040891422) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 6789140487533087719438) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 1144026463994478632) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 738675561106538518) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 135250937036836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 17047249022) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 112161863598126) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 138001863278660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705476960436) (lf 882806687403638840) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 119307280490633) (lf 112160387203096) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 16107044928) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 127552476479496) (lf 15101305037) (lf 15101305037)) (lf 3408145)))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606860) (lf 819740897712603164) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 9371900864724097204300) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 8560172030501967134728) (lf 1843297) (lf 1843297))) (node (node (lf 110511187435657) (lf 3408215) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920724715757726105608) (lf 117658348077086) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595147913) (lf 1130484879725854732) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 9002839851673342902292) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 94560953106467) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 7527055302971760164908) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1269840) (lf 1744981) (lf 1744981)) (node (lf 16175194347) (lf 127556503011396) (lf 16175194347) (lf 16175194347))) (node (node (lf 84022336846697872777953286) (lf 7379508356586416799760) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953542185) (lf 9371954894725486215220) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764505) (lf 127553751547984) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056427) (lf 1098987168514834502) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 105014031999119) (lf 100066027552796) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 131955623329876) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 8781713103371979554824) (lf 942187) (lf 942187))) (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 900819985864507432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 1130537656284774412) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 130851950936086) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82814444134824463330082835) (lf 524323) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 8265060173910305767468) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 828752501791981604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 129757942218856) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 123154966773776) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1108013062084804712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389533793))) (node (node (node (lf 2617368583) (lf 3359035) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 1008892086760243228) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 17046683772) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 7231952416195958210572) (lf 1990851) (lf 1990851))) (node (node (lf 112710479126669) (lf 3277173) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 918844280247222312) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 1130504671472320532) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449976939) (lf 1044917583902015510) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 1144031961552699427) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 9371765740242601426990) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1130538757541249062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 8560172045895129923620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846101) (lf 94568200896536) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 13690830912) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 8707529810309797806088) (lf 1810525) (lf 1810525)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 7379517371482252951582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 6051207677487115059220) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 810737553325326360) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174653585) (lf 1144030862041055272) (lf 16174653585) (lf 16174653585)) (node (lf 53331750395921) (lf 972862741730230294) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824881924623227781164) (lf 118758396592166) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7822122132367603810436) (lf 6715299469142098378768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 1008901982364893230) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1130531062973005892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 9076689898154307928120) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 972861642219094152) (lf 117657945423896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 7822338331533634011208) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 6125057697579801018376) (lf 14832738461) (lf 14832738461)) (lf 3178773))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 237595) (lf 131951596797976) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 8265096218100487585864) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 6789149491433807593480) (lf 8523603999) (lf 8523603999))) (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 918821190502973470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1130522262853320712) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 108861583835156) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 810737553593761820) (lf 96217938927759) (lf 96217938927759)) (node (lf 16107536528) (lf 1080987063388209192) (lf 16107536528) (lf 16107536528)) (node (lf 12396644407632368042000) (lf 11007123492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057823917) (lf 108863999754296) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 6641530507245635469328) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 954862082686713908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1130537660042870852) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 9002902928456405270596) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 990878240020267148) (lf 85770228793372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 1008918475039309900) (lf 1614019) (lf 1614019)) (node (lf 123709958095064) (lf 8560181037701221892104) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803498022609030) (lf 3277145) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234443) (lf 139648580960286) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258756) (lf 1130494775330652172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257831) (lf 1044916484390387732) (lf 15638257831) (lf 15638257831))) (node (node (lf 1224988445433233416) (lf 112163272884264) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 100067101294636) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 15838961772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718443) (lf 118760544075846) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 9664200720) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710483300376) (lf 918834384642506806) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709622493337) (lf 138005219033168) (lf 123709622493337) (lf 123709622493337)) (node (lf 1148555360443678942) (lf 1044953867785797712) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552459918) (lf 85770228989980) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 14362312790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 6051207673089068548108) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992677) (lf 12214255656) (lf 12684992677) (lf 12684992677)) (node (lf 100344827885064449117683724) (lf 1130494775464869902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960348811304) (lf 8560027923010472411158) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161207443) (lf 963880277192015939) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 963864886579478572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 828753601303609382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194345) (lf 6789149506826970382372) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551489900678) (lf 702645109048705048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 1008906380411404342) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130538762373087342) (lf 1810587) (lf 1810587)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 819741997224230942) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 698139315229851656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 6051207674188580175886) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452175) (lf 13422362664) (lf 11745452175) (lf 11745452175)) (node (lf 16040648847) (lf 1044920335634071572) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 1144009971319963694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 1130531062167699512) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101522781798452) (lf 9003056033251550101540) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 84122774184073) (lf 7379517368183718068248) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 116556554731584) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 90169080578056) (lf 6241820749) (lf 6241820749)) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 6420178592157042720796) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 123158724870216) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 7305739390291907379208) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869320014209028) (lf 3211601) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 7896107270340352737310) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 1130534357481406472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 129752305074196) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 16107044904) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461164236816) (lf 16845684774) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8855504637150434525356) (lf 129754720993336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650343447) (lf 7526983229984559317008) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 7822320306140008218676) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 1130522267014070342) (lf 53332287234073) (lf 53332287234073)) (node (lf 1112522164304265398) (lf 1098986069003206724) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 8264925057125391384604) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 13691224140) (lf 1613893) (lf 1613893)) (node (lf 15101313240) (lf 1062924286098538504) (lf 15101313240) (lf 15101313240))) (node (node (lf 5033287691) (lf 3539291) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 819754091852234792) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 1130512367516958732) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781959) (lf 101165136543766) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 11544059948) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 1008900880973955116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 16375832692) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 135253218738246) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 8265042144118633463824) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717040857240) (lf 1144014369366474806) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905638552) (lf 1130534362850115672) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9408965512754617893054) (lf 8707908156658962727000) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 8265060165114212745244) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 9372026976508780085344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 107761535320076) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3309933) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906218125) (lf 116553870213160) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 972862741193359374) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 7231871356900223533078) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004497941) (lf 13690830915) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 1130522264866586662) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 7231952429390097743908) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 86871619387416) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 918844280247222336) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 78074452492296) (lf 1826971) (lf 1826971)) (lf 3260675))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 1026915284114751620) (lf 10603528222) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 16845438984) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 9530114062) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1080976068271767592) (lf 16040452263) (lf 16040452263)) (node (lf 130856783528078) (lf 1130537656821645332) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930637) (lf 129753378816036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 1597564) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 109962840309806) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 1130537659237564472) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615604) (lf 9076689888258703278118) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119307280507017) (lf 10201071640) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 15033172032) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 108860778528776) (lf 6241755165) (lf 6241755165)) (lf 3162383)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 10478020865789331144716) (lf 86871887822876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 7896161338824648720460) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 9076626821371245559816) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999397) (lf 112160789856286) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 1130538755527983112) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 9002749779680795328532) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 963857187447529502) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 17046683688) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 16845930564) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 1008885487810969616) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558569) (lf 117659824472116) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210304249880) (lf 1130534361642156102) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1040507) (lf 9003074065242245660740) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 8264952078723155656732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 8707836055084459556872) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 1008905279020367912) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1130531059214909452) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 118757322850326) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 12080930868) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 1144008871808335916) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 16846340214) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 16509747280) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 116557896908816) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 7822338321638029361206) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1130533264412213352) (lf 761931) (lf 761931)) (lf 8523751521))) (node (node (node (lf 2617319431) (lf 3178809) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 16107143280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 135249326424076) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3178869) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 524328) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1098963530759962638) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957033582792) (lf 9002839852772854530070) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 46732801187861) (lf 14228414548) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 819750793988456494) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1071947981182058534) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 8781478931584518651940) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846103) (lf 963853888912687128) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 954875276826345536) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 7305577260705321746440) (lf 2056395) (lf 2056395)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 3227973) (lf 13355901063) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 8264925058224903012382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 828747552714588168) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 8560027918612425900046) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750411) (lf 3383707) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468561) (lf 1080980466318344232) (lf 11745468561) (lf 11745468561)) (node (lf 62127843418185) (lf 828744803063103510) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630988) (lf 101166210285606) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117108525670533) (lf 5756068777307456864272) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 116559910174766) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 972885282054144068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8707746009480191049784) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 8265096191712208519192) (lf 119309428007061) (lf 119309428007061)) (node (lf 12684992669) (lf 131949717749824) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 129751499767816) (lf 15101304989) (lf 15101304989)) (lf 3440913)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 85766202261532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 8265105227498765598796) (lf 565315) (lf 565315)) (node (lf 53332690018385) (lf 8707745983091911983112) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 684626317392527492) (lf 3424599) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 123155906297886) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107668906181) (lf 1130485979237498892) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 7305793440084505690132) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 109962102112296) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 8264925065921484406828) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 2056272) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 7822230214356251344912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 131953475846196) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509769) (lf 138004279394384) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566573) (lf 1107994367903793222) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 10000343173) (lf 10000343173)) (node (lf 122606218043535) (lf 918820090991345692) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907840344261) (lf 14228095060) (lf 125907840344261) (lf 125907840344261)) (node (lf 876611) (lf 9003074032256896827400) (lf 876611) (lf 876611))) (node (node (lf 42333143965709) (lf 3178857) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 918834384642424872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 1107970729880502284) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 135249997512726) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 1335360) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 112161729380396) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 828752499644497956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194641) (lf 135255500439656) (lf 7584194641) (lf 7584194641))) (node (node (lf 6715326495144419672198) (lf 9371954874934276915216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 918834387863830582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (lf 8389533761))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 9371954881531346681884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 698134917183275016) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 828739302619283468) (lf 1990819) (lf 1990819))) (node (node (lf 112711552868493) (lf 3309941) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142112669538808283150) (lf 954873077803057192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681671) (lf 882790749048438804) (lf 16040681671) (lf 16040681671)) (node (lf 7315742763) (lf 8707908120375079010326) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190675) (lf 15033720928) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 918829986595995694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 1130511270958104632) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 7969885242734605287460) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846089) (lf 95667712540696) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 112158508154944) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 82472499068936) (lf 6510321749) (lf 6510321749)) (lf 3211529))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 22541666230281) (lf 22541666230281)) (node (lf 819750800901554310) (lf 7527091324072197799966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 891797947497889800) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 675621313334919188) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 900803493190197272) (lf 96216999387275) (lf 96216999387275)) (node (lf 11678351504) (lf 1008923970718318632) (lf 11678351504) (lf 11678351504)) (node (lf 62127843418129) (lf 1044920335768289302) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 127554489745446) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230220957885309074) (lf 7822104113566684741648) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322663) (lf 9371954891426951331886) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1130533261996294212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 1044936275599687736) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878684850667668) (lf 8855446045267516456984) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592303) (lf 8855355999663247949896) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 6789140484234552836104) (lf 6510338135) (lf 6510338135)) (lf 3227925))))) (node (node (node (node (node (lf 548871) (lf 3326231) (lf 548871) (lf 548871)) (node (lf 253979) (lf 10201563160) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 8265105225299742343240) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 8560036922513145774088) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 963857187447767070) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1044920334828765192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 9932767252) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671497359) (lf 954852741669879836) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 15033172008) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 11006861348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057627309) (lf 12348686392) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 17044108140563) (lf 7822122127965194256400) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076626847213796245654) (lf 963869282075672628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 1107993270875504708) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280365782) (lf 972885277557784644) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 872488965) (lf 3227941) (lf 872488965) (lf 872488965)) (node (lf 990895282651873428) (lf 94568469331996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630403) (lf 9371954907919625748556) (lf 1630403) (lf 1630403)) (node (lf 123709958095064) (lf 9002902895471056437256) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803498022609028) (lf 3342681) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15772000427) (lf 918828887084204072) (lf 15772000427) (lf 15772000427)) (node (lf 972888033719779464) (lf 1130504670935449612) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577847527) (lf 8707908119275567382548) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851340) (lf 116561319460904) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 819749698503360556) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 16846258284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 127556637229126) (lf 17114718439) (lf 17114718439))) (node (node (lf 87421443301511) (lf 7527172381168909221904) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 963870381587300406) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307448473) (lf 1044953871208480856) (lf 119311307448473) (lf 119311307448473)) (node (lf 1148555360443678910) (lf 1062977062656868432) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 1144000075715313692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 139652339056726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 3342697) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611185293) (lf 100063880069160) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114897932) (lf 1130504671069667342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960214593576) (lf 9002749780780306956310) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7748434236364146507923) (lf 109962102538312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1130504672680280102) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 8560036937906308562980) (lf 16175177961) (lf 16175177961))) (node (node (lf 7896026205551422750854) (lf 7379400274593406222360) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 9371954895824997842998) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 76974940848136) (lf 1827027) (lf 1827027)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436549) (lf 86865713889310) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1130484879457419272) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 90169483231246) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 109959484866600) (lf 16040452267) (lf 16040452267)) (node (lf 130856783528134) (lf 1130533258775068692) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930667) (lf 11006509092) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 7527172397661583638574) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 1130533261190987832) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 8560118003799113007142) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094462613) (lf 100065759117336) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 14362001472) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 91268592222216) (lf 8389369941) (lf 8389369941)) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 1269907) (lf 6715326497336932417564) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 131954818023496) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 828737103596027912) (lf 1827031) (lf 1827031))) (node (node (lf 84122371432583) (lf 3244369) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 109961766567966) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 1098963530357309448) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 134150351650836) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 783715955963707422) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 131949717749800) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 12349300792) (lf 5839167571) (lf 5839167571)) (node (lf 1080994218401956012) (lf 130854232637496) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47830836387863) (lf 86871082516496) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 7896107282434980642868) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 1044943975603830854) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050110474928310) (lf 1107993268392165444) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (node (lf 34636696838159) (lf 95667980976156) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101296856) (lf 1098953083654373384) (lf 15101296856) (lf 15101296856))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 98960341893160) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 137998105182220) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 107762206408726) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 94568939749420) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 1080958476085624876) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237829) (lf 16509747227) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946281) (lf 15570108496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 109960827043856) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717040857240) (lf 7527172402059630149686) (lf 101717040857240) (lf 101717040857240)) (node (lf 977398781112287384) (lf 1098997066737025112) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 8523849841) (lf 8781713156148537688168) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 112160655638556) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 15033401440) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 108861046964236) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3162479) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915460010125) (lf 117653516058664) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 1044920335231418382) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957033582820) (lf 8707610882799672016918) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46731190542357) (lf 13691805772) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 11543740460) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1044926383417786406) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679219) (lf 7969822192339821985828) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945346069) (lf 810731499300388888) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056383) (lf 963880277192015936) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 8707502788712033533960) (lf 1728715) (lf 1728715)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682161262724) (lf 86869740421150) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 738675560167014408) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 135249460641806) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16040583343) (lf 13690830888) (lf 16040583343) (lf 16040583343)) (node (lf 130856783495310) (lf 1107970730417373204) (lf 130856783495310) (lf 130856783495310)) (node (lf 68727060930605) (lf 130852890460196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235077) (lf 17046986878) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 7822338317239982850094) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 891820488761327684) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706416484532) (lf 8707908129171172032550) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 119309428007063) (lf 7822320290746845429784) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107741) (lf 123153624596544) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9127460872) (lf 8389369885) (lf 8389369885)) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 774704900767809564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 116561923440716) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 882780299124572168) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499205) (lf 3539285) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 7896161313535881281566) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 1130481581190922252) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 9076536755975767752724) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745353871) (lf 10603749406) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 139646433460264) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 13288824902) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 13153992772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371463) (lf 9664004112) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558553) (lf 123157382692916) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509781) (lf 1130538759688732742) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089211) (lf 972886377069412422) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 98966515908636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 1008922873085821012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 8707908112678497615880) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 12080021544) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1925323) (lf 1130533258238197772) (lf 1925323) (lf 1925323)) (node (lf 62129454227529) (lf 127553416003606) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 7896107278036934131756) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 747687708499165220) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 134154915053656) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615985488007) (lf 117657408552976) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 7896125297933001785398) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 1130534363923857512) (lf 1007709) (lf 1007709)) (lf 8523751489))) (node (node (node (lf 4764803079) (lf 3211577) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 9371909845535072895004) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 139654083887216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925315) (lf 6789140486433576091660) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3195253) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 8322023464) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 698140415546802196) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957033566408) (lf 882787995705966614) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 83418980732527781374738436) (lf 14227767363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508503) (lf 7822239238048180518958) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 1130534359494672422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 7305793448880598712356) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 1008889885857480728) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 1008918473160097856) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 666607517010395144) (lf 1663131) (lf 1663131)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 95668115193886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 1130504670667014152) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 8707908115977032499214) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961376916589078724614) (lf 89619862355984) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16174669997) (lf 14227767336) (lf 16174669997) (lf 16174669997)) (node (lf 44535388905489) (lf 882790749182656534) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016382146554406048989228) (lf 107763280150566) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136348821) (lf 5829855753602429288464) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 117659421818926) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 1130522266879852612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260727) (lf 891813886658396216) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 119309428007049) (lf 8855392002071987912728) (lf 119309428007049) (lf 119309428007049)) (node (lf 103915929829532) (lf 1015872) (lf 103915929829532) (lf 103915929829532)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (lf 3457297)))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 1335435) (lf 1335435)) (node (lf 103914386137229) (lf 954848888546983964) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 117661435084876) (lf 581699) (lf 581699)) (node (lf 6510338129) (lf 9002893888271801679880) (lf 6510338129) (lf 6510338129))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 1008893186271871006) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9395462156) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 882786896194338836) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 109955995164712) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 95669054717996) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 14496784472) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114734831) (lf 134153572876356) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546408279848181766) (lf 98965710602256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339638497305) (lf 12080611380) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 138004547862608) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852565098911132447113276) (lf 8560262136579375169606) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 855771350710796430) (lf 954848888547180572) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377215173) (lf 139652204838996) (lf 125908377215173) (lf 125908377215173)) (node (lf 942147) (lf 9076897037348888281096) (lf 942147) (lf 942147))) (node (node (lf 42334217707533) (lf 3211625) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234469) (lf 954863182198259752) (lf 11611234469) (lf 11611234469)) (node (lf 44535388872717) (lf 698139315632504846) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040680) (lf 6125057705276382412822) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013707411) (lf 548928) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 116559775957036) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 882795697320525860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161873) (lf 135255768875116) (lf 7584161873) (lf 7584161873))) (node (node (lf 7895918115861830975622) (lf 131951059927056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 117659958689846) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1130537662727225452) (lf 1810643) (lf 1810643)) (lf 8389402689))) (node (node (node (lf 2617434119) (lf 3440955) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 131951865233436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 1130480481410842632) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 8560117989505461846028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049477) (lf 3162487) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594852390) (lf 963880277192015912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13624729743) (lf 137998642053140) (lf 13624729743) (lf 13624729743)) (node (lf 16040960235) (lf 91270471270436) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 954858784151830574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 138001057972280) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415253) (lf 8560181053094384680996) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330573028832560988180) (lf 810731500105793560) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 1144026463994478656) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 7231799291609604079624) (lf 6510321741) (lf 6510321741)) (lf 3227913))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035927981531652258) (lf 8264961087021922041886) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 1130512367248523272) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 90169885884436) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 954852741401444376) (lf 9731956875) (lf 9731956875)) (node (lf 16107552940) (lf 1080981565829988392) (lf 16107552940) (lf 16107552940)) (node (lf 53331750363153) (lf 1098963531296833558) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873069) (lf 129753513033766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230218758660702340) (lf 7895891089861657165840) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 131953073193006) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1071964473856475204) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 1062950674377605176) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972878684850667656) (lf 123155503644696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592287) (lf 112163608428616) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 8560027915313891016712) (lf 6510338079) (lf 6510338079)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p27176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9482090b08037003400d86850a62112a871c53302f5438616582c107b5437e7fb887ea1bb22bc41950d7910a435c35e50db859a133c07445658cc61b0a2b0c5650ac2176286cd0d50d85435e45788c4a1ab413445e50958596087c84a50d38e16434632a876aa0ab1074338851d086d15ee213849520a915e62bc85c70af5433e2cd85110aed43363a886850cbd432e28f8436a1931a1429890569f9f10947e748c790ca231c35f50c78d32155422a50c5a136015c46290c381121f8e45787e2a18307b403380a287131ab40358464870f0e1c1e48388a17f00ec096878ea17b19e4369504584924112858c24b216142ee1258355051e09e482f86c48fe323843f8465b8cb6193c85cc56908c942de008800d037942d600681bea167092c146827720d20222858c69300be09e2402c8d110090d2e25180a4868f0d2c1e08346a15f17c43038626913f01dc44f50ad82d617e429f50ab8c1218aa801c6150e3e1e92591c41720052c5e1f183dd07be2c8a585cb0b0f7e1ee458b4b0b96121ecc58550a98076027400a80e8838b071474081d91e1107160eb81dd1d1107060e280170381429e1cd90a0a14b42948538eeb05263c2a853c29705323b82852cdf31bd20a546f250a384a2011413450a193c60e845c5509f896613a27e8c13d02f11dce2f8876f8b46189a389c7730c8e1dba067c01d019e3f42387c7130c8a1c3a478c8f1107f234c41f509d89de139c05a8118a1371a4436150998d1209c284bc52d0bb1425605780e4a1271d443b64245878a0efc306824486db0434011436986da0da41ed5091881e0e02847c13d037d42362e584e8a117219446350898d023faa3e2c7c5117909761248031056a0972843c13d02fd42160578118a107183c2ec478f815e03a23c5c78b0c9e1e3a7efc20d1fbe1762142c2530d5e0a12840c5f3208d18be2de862ea0ff1824313862f8b82139a316c62f0b7a18b2428c8e510a141f62128685089a17e429c8fb6a00b10548024229841608a283dc60d0c4d41e605780e691af23a446b42a584aa0a94011505b80ae416a83bc35504f141d63ed87c58f8a21f422950738d3a114e20f8452a0e3107c031845491b7234446d506f86920eca836c1ed207941ae12986ab0cbd41a67e587daa0cf05142b08518a0cb182427450638d5601a41404825904a418647487dca0bf3f2c45e4891915e224282ed04d1115416e20f8453010e416643e88e70fb531fe246847318fd23be477889591ca225282bc425093e4156020844aa0a7197c3cc87570bb1414634f86cea09f002c41188e70f8510d620e8434a09b239c43e504b849209724bdc067013d25de4bf897b033225da3a9c7990ea5412620e866708fe10d2823c6090c4d1d4e3a985d8a08b0c84334803504bd410e33384830d8541061d1882f11ce215281fc13d02f503be30c84190f5503ae075800f01dd314e27d8126835310440d44bf18bee10ec26945b58f2e18443c287a8898f081c202818d0469090e1068242898b13142da84c68ab7156c5f5c7d5103927f64fe8bf117d61ebc5f749fd93fa31343d98c4a93fb1edc3de8c5293d727f450087bd13d5060e25b879b0c2a1c943d583cb0dc505f60be80110305029e128803f0d0e0cdc13740a5814e0034052503d80ce029281dc04b088d1f263ee87c780161f243e3480b91ca202a81cc4170f5940de33d8444a06b094c1b78282a06722943f0502f80ae048c8178f22a06319a412e502f82460154028804f1cda3be4175902d84a61ac4140501184a61a941404007800e0004808502b8bee135a814c30d0705409e80d8856a04b239c45e47ad8f2e1eb242cc8d110b1408e2128251009a008a265c68109961112810c5f70bb1237681086c2919f239c46747cf8f9e2372810d01b117d407e344804d089140764578878a03723a441250198a8e164280bc7510f1920b6024833f02fd1f4e3e9882ca02b008c05bc211016d404e17482e307b5404633386c31fda10da452c8d11149402e2f990069033402c40c500f8d5e0a0a806c13d037920562fa8814a01723d4458416382ea058c011416f82be05bc01142278bf2089a804c5f70a79401e25984d2a00b185c10681170489400e3cb86150e521eaa800c2530d620a127ffc70709a91fa647087e89ffb21dc3ffc8d10ffd232e47088ca9ff71d443b54ff98be6134a7fbc8e910e5227e3588282913b232c4708874913323d444c483b91da20ea3eac7d51139214e44f88b510a53fd643c88af1055038e2fd80e29fe7212c47288109fe306ac0ff47a78f2e1e9a7f7c6c31fdb21cc47488be9fd71b7c38546d78c861e2236ac6d50c861b5a7f4c25b1dc13f9e1da83609fcb03841144fe384aa095c1ed47d78fae1fdc0934fe190d2203e476880e9fbf0514121484991da21227eec429085617627edc50f0ab53f6618682a385460fc41ed4fd7840a17bc10c4fd587e63f4e0b48fb69fa308a411283f302fd06a610681a904853f3e342844a9f9b208c7e5c8e7105d22de3e288b70c8121164698844908723d44214fc9827a008a7e3c20d04893f16288853e91d723b44754fc390ce3f0647a881881c7082c071881587ea08a23ecc7d910293efe10280bb04363ef60938fbb901e23b43f94227841605ac1134fb98caa19341068243035606a43c64fb78416089a7dac4b709cd) (q (ReplayFast.packedGroup 6 0x42ea47ac055216523b623d90c491d30fac7df408d8d260232473c05520812396031913291c701bc8cc48e18076465a469c065231d234623b916291771a7c8ac48b580be44921bec67706f922be0979094915b109486648ab883e431a454c0632271223e12490308433081410c4231840e08c211bc207046d21be2fd8fe48f3f1e4c3cf42618492098212fc24904bd086e102821a843b081410e4215840a085210bc205042d10c620e8430886710742194439883a10e211cc207047108d610382348467081c119427b849609ea13ac24b04e9115620f845484ef092c13b4457883e115a432c483219520864378820902f21bc40b413b916a04ea3e8c8650fa11f9643287e4910b22bc44247eb915e1faa444c8d3111120de46988368fef234c3fb484b91ca212a42ec8ed10b91f3647687cc90bf23d442f484d91ea2132185c8d10615218e46888e290c3238444747e791d21f9a3e1c8e70f85190645d86408b7722b42dd485f915216ea42ec8ab0b750ef643183bc908f217c1de47f990c20ef23e6c85d07790c2e423830a82771fe409d400b8f9a002a3e5c7cb00151f0e3e1800a8fa31f4400550d38cfe434a896c20b2259443e02e910ea34317d483d519f8b2e42ba32dc0750cb544360fb834aa1eb018c87a4389884e0e2284cc4792219419e1289098a0c7094c831425d8cde0972215c42b20cd400e3cb9002a0e7018c8395045852a411281dc4252075132e21284caa06f109481b4815841620520a3c20f028d1d6e3cc875a8557095415547a58f2e1e923d4c7970f511eae3cb87aa8503094c140427f84a609fa111c20b0445089610582248457082c115427184a209c2137c25104dd09ae128826a84db0944136427d84a609f2223c425088d1136212844c8dc71e6c3714465884e119218bc257062d1466215851884d309441344241841a0902123c20d048d08fe106823e889310942244445884a11121bfc07306fd40e630a90388ae31ab42b8503580e640d288bc06f222d16d620985b481df1e5c077500180ee400280fc425203d46761e883cb070540f6098903ca33706840115199826202828cbc1330139465607d8022a2fb120c8be42798d26092c8078278a32701a412982eb050146462e084eca31f04c404e518d8e5e1af28c5c13121d5432e01b90caa313126421385670711461e2de90258b8213a2417c691105e409484d51138d02444a8c2c60d0b613f662078fd8a2470c640bf483590ca20d243ec28f224520be125841f105e21f413c8455069a151c0e1436786ce0f6a8c1c4b309ad417e82f86c0a303010424f90c0a2ff1b7c7da47c58d221f128bec03720863fb486550b1851e42c2046c28f011a403e82f86c286ff094c1bf900ea1ab4354360517b8b9e15f28bcc25306e21abc13f51778966139a141c25305060a041b39012819f17ec067510384a6440a449c8ed1125432e20e86672195457602a86c322ba45a28bacfe10835459e20f91668ea71d4c2ec81450a31425e29b9096a2e7092c16d8276886f107421b51718cca1b0a8b7c24b04f1448e1258693224541d63489074a2db0474043516b8d22114a44fc253113d45a601481d90111459e2a78454913f0dbc44f5165816617628b1c6652135440e3579102a2c31e7462a515f9fda426a845c7e521161b028aed08b0fc940e63949038a2b74184044515383e2454a85cc0752171138e27185d88ae3109c03a857108c9002600480f8a2b31d1436848c991d22322277c4b30bb113ae27585c909dd455e33885230ecd41061468355208202323f6c8e70fd944860f79120a2ab07cc8a9c03d014543ce33d90f2a2a302a407c514f8c1618aa879c53321e5216e47a885b077944163519104a29b04e40e7851f006e05628a5c1d90a4216428a4c64d0d9d451e1f88348a28b1d443c35143a25e443a8a0d13b010944ce2a79132a27f19dc36f87410e1944f63188452a2771f94432888708a3107c2285133883e0a34899419f81e6067a899c69d226644e61a990f4914721f447388a30b2143be03190ef21e944de129889ea26b07940514545807a02722a0c5410b7e1512877d0ef1069229e3e78766900f04e428f819d0b22201c43288a6889710942255133a1ba1152898c453225f03e43f88880a25b17e4112512b8cf243c635086ce90e721cc474806321e144a62509108a24f00dc28f8139086e0674438880191ce2002892c6350c62448e1a98278a22710940239112a24315ac1b981c0a23f12cc276408d8496023288ec6db0ded1e263ac8788a23719ec36751198272067285cc6a3084e125c85c511785d6404288ac6510ca6008a86ed0dd1109444e2678448a223133426485d8a20b19ec882510f8d2a114a886c0570d310df63a386ce86ef0ddc1be83da917323a445c864090f3094c14147cf8f9e21e246fc8e711bd442e3518493221319ec3695107a0c20212878c87f20e541de8788084811b1a6c83b408b81160004046510589261b32881c3710505440620e802d086d43ce21290f2a1ff434438450fd8e8a1b5287dc80f103541868308872a1f3087c0c050f7805a4152879c04b21e543d6125869d04f140d63529034a1e7127422550f18fca43be432888720e51a6620f86990a9a1152876c2ed202143ae0fb80a4a1d31064873c6190485439646286c2918f231c41a50b186a6) (ReplayFast.packedGroup 6 0x3bac4a28e7e9e9f114c39a90d4951b3f2c5464ec9917a39968269072980f1a44229866721b1300e33386c297634134546c8bd14f71cfc31849a99ea21a4c601494590ca147c43b8ff7114a22fc2ca85010c61244e3498fee922312cc5f848918e7e188428588910c6123f673f8ee103b63ba2046c08d00d24104866416582ca051a3f7c03323610c963388436811b02348e78c068317062c546818d1761062e0c8818f14f5061e0c88454811b399c76f808d064a061c052811b031604cc77289f100b241cc44087f10fde0c940c78c0a8fdf23f407b418b93523aa20c3c325011a26a4773806b237a0294051811b004a010401d803d234e3aa402c87ef030e2a34489818b122223f60558e46830f01647758edf030e063c7238ee3049625140558e648fdf016447e8edf1c8e3bbc8ee80ab05b61fbc07c4ec5877e0e2a3e5c7cb01f10c9604683251d8316c486385ae9d270104604c67b08912da62e4862a93571a4c34e8f5e934f1a8436943259dce465c0359031236902364d589a7064a02344d48b69180f43f42754b6980762da409988ba96d307dc8e849ab9cce269c192808d135204cc77384eb204a469c4d58e9301e647645b48c070e4614046044ebf882208fa749d1d9151939d627684b31ce302cc0734c039e9a3a4c7a8917d1e9d2fee1878146934f0234099806b00760282192cee7064a3b2245dc06901411b1e3509144864b1b1c33d832511751b1e19291ba8d8b0c4c0a3432593523b9c03583892062410419281f323690c960e491b503ee43243638347070e3b0475f8325230a2e0a046ce471dce26a43628c0303ee3b240468ee3134e12fc0f98ee309d6461c8d1869f200e42f473f85431de2148c5fd49a79c8e3b9c3628c03135207dc764808d1dc612fc4d34e65a38a46c24d3cee7135a13ac8c39007134e023c7708eeb15b6432c1478ede811b01ac1c4903120820e1c0468e651ce639d47628e70811b0e1c0468ee11dd63b1476f491181ee24443e54ec99d923b942348ee29d9301ac81891b88f971fc43e54c039806399a763c5c90c4d300e7738ec9239e1b147ab89a9230e468c76386790a763ba47728ee31de2475c28e8c029d933d6c0f88ee7135a3b243628f57135213ac4d58ee1011e432c8d78ede9eb71b1476489a909d63d6c80ac2ed20c53efe43088749d933b9c3628f57135201ac1c49041237a3efa762c353051e2aea046cec51d823b0c7648ebf0cce016c0464fbf9dce3d6c0f88fbf1dc13d6e7548ee900b23bac73f8ee31c8e3b7c4328139005e1074055824b23893d5e7ab806b20623d6c7ac847f1ec11b1673386c50cf63b1e8e788ba8d8b46644d491c70d8a47524cdc2410b8e4052192ce7b1d820c9476346c583e607dc86484eb1d523b9c4d681c90d8a023c86586c79dd639fc7708ef121623b7a362c34713363b8473f83251de118c636386310d8947568e391d503e2477a8f0c60d0481477e77389ad233226a44d5808f09d6477c8658edea3bf3b9420f907310fe477602d824b1cfe391c7548139005e02ac3e351d5a38e47548edc069219926ae4d591d99dca475e774854f1d5147568e391991352474676f8ee1235f47448d790ef1dc9474e3409182a3a30d4c75451c98a723f3a8e3c9a900d60e2482091c903ee471a8e4c9a9233201ac1c49041237a119432786430082112425984ed0b8e010422584490bee471c8a9853f23923b7c7548ef306b62eca8e7c06b2061473634f84eaa33347340359199225313ac34f9128a39b466481880410cf6112c22485f709d61a7c36687412305405611f824107920f2c2e481472029472e30c8246917722ec27551999dce472c0359198a3973b9c8cc89a91dce0e2482091c703ee46d28e4c3a70ed9471e1c38ee11dbe461456291af851e3baa8d3c617048146161a983551d9144f625f8434a12b44f421a49a9a12a461403391a7206246bc01e803b008226a4773518580ce469c81891af008200447738f5703da06fc0e18411230a3f1a8e2c7c310e1425603391af002242524d4c1ed012a26a44d6ce67023e391a4d4c9ab230e468c812853d135a26a42c08ee8a34f46bc0088067212a019c0f581ed234e3b828e1cfed237d3d6e244847d1eb547068df8667006e22fc7fb84369123224446251bf8cce1b028dec6a908c946ee8cc8ee6a3733bac23f8ee2a35f46bc0338ee1236f07ac05151b59dd6122477451b3a1ba43d28d8c4bf209146be0338ee7014643040f291a7206213ac8c39197234622ec73f8ee9071a19ec33c8ee30a7a0d1c778851f064a2e328d3cee91dce3bac8d384eb2196122476f828f15c9469e7758489234d0cf619e853aa35b00bc28f84bf0865449e8939072a3571a0422451a9805e1f1a8d3c4650ae241043548fbf9cce3bac76f8ef31f7e3bba8d2c13d2129468e2e385cf09d1466677584731dc9465e77484711dc9463e0638022a2c7104489cc60d1f8d3fbe25f80330cce3fbc82451338bea0892893c887106a09da892d0470c124642866c4eb21970bb47aec6ab05013d5e7ab8f5d08d23d627abc47d08e23d5a863c5f121554316304909ea177185c20c8fc6a1671ffc0054fbf80b61cd47df5095837e070c20886171f8d41063588464a0631a8c23240f581ea1f1a812d0470c1240927f2c1cf224d1d4e7ee8752900f073c4034fbf8d26))) (q (q (ReplayFast.packedGroup 6 0x1a5c02a812105b6021c8348276a35f1a8c8d6c4970da546a60398feea34b468c141864304de09b419782bf20260f6c1b5827ca3470b141998268a333124c2245197857e0f6a8cac051221e416404242cf86660b3a8c2c069014525ee0f6897aa2fb10d47f686c0a2cf00dc190825ea2bf128c01f90c0a28b017c1a9916ea2571a1c13751239d5222fa87ec30d081e0e1286cc67d0936435635186d2a19b06940a350bf80ce46da859c03f00d23fba84ac67d04d9420e2889082a0c717dc8c146278b8e189a82ec0390cea4144190887b0fa6097a828c51f086d3b2676486c0859f0b3c13450258cea412c7fa84369fdf1a9433e8fd990f20a041378fd904d93d86344826e9ebf1a241364f5b858e09b27acc1cf1eaf26b42a788a29e9b019c0f5809c9ddf00fc1344eeda08a19a446e4ee9806e107409c90b322993b0e034809c9d53406c12f4e978ffe20a274ac0410942028273dc3f30bf63eda733c0390cd21b0445f8ff7203610d482584bb055a42fa72cc6690d85391e44288c51c8b1a4c6014d09807210dc12f851b2245341e349829104ed136e02a829122d1135626a85c109b5067e01b819e9a07199c8af87ee976304f48ca908e85e70bcc7ae4a8da3861fba0cdc139039a066a4d6c06122cd218e3a690550ef6218c43b40038006399a446c033097e22324d5c83f0ff12236283888d11163fdc826909493530c341a048918d5e0a022c9c5c70b9e13b21bbcfed0c610b8e2e685d709d103e686f910e815b14e42264003800602b403490cb089e13aa058c68d1355023605882aa800702340018ee509323ba2001c0ad00d202342338ee701f2046c4d68d051a123b9486588e10936125435891371dde07247758ee305020d3434687350cce0b5417186bd117e22f446088c31fee233c43088a510ca1c5c73f86db03ca3bb475482cd00b2000c2818593097615440758ef3043e0dda001c4fb0cce22fc45e8ff71002412421880030b02067207cc08d01f226a4056806911c23b9c04680ad00d2432c44849ab9116218446788c10e2e18cc35e489188ce3b9424a8eef1dc6391c39a87ef097e141207cc0ad00d2432c07c84eb112202324d4cee51123126c77540f9811a02b403490cb112203e402c84671dca12547778ee31d521a3433381e51cfe2194489cfed0d7903e6773808d015a01a486588910132026c034825308ce3b9421384950d623bbc77182810d1a199c16a86bd117e22f44608ff70fda21843f7886501f2141c7238e7f015212ec011815b01cd224677387351ddd220e34f86770e821b3a402c4bd209114167df8506815b02b47334137a0e6417428240ad9dbe02b409b88908b1f1d14828419f8a3e10ca09bc08d09463ba4773808d0496016c233907311062294489819f10fe1f9c7fb841f0936128c2c78805012e04cc72389a9015600cc25f80c30f8e10cc10981370a3605ea2c7c9ad0076238400b80671d52476431085930b1e07540e7851b0a3a3b8473f817f06723bc2402cee7011a119c839888110c2244c0cf8a8d0a0a12ec25f84bd1c8e3bb42cac2cd2151067e233849b0946026c77481c920e6221c41a8883114a201444088610d3a016c4d585951cfe07c40f28ee11d5247641a9819e8b2b220c452887f1fee00dc28f859509f610ca4d5c1c913560794754854f136d26ae31085950b26142c28e851f0a9a1cb474a912b1d2d26a673f91ad1c8d244e2508ee28c4b17cc3124891811a02b424d8ee48b23104c1ed40ad8b2202b40468ee711223b7c23389ab1dca41cc82688bd1dd63b8c333873f0d79224624f8ee88b23399c76f808d015a15fc25289ab0b223bac448808d08ce3b9c4898041023626b404e8ee5002a41cc86d904d1dda22f430e49139dce02342338891135201042bf8a8d1dca41cc440888310c2229428585050e7612ec8ec8eed1226163a546c6211dcd26a603388e1135a3b9420f907310fe22043f8805b0496391c05580f7045a06fc8478137235239fa4a2c3c30451244e340851b0899224604681eb112123f633286bc912307242bf84671dce3b948ec9073110621f645286210b2516462c88eea833f067c13d461d8cc61cec35e4591815a02342338ee71dca3b84839828f176102b676f80ad1ccd152e02f887c815b023424c854b1dd2023403584671dce187405688e1135a3bac72387ef097e21d443086210a09055e19c853a815b02340f581f11dd6016c12581c9083a119c773859101723aa46838d031cfe00dc432851f027221c443b87c30ffe229405681568b23119c7738ea91c8e164473f461d811a1254771454b8a963baa2c8c037015612fc4d4454b91fa22420abd14d02ae16542c883e70bc6086c30e854b10be203247ec28f1dc12246046849500d612642338ee711fa251447088911ec23d644898e58912301ac47088911dd526a620e81390a3e1f0c4388432912326b44484945811a125424c81c9013607c47748467128a3b9a47ec08d09323ba4773808d08ce125402d84991cf623f44d481331dd61a4c53d88bf117a3fdc7e5916f151a1fbc72283531cad2a3676183531e9926a647e806b00b6027401e8eeb151a26a247ec06b234a23f44ec4e7b811a016c24a84671dce3d5c7758a7b117a3f2c770887d1d5126a634989a910fa3b0c8be8e7a9eaf026c0e484671dce07944a2c9971dc6) (ReplayFast.packedGroup 6 0x4b9e2eb85cd0422083408c82f109cd4b9607884e8a5c70a640e8808aa5c31a8c36748a385d601bc86588a2a5b30a2404351eb8d2e1cd423f828b15193efe1b7827c9a5347bc13783350a7d285e68582911a4126667df8434932b1ab423249918cc60a4436048a38bae173445140b18bae17343a192d901620bac451d02d09cd02c696c87470e8602c417d813118d632846948d211a16346c2468055052247ac96e86610cca34149598d2c8a071af47f687ee81634b643a387430e5a082c108820d132226546508d291a42342c68d8c6b1a3e1884032848902320b5417b80b11146142c2818d05017e02f41458a16932b17142e6862b194234846858d1b1a3e0a440918621132926462e285cd0c560f343d5899925c231ac6508d211a16346c148812313214b862eb85cd014a1264273499983ee31ac4cc8d1b024632824ccc3cd0b9a1eac2e2862b1376270c3dc89a4932326644c887b913294b7e243848f1ae940b603b902ca5bb1234334829723d54b6e41f886ca5b31d0c96c50e3841e082c87152d98bae173427651d588ea475296ac6770da1239623c88e49b17074c2a784549adf35bc96a846d0906362a6b7cd6f1af211dc6ba52d5a5aa363a96bc6490c96008a96ac46b1b4d4b4e21384e6914700fc451529b82a24a6a968c20f042210940208022a59f1d0438452cd8bae1734965c88309cd4b266bf8ce91ad20c949598dc099d3350c6b491df19d1052e7fb87c7029610ca963c9a70aed4b1635286ce8d33147c34c52c3864a43dc67046958d2a416a366c6770e1a19343664271809209c2898c0ab22614b0632a8710867f01748984181867e06020abc20f041617142e9817b02ae05e295fc20f041a15a40df5115851a07740444c01841e084488a47a38f46300295ec64d0e212e865cf87b31741115e419888508ad4aee10783cd07a608340df81c703de0e0a95cc72f0d7d4ade28284349a7f34fc026804118dd34fe63c803f1a7d44662a3834d00a6072c88c52b58ace0e12451c20f042209b41288649004508ce0c782328d33153445186989fb31ac403b8fd8a5670cdc13552b18182086a381c6fd0e06197a435c85110d54abe0da81b9004509c619f8270a55b104430981bb04854aae32786430ee14aa62f192a0a54f184c0d58240a54b184c0d58242a54710440db823ea517166c945517b8c1e45ec27852a187d602ec10d529f88d21204706529d82061184275529b8bce1d8c3cf88ef2533143c2c18528a52f18543d4529587be497a949ce011ec60a447a4457d80e215f2138c68704e14a460b5912ca4e30fcc938528f80e21192946c721250d49d63c29274a51705ac29e528988261e32943c4170f554a162fa8fd4a507036c11246af8d5e09fa940c763065949fe0ad927d8a2e051a93dc06f04f949e6150827305bd49de2b89041070549d60d883849097182c314432b90960caa939c4b9016d49c60b48222a4df1a0c136526d87d648ac3b1881711e64972935c5f5229d49a642d88390571499e039827ca4cb1a0c135526384e60b72930c5f3229d210642087d90439497e15082baa4bb1bcc2f5879ea4b712cc26852598c0e18aa929c4b924a5495e38286ff0cbd495609880b6819303540648022a4a703fc05b52518b92135a927c68108954936428881ca4971a14224524984fe400439384eaa48f1aac13f524387ea490a922c515028d225e40b8896a48717d4910524182d20d1291fc5110ae948f622f865e86bf09cc1af523b8b3e411a91cc171068948de2f885a5208d48d62fa90aaa46718340d45231829a0862917d0b7218148b60bb8fb6857b0c7c15e522b87ca17940608155043948a62d292278be218a2912c6a504fd488e343826aa44303641144809901e202290fc67f0eda1954384521d809209a290dc67d04d548662fa822898a702fc079823718a61fdc40f445580aa11e434e808920b2115290bc1e5211d485633e803f04d9484e8e7849b0362028a8e7c49b239d48468eb8323204d483e0eb9167104a022a3fcc3510ff13f260368fc8a41b1a7413b413f827e0c5a683c66900561f743ed901b1f96223c12f8d0707ca0a84905502f811240bc045520b8d260154683916f0612100c3fcc2e1108a1fe28add15b20a90c962918324a413046c82d42f380de0bca903c67d0b1d48163f188c524071a4c36150f9808643e40c08fe3231d480642d8839057547fe02384cd089118e6014848520a1066e022826c81eb1f6c4008fcb0fba092c8a28353027218e413a80f5033547b634491eca3bf01248ef4d098cea342287cc04321f13f66344804d1fb10cee024833b04d20fd47e851fd80921a1c19f826ea3f7011c22351f98052075c47651f78d12013422651f585560f6a8f9c02d011145b6013805122d947c62b48491208147be19b826ea3db013422551eb804e1a34091908b8e6a422c04345638ac6157c2ec4e979d2e097a872c7e321c947a60ee808aa3cf14cc81d4f4f8d1a3d3a8f2c04d1fdd472602591c8a3c719ec8cc44e389be138a8efc67d23bb0cd413751d78646475a8ecc6750869475e339825ea27b19d489e51d58d2a009c091905aa3a312d437151c78d461b428e2c30d0709409e81383a29d2f3a5c0ac51c38d2e09da8ddce650fb546e633d849d0da546de1c38353157546d63518493217946c603b8282a0d3)) (q (ReplayFast.packedGroup 6 0xc638819302ae345c0f3c04924dd055e05887470cee083c2e685d3041a43c40f38373049a055c00681bf25c215ca126c34d000619dc8788c930d36477c6378c83041e082c025824d02f605e4647851b063219cc3a6876711aa237c3bd91050a9a31f21b9c5cd0ba6083480681c100ea15ca0c9c0030162320c1e285c507a6174c6328193045e31bc1268349191e14fc2908327172509362eb85cd236a4b2a117c04d24dd064e00180b10e8e17142e9853d18f2064c33b86cf0407193c3b541938326000c0588c8318ca00dc20e8c7104961d1c33b8c8f0ce24154438887711b643c4649869b0e9a455c45b83270db21c2c6374193800602c4641846708d6140463e40099a4a02c4001820f041a195c00482590d0649bc164804925660034012826b0632064c50b8d3f190e320c6328c8f0cce120c828851f10ee1ffc45288db229a455c634874d19260dcc0de81c7039240620c9cd2500121a0c164826b0632195c95980b124de01340248541004a00340228259000617341e685d31802228c88190cb0f5a15dc34c822f0326333c6668cbf19aa332496f820321ed08be67e8cf719ae33ec6808cff0cce18e428f874d114d064e02881931b4e35d46588ce11b5e4b7c08e81cb220e4b0a0c9c1930aa236ec6c38cef0cce18e4101cffd2299064e101820b041a064c126824f1256242448a895b07d608bc3ca92688327064c677870d1979064e0288541041a1fec6728ceb19ba326496f868f21ee1474431841d015621ec54b81930fa11fee3868cb3197232a496f90f70f9f1d343e7470d83a6014408e80ab1dd235e46c192df229640cc04246998b9a174c2bb80251a7e320c6328c5d18d23184649841d229a147c09c80ab00b215443fd89530f8500266608003194227dc004800d00de330c386811b023a1a64659470d8162195c0018ca1180233cc4fb8da7001201dc6c7854f08f2350401581d300a64502004c0b10cae000c6508c0119e627dc6a0802b1b4e074c02985cd0ba6440c6dd85770e1a00243ed808508ce11e48208d8e801315440e98053209a1fb440090991b1e40b489b82d505d60d34661800903391c360018ca113ee046c3868cc30242366a600c20f0b9a174c106807306fe0dbc44f8573038d27de14b8d048caf000c32b89f593ee27d468949f798ea27dc6434657800649bc600800d1a6d02c600185d70b8a02c468d868324de0b24022804d09a6195c60088a31a7530066008c8718e20a3c63a4d3b8bae346c937800d0b9a4ba268dc0b10006175c2e68d17114634ec63a89f71a36321a69dc0030162345c45185d70b9a34ec68d8d129a77000c0588d171146175c2e689f51a37201c24b84e89a2f346c6378c71050e31d2058c0030bae17340588d170cee34ea058c5d70b8a49bc1648045009a134c05846998416084434c4d439aaa0a246a140b181621c3a32bc7472292195a69dd1af259534de86585cd0bae228c2764d0b8096438a650cd0b1942321a690c1091a3f010c09a4d179a2e31aa3e7c7cf22ad330e6678297198533ce67e829719e533060018c6a8e170b243854c019802330268dcd1b05260a3469b4d1b9a8a0a2469d4d179a0a0a5c6904d139ac60a5c69d49f5853227d2685cd0b1a9e0a246a04d0b85220a5c69b4cc19ac60a446a24ca198e20a2c6374c0185320a346a749f7852a0a6463749f5990e0a4c6a048078e8e1a9496a470d8422083417581188e03079404e4699859a0392168c68305a209b2001c6990006342c37fc6a506f9000e0018d0f050e1c0234cc0031a1e348414a8700800717342e98003039207c40fb81eb0dfe1c34129910325a215dc4fa8807208235bc6788d171a3e33646898d3100c21a62403c25325a207ac0fb81f1041e084423380991802008c43c8427069a33c468b8cd900c2344c68f854f100d27d60fb85cd03d6174c88185770bae473c965470d800607ac0fb85cd0ba627d4386867709364b1c8e749f5a59a1c3237fc06500d201ac37f870da5ea1c063688d048dff17342eb888309e10b8e09884e880071b44001820f041a33c403381bf037a0dcc1b78d0525ea1d1c17146d1807e49ba171c6d50b9a174c24d84a30ae5000e0018025008200fc01d803d05c61914326870d055a1bfc3808ca11a0a344c33a8d1b097e27d4130882b203a47643f784670da234824faccd906320c9c90f8d2c8e1b000c01d870c85c7000c01d82e30e1b02c42eb80410b8a00ec269870e8caf1d1c33b870c8a031d1c33b91c685c7000c32b80a508ce003401d803d007e0104058830305aa328417185010932128c68b8d2125ce346c03086911982047c898450199b2344c2e285d30a7a347c28f81cf1a3625f44fb850113e90b8e05885d7078a0f4c7fc82e28caf000c01d80410bae171417d84d3000600f401f83c507a60b8e384867f20dd000e0c285d70b8a49bc46982e30146238404e8c010cae02c400184d309421c3417a86cf18020a0497a8d048943083c10892d6800717342e984a1093e4b4424a857504a64bd40014657841e084432b865900450b8e03588d305c54bd6685828b1a4149be164926ea5e741848b451ef8d0e47ba978c87105aa4bc20c0c53903013a5e33983271d2d4bc67e58276904b209482252ef9f9a412a976c46f08a51dc62988770a5d7083c108825300ee008a974d0cb09d9) (ReplayFast.packedGroup 6 0x42b486ed0f7083542b66e18a9d10ce21a47e0880f046208644848615030a052461181fd03f212cc8c484e69427166c28890ac8b6716cc2f78237142504462048236821704440854d3f81e6102469f4fe7a4f649226bcc2731de91d465cb8c511a9e409483790f112a6185438f875121ee35e2774d2951b7720fc4094d7987c62d6420d8869101e3f9c1f9816921ba08ac46f84b31dd11d466a78c5120de43dc1f19025172e35e46a790f118a241bc5ac841b10ce3f044a9871f0c2a400c3d583c90ea21b2c36487471b76370c734475187e21d24164870506860d043a881710ed543fe3838748a1ef2c1c1ca8bc285bb0d7c1dd82dca1e340946288d4f20de43c44c2cb5920061dd45bc8bc313fe2a740c689851a6d43c662889531a9d438e132865ea1bb17ec77450db87e21c1413282d2a187237c11550b180e60a0284cc619035141be20990678e3e417e30a87aaa0a3160c61a504b8ed60d1244ec89d0ded41060b08173004540ce3b583469ad317dc6b4502f8bf6460a812cb2318a11d6e1e883c30685042e085802286230c443ad501986860d14024826ca02f12dc3714ff9861e008a1acc2dd06b208c2774c3e31ff135063c18d409af331445cb8d791dd22c8c17e4ffd8b9e139a7fccb59083621a441d8cfe9feb1ab43c64fe7968e341452c4fd39e5e3b9c1458ef894ff0ffc1fd8a7e99ff2de45a38c23054233fa7afc04521292d661fe8b589eb708a47db80430f1d3ba65f683f1071a0f8c7ad86e50e0a1c1c3a182c90e8e03bc30a90030f560f241fc841308363ba4275845908b6405c1a483b103ea3d7a774c86911d60f8c07883b11dd23d7c1a4875d0f3e17ac6114f5f83e205c40b6844d09592d661fd8b589eb71c7c30a89531b561eac20983b107c60e3430a87ab07f2106c4338fc108260bdc80186c90d9636ec27584591b863afa6ddc6150f56104c1fc83cb030636ec1f880f11eb60b4c46f80af210a1704259800d1fa6039a7adc2510cbe1df475f4f4f81e608da774c8671f82168475fca9d17863104749c1990461370e5bc80f31539370632386430f19340e6818348904f232c4134dbb88524b4a6d7cb79160e2f0c1fe92629b571c7c3a44da79f86106a6cdc3f1065e465a6c7c0470899361e00e81c29b073f3412f4d7f8c2a1e926bccd4f17d935d6034827c9adf2c8c1814d69887613426b1c43b0b4e15026aac32f07b5353e3de8c489a8b02e48c14d438c3210643d6417782ee08aa6a0c77f0cbd344e2fb8d1299ff1bcc67f4d3f8c0608da69dc3ff046d34de079818d0461346e20883da9a2f01147ad4d138876496a643c3f3190d34260cc8603046934162f792a09a070f441694d018ebe22e267fc0bf057533f63798e528e371c6c38e865e99f70fcc7db4cf78c1e13b207ac05f01e9314e2048c528f8b11a43e2488d88d222323e8c69d0fa11c36239870c93231a4c4c84cf380aa4452677c6b1236133ae02e914299d311cc7a74c7d88e6340a546c47f1519301e2368c06819f003c0674c5d896631724bac5fd12e921de346887690c731f443143278ce60c9a672c05725d93386209927499bb0fa494d4cd78a224a2a119c603046533561f99240999f0f9c9184ccd804e40ba26dc48f09b53326018913c998700e4812430b806e4142104c04721b504ee104813a849f093c1854cc1839a42c265fc3eb18dd32f6304911e92570fbc4954cb98be6460a659c03923b132c6031920c995301d495f4ca1890a43da192c03706493266033921699270fb492e4c8f87ea4882643c5f924590b3e02282ce990701d48f848af808622ba455c061115521be105886e848f185c12340ad8d0a02b263ec42725d531e60268f5e98eb01dc8204c71809a419a637c5ed256131a62f69175256118a630685a50c5105d60ba822a98cb179c0a783ef0431318630584130f5124262f68908848f105408b824698bb474c2694c0181b249c25c9c0db252106ee0dd8ebe8ab7156c11a4a9787e6089a50bc603031e08d24fbc107026926167e08867103a21441cb8fe7083525e630b81071f8d25d62c08fda92b7186420c87a892a71c7c077492b8bde086a142c06f0509237e46f84ec922b17ec1144909817a086a46fd08500e2139a3d3c4170e421e9a453c41923950d961dd83fb06ca106a1dcc3fb0542106c1de8365869e0b721b1c36507720d8a452c02b0cd223b2451cff720363422056c04b015921de331918c89df473c307849b0cf615ec74985f70a2213ba431c67b0926466403b844b20621ffe2fb84b321051fee033813d03ca070a3e8c9ad21ba45123e7c18f03222a023bdc67f21fd1a6603a85710d310c9e193825e8e1b018c7a7470b80ea1a662b492ba8caf417c13b45d786a609e21bec67506f90d6e031835a86fb00e41be45d3807219d4825437d886a3fd48254373849a075c861882a86b71a7489342d18cea483a126c67522cd064e0c98979029e26120c9c15502a225d20abc82310020672058c6670869002602282d08007349400480b10b9a0df435180030e2a175c27340b18e8e19dc878400391061bfc0018677016235546a18dab1b860a24146926f059208bc6b48ce9004a09ac6bf92b3063212146e087cf2591000e3a38677258a000c0ab8c6918e202c464187470cee17341e683d30ba643c42bb838b19260d6c2a88bbe82af)))) (q (q (ReplayFast.packedGroup 6 0x26ea16bcfc1109a216c11882d706b935be4fe811b1add45ee0c7917a90df1014437476d8d0e1db266bc5f919ad0dce0168372a27b019489e809e837b0c6c0de437982ce088a0a1c37902851d6601f809c8637007400b8118862f39a48da8de88287050c3ac8316856f0c24202924c81c317ec0b380e0843b081418d82b704394a661cd8bec82eb17e41fa80df02e91f6620587d8a4470e446bc44d9a44649948518c71243a136282fc30920bd03860708224a3b30db48ec8022a0a71ab4829502582a24a62437c81d10a221ba7efc2a107ca1f32437c3090726409218fc83b0f9a0c7c15c46fb8c2e082c7f185fb10de12cc7ef86faa5ab1c7c6a152d38d061c2282fc3e720be4afa968cde902463c1a966c39306c14ac6184832aa503185432f8d410e4e1eb27f9c3e7257e3fcc9404dbb97da36ec5e14315862a0e0a8c8c5bd23214a469488bc29fc33f8495f505f82aa4ac26ddc38f172d31be1fd8401178d23d623c869d11e90cae19588469357104c82f431d8d46197a15bc321063a26ac15b431b87ca0c6a1ddd25f1b7631ba0efc1df10210c6e406881310b620fc1dd831b056d4b2e33e826ea59340242e78bf0a58f06c430790cea503055494052c38e8a03ba95fc3e70bd2055410c4d09880a34227b0c04d1ec149360cc860306c2493411a52bb8cf21db2959c0b909a94ac67f9832ca543004400b809c902f17bc1f78817125544ae022912aa38f471c785529b808a010c1a052918ef23102878d27521e203a2945c00d02f506de81f81b6a4eb005400680e88c0b18142068234a4e700ec45d525d8d92116c25444d98bee13642e78542a4a306dc01f8340a49332443ce8c8aa483186408b84b30e5213b291ec67d0cf20d1a32ac6550c9a1e32804c43b201144c615492729bcf12dc84141b78682488413641b3836e06cc0114985930a2fb26f2cdf31bce0a2c6f24fdd81e244c267accf50f991bee30b8fdd0df548c640e81df9016077a916c4ed09d612dc91e419ba442066c1a04daf8eba36ba910c3410d0e0d1290fc4110705485e6288c4f0f662fb2478c3ed057623c43cf4d1b861a346a8cbc6030b06465a907c3430d064062906cdbb057506f603681bca3e3019404e5183897a32ca703c5f709a123ce81684ea8353185c0d447c98f92022240bc81711e5381633f86790e9137ee7028dfb052a381a8a4d18311220e1237ec7190df944562e885c30a793eee88a8de91dea0a4478548098d3e45222adc50f0c06156a095cfbb0255078e40481e2a39717a48e55085a10a003483c50dda29a00ec86e51d9834e469a8e9c8cb118147462f483e12397053c10c51c785163bd27fecffd17d946d608e8e4aa3631aac395519b8c2a1eac3d487251a81085e05e821692130fbc484517ba2f620727ebc3ef1fad466622d84eaa02f495c80b865ea32f143c2ad518d8b8633ea8c1c30d070145ee40581e091e723cc3cf5167848601b47e35157813a453401e8222a29b00ec04e514b8ed60d0a8a4c6a10f593d3e3078f4ea287019404e913d801e0462765c1911d9544c64958fbb0249449e8938293051a3b7a893cde7050e379288ad115051e0a346f951159dfa0a646f35107852a3b7a731c06f00e6398a094c12917d9440e03381c2a1e300440e150e380d221e286ec01501cd3f6e2c18fdaa04b06341b041778bf205da3c2c60f08261e148124d4fa48e353a861c07322f5353e800927b09d50d8e0c8877906c506e60dc82408df3052437c412982521ecc627412998a22c8c09489859a9e313a094c12912a641bc4c250ad861e04f41a0505f8f0a1eb2812c71f0f593ff64ff83a1160d1bee1b68fc68df302e410a46338df618cc37c43b7876e106a7b9c60f18e91bf637e91d09e9f3ff42ba46e3896e1c943714dc3a5b64a522dcc459094d0d661ac85b9046d36be12c83429a8b02f47de47518eea400a16fc615223d04a60948c4e853f0f8448441298f6604a20c1c7070bee3512094c183074e0e341f1831902361d446a78c0d17863144583808107f6106c43687f7053e29641f9816902522c8c4a98dc2853f0f8c5838bc307f6106c436883710d2203c43388431a0a24ac4848b470172308c1f882f70e0e2de4139829b04b20b4c14f82df1b5e1c540778dc291d3185438f88de825302040928129017213dc474822a9c93019403681fa99ff07bc1214b6b88b213aa5acc2571ff1060e0c187b320491c8639080ee848f06ac1234b1d89863dca53ac5bd24a116ce3cd82a707b5060e0c185b286b3081c7e0884306b2216a474c5fb18451f663028f4e8b671ecc62843b9834e466a0c1cd4f0e3e060c209905e830703bc6e181830b660ee23ebc7d7103d16ce2d98b5907c643722d9c16907e603bc1f188691076046c67f8615096617ec86143b99786046c18c87a10ea2060c077900316b20f8c08d83b9163a2dac53a8a2d017617bc68288e9101a203c27b8fc110d22dc4118841b0c2a12cc88f835311be0a1472443b98b660f8c3c98a9d168e29641038d05101a1f6442183b88b672d641f188671f8216cc8568a589f870684922436d82260db20c1c18320053afe7e1823485bb21344218273072a0b720c1c0ef16b20f8c6e190f102d2060c7e0886721b9060e4b0895d07e23afc30a87810efa1eac92b83c90306438c1a050f181de2d641f18a590bde) (q (ReplayFast.packedGroup 6 0x18fe864935e88c7118c9ac84670c7e35ec3a6d01f0d6f17542e1822f266e135a31fc46308ce1234247863f0d6e0a446b982510d12363c6a546b79ae6426c3548da121361a2c3a692b90d6d1d3680f84bb18f20ab445f88c90d6e1ae636d872f0ded1ade1178d9e8c7f118c21384670f3617541ec85cb0b86094433086b91b1e414c6a58d73079e0f547b091ed267a0cdc29883831ac24bdc6d9463d88c64d642338c8918f631e480f863d0d72198c35b8c8b0e0e2c3231ec46318f6426c3548c8d08ce47b428d901f09763d8418c8c79055a4d64644874d0c7a18fc64084890e6a32142988c910ece236446586f726b91d36128846318f61a246c78c7321361aa464685cb084e170c3cd85d507b2414c64a935919123204125846723da146c84d868b1ec20c642448c850a6232443a6876711aa22dc36d935d845e322a231c4270f361e64128935d0cbe118c9ae935b08fe120c24384671902094421383d707aa174401f8dcd04da36648609155028e008c0649252a6bf45540fb8344a6bb4d6c23f8487085a119c1e783d50d0e32049a18da3007e01ac05190c122aa07dc67c8cdf256a357c6608d4aa6b7348c9acc2510cfa0c7295ad137256a31d29abc05303a247ca9aacfed06494d4e01688049b1f1e6c3cc84271b1d34064648d010de94d4689d8088a2031e643cb86ad0ace1e1a3e3c667090e44020c4c1890f8d1db63cc83370ed945a68dd9168a36746cc838431d8f361e64213831ca69f0114163934d825e1e3a9a5c13d03d2070a9a4c42720a54d1e3cc876a830301340c05345804e048c04344c3898610d28f9c48723e54ae633192b8a6874d0c24184891ae54d0e6bb847f1b314d069a0847308fe35c29a0cd8908da35ca99fc4731b314cf63328da2a6771a1c3b5509b8f361e6412884250d12197a6c2c66b0a3a12f421849998cce19946c2450d897a19b44cc850c88a7199c236909a800311a425e866d08a6000421a53318cfa0b2413551358e661b6c15a86f68caf1a4c32b4edf9bca0a5c1488ede9a3f00f468f41df829e077c8e5512b8be642aa810c4b32041215e19b912a8fa30a1c3e8485580ce00f489a43a386a60e8c42a88571f9622d242bc85710aa235c7e593308c6f18dc3b3533981b6135296cc02b25b14cde1638c78a66b0b1c7af50718d3a41c2999c34d21c54cc63b3863722894cbe7708ef5051237a27f0cfe108354cb63ce8e029e933d247008e13050e38227a4d32d05260a347a4532d9ea60a247b4528b802e4a2a7e2c5f10b2e3f1293bcfd721f608d2667cccf21f6285a91cc30d074e48e2939c06f2021085e2f68216914b0a5c45240cf8416033a599c3e116653a4e2028e92a26304cc9394fc382be3f0a314c5f10c510c9e01a8326821f043c898520b8522482a683c2911a0d20be031882e829710740a54bb180da2ec27f2c41d1fc9463603a927696ab082c19a918d1aa9101e2038b54a65715a498e4b5b88020ff41fd8b5a9c33386423f8e32a65313b425c80eca64f0fac10d4b3387d62cca992c015001a03b2866c15d21994c8e342844ca6430ffc50b411181e6044298fc5cb0baa13b22bac60f0ae94c7603a846481cb005400680e49b1f1ac432f44cf899e363a681cd03088d405e32f82a7202d4c6e3218464a6330fac10c5317a00a0bf298ac3c91f8d4c4e1e483bf06854c4668d83b0a61f130c728530d8b9617542734b3387de2cca0bbc3f302ed059628a81649a37083468d530ba3da0b1c26a530987c2086a983c057180d433628b90cca1a3407c222903b0d0a0d1a80cc67f21a21c42101c20320314c1633c867d06854c0e33d844a8bbb17842ee8be4a603012c1a352ff8ef22f9a681c04d1a0531a61f58c68a5ef0d5456252c18c8e4b0295bc4bd0cda4ada5acc3f316b20d141a182512081381e94d80ec81af035c011430f8966381c88584e682cb0c3c0b24aab88122aaa95ec64b0cb21c42866c30f2199488632192bc9ea301bc7a851c7a442161c2c68c0a9fcf471c7704119801e003408c4bcd89f62f3258ecb1d1efd3e5e5ed8b31197e290a7b3cf971f4a11ec71442dd87fa0b727a8c6151fce224420987ac9e8f3b8415a8f0c9cdb1a042224d8f8d02363a720c3c9077e0d226ffc03d069137f654592f714d90c56209877f062928a61f083df07c628a24c6c98d1bfa394408e8dee9bfb047c0908dc69b9b01ac01f80a09423206411a498d9cda39040918dcc930729c44c180bf017628424c1c98d0182260a6aac3331aa916463cb830d0b2137ee6ff8f471bfa0a2c14b8dfa9e8f37fc14c828f1bf537f66fe82911e8937fe6ff8f47050e0a4c6fd4f479ece0a247084dff9ea23d1c1468dfe9a070fc4023804b1a0527e661889fb0b0227e2976d2ed17cd4bf6232864f0a3115b62b684e297bb17842ef8bdc9ff30fcc1058fe31ff20f6a97dc64f0c861daa8a5c25104ae452a48ac0db1229452e32e864b22954be65f1858917a14bde1ca8a808b1727b42c58be286bf100c1af52f58bc2177c2ee8c18a5db16045f1522193f616144f8504ba442412a618c5870b1630c2975c5fd0aad361e00a8d86a5d34afc973d0fb1a114b8608392a685af102410382d6a5bf12cc06e902aa5b710444bc46f1820e42ea1ddc0c10de20eea96bc409142d493663c9265236b428c26a484d831e48c450b435d9ade) (ReplayFast.packedGroup 6 0x1e641e3879707aa001c5fe84a5095200fc34582f107060194098872b013a190c2d381f3209609ba003cc850e22134c26886c7000e113c2ea85cb0e76354c148828f1916359c1c184e88e231c44642800709a2113c2ea85cb01b222ac4908925269e3294148828f18be0e0c653492587ae0f3c6628c9705220a3c1638c63198e428c0998b5501d5248622785d50b964b92455c44f0baa172c65a8777808a0b1c9a684e88e231cb46428453089e00742ea85cb0e2203643bb8db51aa219b43e2c87309851dde229801d0a051c4626886488a071a4433385028dcf017408f888c8d8f1e6c969445389a2113c3cd84531af619f43638b591af91b1e2298d7b1ae6113c3cd85d50b961e5c363872d0e66360434f872b05e213a2363cc8508a635ec33e8d7309a21e6c3cc82510d3e197c3638cab09821d144a446c788a64cd46bd468b889e175484644539ae6134400e869108a6332c1878885118a192430e8d7c8c931e6c341871088a7001c22786491aba0a3c22946498d6a001c227838318f60a44229cd4905e64c321c1c03f00ca04c446980a103ee1292187c05d22d5001e0038d1481b30bcc27440918d3e4c32003c4d1061e323c048867d061e19b400380370292134400e825101b24d1c28d9115086e1db4438887b1abe41343f28383190200fc25190c1134e33e44558da48707015c55840d982921e6c3cc85c30ba2150c6d18ae50a462bbc57c89270dda197c3648af481230c3c00380370292134400e85c30ba20244343854307061a4406c8da30a462be457586ed238103664028fed01b10e0e6ce8db9097a148c5754091861e19b4003803709a2107c00e879b0f321e5c12883830122367425e8af1124a248c579843515da1b9c32f88710e661a2c7e58db7116e41ac3538d511b7a1ddc87a409187060c3c2688091097a1cec5764091861e19b400e8d17195e02442614383861e19b40038037003a1e6439683830d221b048e088bf0a36148c7fb880508a50e0e396830f0cda001c01b84d1089e00743cc82511b3a12f456d8925086a12a443a803f119609b4156911d0e3636da187c00709a200743cd879904a20c3c6cf86830e121cb41c18d9d0d22470428d852308a71dac6d143838f361e643e28ae4861f0e0c187800702920e0c88a844f003a114c35a84a515ba147c2918db088a7001c0a48383222a1344227801d0d8e32542918add124e129449089288707001c268801d0706192422986c7192a148c56e8927124224a46da49218f361e6412880090d0632d432f86c90e111b1e25f8aeb0a4636fc64288831b71114e00383830c92007463e845326aa3252324c79926750e0e003814909a200742e185d10a8619242e585d5089e139c12885cb0f3217543cd801d089e1a1c490876d09d20bcc1e7879707aa1b1c5808b150eea1de41c18ac4924316642cb892115b62b8432f84f915c61c7427346c78d0e1e6c363871185921c42363c7971b6a1b1c79f46498a3600dc333843701233fdc45f8452800f134468e8007097e2bba003cd1d18da02442688c8f000d0366348873b237d001e06c851b003a2c2c0048cb50d22001c3244b0b961636d264acdbf001232ea06cc04901b2323e25e8aee980f0b1c09990a88f8b1b243e240918122347246cc3c70b860cd40f888d502fa04cc11444c38066130a048cc6d18fe12f425f88d901212d663848741261924a633e8d17196d236602480d98cfa345c06c47c59252197a06cd26f196d024625f84bd012203645ac8cb518be015c3e2845281b321546034091897a12fc06c8049089e129425481f311b2024481f8c0796b232740308648812312fc25e804901220274027864916b300246934649980e32d2048d1fd0092170c0488649191e09b246cc0490b8648740be817f191e4a8206cd1fd089e007423183350d0648746df8cb711b2129425481f511aa03640be4091878e170c0488b59018e08a2000c8bf117a3fdc8268000990b113c9864c6d99be31b463fc4d115dd31b625e84bf19ce002464d4b0b8d22001c60341d583aa3d5a573c34d0a8e1fea31ecb0b0c792b663488ce49587015c0148ab183ae02224ccc9990d22435a46ccae715ba1d8c55848d5807e0cd40f892a102fd19460f785ae8c7f22fc43b430f8d0e0c3a31ecad915a21ec456b43559aa21dd41e783d51aca0e0c14683551585134e3cd879705da46c2231c04923b90c3e3cc91fd222a1daa00ec467003a0c3c80f8462861f18f423385cb09a631e484d91ed0d3e1b54383830e89a70074231c4631a3231b42378d1489a317542e184d30012134231ecd2308c6007463f8c8108f6362200ec01d00ca172c23185d509d1007601f846308ce028c00e84250c9219441378467078e0f5431e934126be42f46c88d7b08d2367200ec467007e028c1e383d5003a235431f8f60803b119c01f80a111b200740518463078e0f54128863d22aa07dc64280c9033609a2642c03f08ce17541eb80a124aa236601f846707aa17441288023028e2356233803f0142118c31e8c7905f61b5446a88d91b1211dc6ce48d9891211c46c848d59b1a4cfc6d4463d8c7a23546c684691b31235623e846b1b1118f66b88d7308e235da231c46707ae17542e183d50ba2094421384630c7a00fc6e6806b26b61b44099813109ae02dc80f80232686051e8609155028d))) (q (q (ReplayFast.packedGroup 6 0x3a0231dc4271a3e008c063817888a7276455b839d15a9109622984248bab004485a45cb8c161e921b9c29306e5170e2e185cb0c55130e20987aa88533c047a082db1cdd109e21385d50852139c261860912c117564a0863b0e3e17523d1cda72641130e3d185d5098625ca3d1c7b112d91dde25f84bd1ca517564b387770baa250a3bbc7bd12d91dbe78b930f1e611db606e900a8ecf053c10b43bb87d60eea082c10521751d960cc855a83c7472c0a781e28e9b2224459472b8b0e1ba4990471185123b9a374c8190c451b262048cce8987109c214861509851b1e1fe841a8a534afc44b85288d6f10bc78b46b388324a92347c5fb25051a2e2378df28c930d240fa83428c7b449c997463b92e61ecc4b645d58f7a25022e8c68d2571154630885d88a9f18242ec454d9022225429344d189823c72261c71f09cd10e6291843886d71fbc23f891286cf0dac1b3445b917e232446b86f70c761d9a229c151029a287a212cab31432053c4e743d980d2454a1ebc05102421234043437780a60dda0c3cfcb209a061c8b743d58e762b8a1c1c6690d810dde01581d1052602221aac66d098502460488a6c85c70b8c75885511e590b8e2a7854d1d79051e09c904e81b3407c06e8c7881231aec550401d88d221cc8c14007807210da002cd1d000a08bc69380052136024400286b723ee4cdc3a680070baa172c00e80d906aa051c17184aa86ab001435b91f70e9a172c2e1876f000a1adc06c873d189226fc27d8c28828f1b9424f853118be3224260873b249230aa06cc01d0dca17542e5814701b21d220a3c005003a426c0a386a72619051e002801d21361a24212879904a21c6c359401d800a1adc8fb93370e9a001c34482511b1e124424a8c7306ee317c6448c7709820f5a003c6e5000a426c03d801d000e1d3436484ab0d521d22003c01d00f600147b0831921361d3435b91f706ee001c399835509561aa40a343558d3e1a843528dc51b5a35ac6ab81dd11cd001e00e80050d6e47dc1bb874d000e426c344842504a20d54048d35901210d5603d879b0baa0f642e585c30956363c82983551b79001e00386b5003a01ec002909b08b612aa1bbc0050d1201342e185d11a510076002909b000e127400e86ab06ee4cdc35b91f70b4614c439e838307aa0a448b08d5887ab1cf465a8db909821e7461543838f2e2c4458787b116090dde002801d0d1210943cc82510e35051e39d87331b6d0076002800709224c32003c74d000b1a2c002902d00ee1ba2002c1470d164d640028d1d003a001c6bd802d0cda12f421a887510c20ddc39e850686ef1a2c9ac80051a3a1344090812319a24d3c65a4007828e001468e84d1003a1e5c39d80071a920a444c888c110c231fc2608cab269e332c090850b0c3618f2003cd1d028e1cec345800509a2007425e93531fee22fc4c880070532351c3b6861d0d1e356c8808452800f007400281471a3a1cec1bb9352800b3474268800704a2001433e93591ae20e0c6c984bd261a1e6c3cc869f129e197a1c1c00726b235c433e8d1d09a200743cd87990f2e094400486c7070632b46ca84bf129e197c35086c90f46365a002c0071a3200140a3c4d10c92349a002c147000a348c68a806b07aa40b4374d0cb05d64c7a343c1f7014518fe3958d8487ab34ac68e84bd0e76198c1ea8d0c88a735642e185d10a76353428e879d18310f56268869307aa0f5e1478aee87ab09443cc879b084e1aa432f86871a3a00741ea891320910f5600e803700660f54489801d0862146c1eb851d197633b4374813311a90f5e6b088d919c50f56035849922aa37340998c9a800b051c2138d1d09a200743cd879904a232246468c7b0cc61cec354841d097a197c3438c9107ae317c1ea861d117e22f47fb88d7100a0c94218800518ce340431d83c718e60b1c8518319066a1d9463b828f08a50f561ea8c8887af1cec33187ef1fee22fc35e83d58d2631cc1e3c0772195051e68e801d028e322463d868d078e317c39587ee878f1c54268934f263d051e38a83d70c860f1c0a38d14878f01ac2ea8dcd08ca04c467b4147803a34741eb8687028e1a3424c83c7003a3474388863f0ba2170c29d84bd0cc600fc39984d107aa23247fb911d0fde21941568cbb19da09a4603813311b23354075463f8c7e3612388cd1d097a1a34331801d1b621c44218872b9fee0f1a388c4bd083a1a3433187330db6007443b88bf1fee3404002880487af051c01f826d058e00fc13682ad0cc6347400e83d71956130443b91d30d710f5e01f826d055a1a343318d1d003a12f435c88c9078f22fc30e4147807e347439986db003a35ec33684bd028e09b468b82ad078e32d20a3c06b007e109c1eb83d50ba2094434387110932051c6e680230266494a388cdb91a3a35ec25e84d10b8617446d4853b0a3a305a380c0670e011bae14880550cad1ba66ae8d611ada21948fe8cda8c7f3fdc31f468b800e3462269d0551fda410a229c453154e246c37488b688a71bac3798923116d0f1e44e84c2800f34746429207000d0e0e3cd92ce800f114c00384bd097e0e0c39684d1003a19246da8cb71a2e4d3c3438cd313320c3a1c1c4d1089e17542e586c70eee32da003cc8508a6134438880070d8e36d4336801d09a63544345934f0f8a32d2003c711190a1344227801d0f36) (ReplayFast.packedGroup 6 0x3cfc39786b9093e12647908f2d1e6a000460346b9852a3bcc3688f3f08ce40547a084a5266e31e443b8f351caa0ab445f84c111921ae2252cf390d6a3c8464e84a4996f01a401f890a99571a44145828f1de63c4c01f86d1014e3d3479f8f431d7a14744d68f5710fe073c7fb8e9106aa0cd472a82c71ddd32762338f35193a3c04349828b051e3bcc78986d1014e3cfc31f8f42993b01ac3339015205a3d0416a87350d1a0dac35e8e55117e22f44708ff7119e219438b8e910db607c479f8f1300120a547794507897a460c43a911710c22c2c2834c95913a0dcc72a8c7f97623a4263ec06d00e20b8a636c1d903a63a445d88ebc8df317242e38bf10df24022629c51320412c16120823f0b7a2c12576c02d090a456a559c011001a070a558c03f2309209e34f867d22b119be260866f04ba209c89a45d7853247e202fc05f0bad2aae0028fd8925300144944439806e10e2553c29926ad1ae633186b892df17fc6294955800a47924a8c00523511c0601e87009297184c63e4947894622aa187c473061d249600290b2876b19f4492431f87ca0c7a10ec3eb04390d961da8364829700dc0a545d7851e175a49bcd8721e124d63078ab0926339b4681492f8e362bb2496c2c9261524662098ab2921f00146cd42d185260b42485c0052349241e0028d549207104c55348ff8a22166463948fba1ce31fc85d48f987fe2aaa47bc5f524751f5e2d4862c856f1dd415b46b789ea1ada3b5c59d208d197627e8d45053d196663b80f30fad095e0f783b084ab07ac0fb85768043004c010893104aa18b42cb817b04ae23e42cb88fb0c9619743b58e8e84af095c32589310c5a19742cb876b04aa0084009817b04a20d241df88f7071a19642ce844b0afe181c48583e1194a25543d48567121e240c4a3814f1956078a47bc64b0026008432e825102f640ca12ac9311232192c32e876b1262241c4858935071a167c30383e111fe189447b8255129631a4496865918da106a12ac3e1125e0fc48ba8254926b246447d8c9d12aa24d44b78c950b6a24da48cc59f215d241e4838931121625a412b8c9d12de24d4670893706120e3c7f9919f12a923de1fc83ff080223dc95289331231241e4b4890707e2243e48587b3121e25ba498cca511fe194c32e90032512419a487c92d0026007c930894b257a03b40608cfc91ef0ffc1fd83fd121e48cc49847a387fe1e8a32cc25704a2451a169c50f0a5109564a885ed07c21964325825504a20a7c10d88f701720b4c17d8708925f24bc6348950920f095c128890692c7182c31249338c164a32483c34102e2452a482c59d0c59077e0c681de91ff25a43de896291f3241447c88fe920b2414483893291f725a447d8934996b11fc8be48fb8ec6255247cc8fb02aa23e2483c14d120d006612980190042095c0df921f038532be76f8de51dfa0a247754cad86123fca482c14f02a2241262fc603031e317a653cca7195732ac75184811d3932ae23784751d3d329e6ea8dd308d2375a190c321208a076c8134ca592d21ecc4b74c9d8f6625a2388c7111df1326e18492cc856f0e3c15b4c978f02319a64ac38f20bd32460368075230d323e6478de11da2075c73e4c8f991e375c0e88e98991f07340e58e0e9623197c588869f0949039e00a800d01cd320600a800d190132363068af49913041c8d34c63882a318a642c1850461027e04f8de8990318341dc8101048131fe07d842698fb145c0da857698f71e043be865e98ef17fc0884c7388b215d2636c8690292203c7eb4c678c221e92631c60d2272109c1214c5f87fe48c411a484b8bea212a294c5e902aa14a2615c18f232d1c9639387250cbd3066240889c86df0dbc6ba47f980560a2402a92ef22dd026687a87f91961024e04c80930045301e348866708da1af221bc033086d2ff63338055052248148f94bb1815e010c2134b59890a47a2587cfc7160b0efc1144ad3960a2c3c56987bb15ad2c3e3e087bf161d2c165848b050f7a2b425aac0350d82470445f81511d51001e33a851f000d23660e588d896231b7c354865e96173cd473781211bf12bd62f9862a942317fc508862295e7185425b872509d92bc635582ed06ce09fa213c4271f912bb6213901695c3109c7fc4add884e41020d9c42703652b6e21391d88773109c1dc4ab3884e4a02558c42724591c6e213871a954f109c8cd436d884e0db2085c4270215287e2138d409433109c92b49cf884e4aba0b7c42702dd1c0e213870282c7109c0b1499b884e43e2064c427019126662138bb092e7109c4cd42a5884e0a9232fc4270cbd008e213802292db12048c149678d26015433482930056259c8b7896d01120e4c891920292db19a487249678d2619a4149900e92c30b349a6494f80aa341c44b49498966407a31bc6650c6e45c24a1c12120b525060f48569092214cc2d7492980923fba493c07304760dec8064925807e09ba491d2f30c71248692784d7088d246e0308ce891eb010422348e785da4002448c891070a09f246cc02b00a6022246bc13d03ca00f445148d58e6a0daa460c2f5014122ce0ee88f4915701a48aa489d999241849a2489780aa4b62444c2eb1f7d195e16d805b0cad21ce09990ea90333f7c43447878c861e1a06bc0ab19d5032e21380cb01ad204621380d3231d1f167568de90396)) (q (ReplayFast.packedGroup 6 0xd404c8041093e43248c581f72302028c439891f1e8639bc75e804f1caa0c9c055814687ab026400d8f3d064208ee6fc804104750c8600d86eb1e79028604c801b1e7a0134050823b04f31bac6fc423b88ce07dc051806b1e6a11cc79640a1809a49bc344826d0132006c79e80a1052237e424f905721d64b7c80f40a1809a1a241368d3104de243c9378f3f1a2e39548f78f430132006c79e8e91014237e424f90eb05f60f5479a40a18cca015401786c304f222f4462834d1f961f8c13b8089010e45b416a81c90396046c7378ebd047606f204cc01b1e7a3a446988f39013237e424780a11e5a0c8478983c708b63bcc02691ef15563d0c78086650522457222dc01b1e7a028479683c71e7202646fc848f1d2219a414b845b22ba3c0222dc01b1e7a02646fc82970cd2028479683211e260f1c7488f39091e00a444f80771d7a432c81680531e820bac79a8b0b21150f1e349868d1e020f1c7a0432181423cb400d8f3d1e7202646fc848f1d220a6422d8ef312ce3bb41908f010d1a0d344738f4088b7006c79e8f39013237e414c80a11e5a123c7488d3115563c0434984db0fc623142b286311e7e1cb41648f350e6a42247a040a19d223ce404c8df900363cf4247805701423c4c14c8255a0ea2b0a050c01b1e7a1a447488f39013237e40ec848f005234c40508ef3009a47bc7a186650a4223b47ac82911d7a3c04039890a8143076445240999e72026477980a11e5a006c79e869108b619a474882551e261b7444288c50d861af41458f01202a1f367a086f78e6a3cd236ec01b1e7a1a4402089ad1d7a3d3409886339e6a0c3c7374255852a3bb2050cf3901323bcc00d8f3d0082116c24a80a11e260a5457240a180d6028409880a315ca0a2c78090151ee631d42c9825488b7006c1d28f3c81333ce400d8f3d01320e962448f3481333ce404c8f2d092a1f7a04cc6d11e7e1a2468b8e550f9a0104137831904da0ab400d8f3d0cc63a443488f350e76026478980a71e86148422d88fc81331cec34886631a5e34cc0ed86bd117e22f446188c91f96413442c86f70c66447418786dd1e8239bc1798f01051e43d41d2834f07c602623efc6d10d12345c8f69063203d1f362608f348e6341cc780470d8a6247b2375c48d1e6901e63ff8c748037006c03c86eb239a46e237dd1951e811bae33d91ae8cd711d44a14079803601e46fc850b9a6a34c4277912880f33ce400d8e910052076403c8e6f00a201ec79a8b0b091602143ef88610a2a3cb4882872d0c42142a28ac051010a1f6c8269073232a3c048768f4080f33a4479c81d90052006c737805100f601e475e807500e63cb47808479161641da03cce911e720764014801b00f606140fd807b1e72056477982b31e0201e41448493198a274a159ce6f00a201ec03b8f2d05c62c2c23c914082b3003403d8f391cde4cd472a811d02b215e4171813512fd056699a926f0926478c8f689492055006e74882b300da0194038806f1d7a37e47968f01039604e401485151de6006c79c8c7d08f21bac82c9070803700349658319212a0ab49378f3f093a006c8f6901f104e3d0c28d84bb1e8219ac3988159223a232c3fe42b385663bcc02686fb1e7212748f6901f24de4cd483146fb9a6a34c41598ef30a023cb44aa8f011d220ac46fc802903b211e48dd86eba66a395402a866f810a048c79a4501809a124c81891e30ffe47b2159ce910566445c78042b3856237e414486eb1e5a124c2728f411e6a0acc0978e550cde140479f46eb806a3cd42b9c69d056237e414482b308ea482228ac2b11bf20a24015867b001a01b40388ebd1e5a362c79c849d21e6006c2258e911e86146c0e581391d2d13367328f2c8567082479e82b11bf20a2401580550cf634d415984cd092612747968f391b163af428a8e91009604f43758547236641c422a834d110e072480687e50476184c9a285731caa1444457844d0df605ea375c2091e7a0ac46fc8289005613342498f2d093a3ce46c58ebd05661454748813d00aa34c469a86eb0fb64d140448e55039231b4457908f038610447f146eb84123cf41588df9099a124c79682b31cc914561048f3d056237e41448f3900aa45a2266c2091e7a0ac46fc8289056600ac02a867b1a6234d44c9891d0246395402380af23fe112c2248023099214542ec860f20623cb473287db104602246368f3921e614c474883271e850ace33d847509163cb48d78f38856301940988e948413253c72a8047015e04bc1048f3f0e760ac46fc80650566119c05042b380ca04bc023828b0d2619a436088bd1cca332c79642b1929e395409780af04123cfc39d804705161a4c33480f11a5e34c469a8d3300aa00ac246896713221bac45f88bd118a406c7e587e3111e097c8b78089055a0acc158830908061e3c42387cd24161324266885110d21c3464d841b1e5a074c0c88f390922158c5e7494f81e234bc6998cc71bf20154246812325ba253a663c065026201046678cd1093e234c79c828b1e5a11cc6638f1303d615e4171862d0c422bf2668c0410141331e14586930fa23bb46634ccf808204c40328ccb892a0282663ce9103ca3af2662c48b1e6932ee2408f34993b3c84573c4691e6921de34e806311ae20c443f916f15ce41c235cc2991bf1000680a8f410d1a3c4c14a8ef30da2) (ReplayFast.packedGroup 6 0xb8c0e9935080f301e4780801b00be3cf48798f3908f200ac03d903500e63c4c0ee91171cde2c2c28a40799e6a00ac00d805f1e7a43cc79c8d8b0d3a3af43358e6f00da15ca02fc0a100be3c0403c80290d6a01ec00d8f350956022c29991f71de5028602f8f0100f23cb4014846700f6006c21e8f3501163bcc050846300de01cc7898e6f16163af4187905925c5022e02f8f0100f23cb43488297005619ac737806f0141017e01480cf087a017c00d808b08c63bca045cf3501161f8c46282910d2600a4233873f0705033e04587e3118a0a440148467003602b47a186652405022e014846700f6022c77988971e6a0824585408b80be026400d405f85221a4c014846700363c4c4b38ef304a204740678e55058e09c47a1866522e2017c45e8ebd209a2ec4233807b161641cc0458f2d03ba124479c411d8d2600a4233801b0fb61f8c7e588c50a9645c475e8f43027a02b413880e30301033e02a846709b501e603b80788143006c0258d3101420a6414b8f1312163bca050c0a121963d02050c0791e5a01ec01486b50956015c00d85331e6a33a48ea86631caa133c79f40798052119c6988f3521963d04346873515563bcc14b802b070623143f183d71cde0bac81640298036012c8e48f430052028408e8df900f23bcc01591d7203622fc067924f1e7e1bac31880d18e763cd2067c0791de6028400d91c91e8600a408e8df90056475c80d88bf1052236c191851b0a6618dc2478f3880f304746fc80cf04a6006c8e48f43014200a4332804b1a6234d48f6901f0a3614cc03c8f391e5a123c0ee86911eae23b44f88ebd004e057c0b880731caa008c0688c70823b033c00d804b00d20474779868923da09bc0b880a2823b047479c80cf014200a400d91c91e860c8c0ab851b031220a480d88db117e0e9431b4189803647247a191d7006206220abc01b019e00a4025924f1e7e055c12e8189a26239520abc01b0096493c79f80cf0052406c45f85d1028f40547a0411d819e22ac00d40cf803647247a180a10cca3c0408e853323da3bcc0a3805f12ce3af46fc81e5019d051e00d811d0a6647b47798f01014200a48e48f43028e37e423d802b1e5a475c4a088231d7a3f2c2a541479e02006c08e853323da3bcc025924f1e7e028401481f3019e3af42a588312036097472a81330149033e025844b0c9604f403380cf0045047679c83a50239028600d8f130142026477940a181423c4a067c04b2076033c81f40a1814237e4375811d80522b92050c2490052006c02583d9217e454c0f88f011d7a013c032806b014a39bc796841f02663cd472a8473061e02ac01889d310fe06248774029803600a478980991de60a5c1458df907b23c0204cc68908c500a600d804b05320a541478df91de63c04558868923da05c4137401b80363cf404c80291e26055c0508299052a0a3c6fc8ef31e0201048648ab10d1247b4136826f00d20b1446092391ae902860508f2d02ae047475e8061028e00a4789801b1e7a3a4411d8f430bae33046fc8f01202a3d046748f348477055c0508f2d00523c4c04c801b1e7a3a4486485311bf247b423d8ac3104a3bca0abc0a11e5a00a4789809900363cf47488467093e37e414c805704a9047608e81478132006c79e86690cca3bcc3868f42823b028479680291e26026400d8f3d1d22175c8c08df8814302840148f130132006c79e8e911a6234d4248811d1de62aac8f68f010a6214bc295828f1e8619946608ebd26561aa42718f41085239bc02d8f3504ee1cd4463411d8132124405080291e26006c79e8e91006a19a48228295203622fc08e8df921923d0c35f81471d7a33040e68f0124221ac49994147a6561aa43e6411d80523c4c00d8f3d023a3c041908966823b00a47898e9100363cf4822882b0fc602646418ebd0dd60dda050c0291e26026400d8f3d1d2234c434886930d1a3cb47808f4109222aac6418c75202a0bb47798ebd0a8e37e4800904500a6072c09c834d02ad00a600d8f3d0052013634883c71e5900a604c801b1e7a3a446988d3501423c0411d8df9028e00a4779804d0d12468c555890b1a2e09b4796806f00e6395415f847b1cde3af4578811d03961bea0a3c09901423c0411d8df900363cf4334829707aa432c7a08279028e12447968f3500ae33a213cc01b1e7a026411d8278828f02847808099047637e41ea90cb1e82006c79e8297028e39548898f3f0db61cbc3348e91006a092448f8383117e406c45c832704be1d2c7a183190d0a1dc21eac01b1e7a0a5c748803500de01dc7378f2d0cd63cd211dc041093e07dc8c2414781423c0404c8e91028e3d0c8648df90642159446c916d1d7a39bc7318888828f0284780809900363cf47488327104620040a3823b08ce11ec796889f226e31d488c8ebc828f3a44193901b117e006c72c8f3c8143006c79e8e9104960284779828b07aa051c6fc805508b6011c72a86bd0a423d0a35ec45b008e395412580a11de6006c79e828b07aa051c6fc805509b6159604c853100363cf43348e91006a1f743f1901b118a223c12e86c1055a3cfc39690d28a430c9c41587e309b74d1479a445b84960284779801b1e7a0a2c1ea81471bf219a4748845b1e862374193445b80363cf41458e91006a026434285310896124479a8f2d041219ac73741479d22))))) (q (q (q (ReplayFast.packedGroup 6 0x3af4029801b1e42120402b80271d2200dc04287dd1fee0c947a1805f1caa215c0148ef280bf006c79084bf199210cc779851b066e1c4a02bc04f1bf2009c74881d703963c4c81a8ebc809f006c79080271d2200dc698892500d23bcc80882d5009e395488b8e6f01563cd425f811f202a3d0402b80c5056a3cfc40384670936035c7964057897e19d43f587e9119a21d489a8cc91e7e119c403404fa22e39bc01d8f35009e015c796849b2261015e75e805900363c8469889251de619d435290e3069a01a40138e91089e11a402f8f3909461a1c02b80a280bf0b8c7f24057804e3a4435281fd00ae128c85e8f42809f00ec00d8f211a62249477986750d4a438c03480271d22484c796846911c207b479c804f0615015e00d8f2108d20c94027c871209a443c0a340278d4a094c00d8d311a6a009c2a3804f1bf2251c03490e3007a473c79c9011081e0b8c09e81e50e0232641ba802313323f1c15485c70b7a17241ed80b7043e18ec19e903e809f3cd400d8f211a6201ec0168481009e3af402980571de6477c49491fd1e2601bc7a181d1161619c404287dd1fee10d402ec4bd097e3cfc0048e5480af006c7908f35090201ec37f8f3f0e7a141a027cf350d4a094c698813d206a01cc8588f1312520b5402f8ef3009e3cb485c8f3903ba01e400d8f21090200b402881211832022472a87db00861fb48a88022809f34c403989291de640d478986a52162017c09e801b1e423cd4240802d00f6094c22780571832325472a8e6f1616010c02e8087094e1f740f488a2804f006c790802723be3bcc79a808b202240b402780691e5a37e4237845110fe3fdc014c96d0051022e00d8f21004e477c7798039206a3af40458df9128e0f640f88f3908ce126c796806108a221fc7fb90551e860ce41d9408b804e477c77980791e6a048400d8f2109020bb47a08029097a460c399850480bb3cd4090801b1e42120404c40278d4a006c7908f13004e37e402e91171cde3cd458584810116017c04cc99305f2201c1768ae31e7e1ccc7a0408b80363c842408051005a40b48588f2d1d7a07448a0405d804e37e4789846700ba3cb424b902d1e72017c88b801b1e4237e40ee8f3516162d6443e87e080bb119c00d8f21004e37e40168f130d4a015c02e927321623af40e88b0b2281017688b8f13004e37e402f846700b9017e6988d3505263bcc024909525960ba419882a280bb37e402b801b1e4200b4585913b010d009e1298069007a404416a802710aa04f438084670936008c08d80fd1e5a02a4737805d225e1142013c06920221a94871840f1a6224947798ebd21fa0e14013846709363cd4796806100bd01e688b8e6e80bf006c790845110fe3fdc8c180298dfe3cfa013c03d04a601a435290e30626008c1e89011081e34c44928ef3128e3ce400d8f211a6a22ec05182f5004e3cb48e792c71336494a013c44f08d615e456f8b8f04b62cda00dc01b1e7a009c6fc82b10a15006e02f8f2d004e37e400d802908ce01e4779808b11021fc404c8e6f00ba02d403381e50e02238408d8e55015603dc1168c99201a151c1a680a11e020a2c8d940a180be3cb4348802908ce026473780271bf2006c05a870102363cd403380791de607944708e5501560cfc16a805d0cd240541b780a0816b009c6fc805f013202d48ed8f00816b017c0138df90052127c79c82e31d7a022c44288c5110e20d403c8ef308ce3cb400d828b0a9646cc4688f13069a3d0c0f88339075d02867a0800119d1026603c8ef300be3cb40138df900523cd4334801b0096019410481311e020274380901503e23af47a080011235022e0138df900523cd424f8f3908ce017c7968691003626b41878ebd1cde04c438040798052119c02f8f2d0d22009c6fc849f1e7201e475e89ad110a231479a861d045e3cfa03cc689004e37e4014846700be3cb4348801b009634c469a813d00ce079481180a900f23c0404e826d04de0cec08d82a506620f6c1bd89271aea39bc16a833e80f3009c6fc8029003604f40f280791e861994033846700be3cb4417828f01323c4a03cc5391059017e0138df91a6234d4277849500523cf2013cd311a6a017c79e80791de6022c75e80271e5a01d428040278036017c79e80791de6477c7898d310096022c75e89511e020a3402a824b027a43cc79c81dd04a205246978d351a66107c23c80a11cde01b45d884271caa02a405a8027199a1f2445984550fba1f6c2a385490fce3f2c87a834d06a20d3c0e3813b047a425c8fb84bb1e6a048c06180c507d60a841de40a180f23bcc02f8f3d1a62006c025808b1d7a2544780869d23be3c4c14693351caa3cd4013866a8117006c02f8f3d21e63ce403c8ef323be3c4c0ee807b1a6206140ff808b1e5a2394780892900de0562045c01b00be3cf487980791de6477c03d818503fe3ce478981dd0cf6012c6988d350926140443191e32392112c00b8f011e86146c14683a3063231c4071817880f3006c02f8f3d0cf6012c6988d3500f23cb4249844b0a6e14b42718e6f1e6a006c025805f1e7a34d403c8f2d10c63c04144802b21e63ce424590691e821d1488240798056006c02f8f3d21e63ce403d847900f20a241498f011e26445c81a8e6f1d7a2c2c0e982b30a2901e600d805f1e7a43cc79c847900ae113c01580791d7a) (q (ReplayFast.packedGroup 6 0x454c052806b02663cd47968e5520e6437c664401d804e3c040248ef3002637e40038e91009e07c4014801b1e42126c79a8f2d20e621fc00e8ff71e7e32cc66484bb1caa04cc2ca404f800e3a440248ef30052004c6fc80271e02006c7908f13050e014479c804f09363cb43e888771d79013e0248ef3004e3c047898287000e3a4401480131bf22154027405180923bcc0138f011e260a1c0098df9000e3a4401e802909464304027d1b71d79001e0138f0100923bcc01480131bf2006c79080071e260a1c126905d10463ce482684a3009e017a003c0271e0201247798029002637e400d8f2100a23ce40038871209a015c24d805e80af00a40248ef300363c840288f39000e407428f814900a23ce40138f0100923bcc00d8f210cea00e4014824b083a1b5439687450e8e3cd47a08f3f0c5a188434b86db180a1434320854102521d2c95d4051804e00a40098df900363c84251910d10e6462c36a8f350e8a0be43a38777085213545b340498052004c6fc801b1e4219f401f90d91e5a012479c84a300a23a4402b81f7014e028c3698f4300ca1a7c1928e6f00bb03e47a04057802637e40248f3922be3af42518029004e3c04789838706a62eca028c0131bf2012479c915f1d7a128c01480271e02477c0f98f13070e0d4c4f28abb07422e8a024c0131bf24364796921504a200a40138f0100363c842bf80571d22477c8fe80491e86151c2bc86710a3a41c4033813d0e0221fc0648ff700a1015e79a80131bf243647968029004e3c0400d8f2120e621fc7fb805d033d014621b8e5480933c4c0138f01002637e486c8f2d0d3a48541da83f10052006c7908d3523fa3d0c28e81d51d7a1fec64c919d1a3500a600d8f2100523ce423e8f348053119c0148ef30cfa012486a8f2c8093006c64e402980923c4c233801b1e4200a4027c01b1e4200e40138f01050e004c6fc806b0d4642e48aa90bd1d7a3a447a181cd0272148c74b404988ce004c6fc802700363c8488686d500923bcc3a2887323160be43a382fb1e6a13542148e551e7e12fc15a8b1a8093006c790867d235e00a65738f2c8027006c7908cbb004e3c0400d8f21005201240098e91009e481c779404f80aa19d414489228027012401480131e26009c78091df1de61d14028804f11063cfa028c6790b1d013e144801b1e4219d42bf8055005a34c469a8f430a3a32845768cc310e221ec0e481d3055a0ad47e587e50fa63af472a889704be04f4021811b063205e40bf8301043e088416a82ef05ce14ec13a83db0a260d3409f40499e82012479f86db00363c8433680271e021a5c01480131e260154016824b083a34bc699804f23be3bcc14480511e8614746508aed198621c443d81d31f9622dc3e9827722de1d3c12f82d91fbe213c64d4051804e3c040098f13009e477c7798f4100923cfc36d801b1e4219b434b824b083a01443a588b710e225b479a405186724aea027c0271e0200a400d8f2100923cfc3368e910c72015449182891de64cd472a802d03b221ec3f2866e809300a40098f13004e3c0402a801b1e4200b402482891de6477c3a3933105923a4419b81d91e860c9443d87e5010a046c18240498052004c78980271e02015400d8f2100923bcc8ef8e91124619c47a18337266101267a08f350052009c780805500363c8433a89231d221d1c34b802d113a41a472a8e6f059a04bc02892f1060100a60138f0100aa006c790802d1e7200a477982891e6a227472a80491e8241a4737812f009e46bc796835b003a0b5479f8747059a0c02027c0271e021a5c144801b1e4219d4016824b083a19dc33c8f3f1e8625b425e87330db621c443a887b116e232c3e986f50ec2097a024cf39004e3c040148ef31e6a006c79088830e8a3cfc36a896d092e133443840299e7219f48d78f2d0cfa009c780805500363c8499a8e551e6a048c2c78f410e6e2232009c0271e02015400d8f21005a0a34027801310661f8c4428cf301123ce40e88ebd2172017a009c0271e020a3402a801b1e4200b4009887110f61f9467980891e72074475e90b90999004e0098ef3004e3c04146805500363c84016807b009239bc79a8b0b010e00a475e88b501ea10d474884bd03ce3cfa014c0271e020154146801b1e4201240148f2d00ae004c77990b91e7232847a191fd1d22248c0cf866d09763cfc164913e809300a479680131de6009c780828d00363c842728f351e821a5c8a28ebd266a42e472a8f39097e0d540cf8f3f03ce3a42014c0131de609440138f01051a015400d8f21005a22a465890f51d7a0b541a68079110e1f940148089010e3a440e4811b009204f4045836d0379022e03d8b0a80f3009c3984013804e3c04146805500363c8402783731d22004c3ee8ff72036174c15680511e69017e8398f2c80af3c047a084292385014600d8f21196612ec0138f0100aa00b444e896d1caa3cfc021913f12c23d048348e6e8027009c780805500363c8402783731d220a341c6802d00f633cc1bb8089010e3ce475e81c9027a42e47968f351616325400980191146151c43f9070809f006c65d8f20805311bc5614027804e3a4400d8f21009e37e479a848100be00a478982d11de6015c01b9117266a39bc72a8051015612fc04287dd1fee1f9c21a80c30c6a052a02fd117161500a60278df9206a) (ReplayFast.packedGroup 6 0x3c0435882eb21610056003801d0036003c25484ad1bf2004c7898f211e7a2a9c75e8569005a000479a83d71cde02249a281c903ae395400c8c7e8027001c00e801b001e12a479a8f211bf200b40008f3d004e00cc00988bf118a3fdc3f180b126a61fbc04384bb1e7e395427e80531615004e003801b004e3c840008c031e79003e000801b1e42001c79e8667001e3cfc79a873b097a004c3608cb5151a22fc45e8025006e00e472a8ff71f963a447798133058e10c41388eef1e861c0419a851d1d7a3c4c79c854b03e63b0c7804013800e3cf4349868d028e3c02007c6d11de6003c7a090151e02004c0038f3d0d26006c79080390002007400a8f4309a63ce424c805e802b1d0c36f801b1e42000433f8feb0e120ab425d837c801f006c79086d11de600e4000801d000e3cf4333868d001e45f436084bb117e22f47fb901b209a233c2e982ad1e6a2a3472a803b0266399c93a80e91cde007c88786571e5a3c0424c86b121c63b0c79c8281081e134c18582d51e863a4438b867f03e2235c36c865f0eaa0e12007c0070dee3cf2000c01d000e3cf400a8f3f00023d040078df90dee0112007c0291e02001c79e8d311a6a0a6414b8f13001e3bca022c0151e7e00a4780801d000e3cf400d8f2100d2011477982951e26129424c81f71e5a3cd44708e5519921b9c4388e6f209a0bac8b5836f00c23af2022c0150da23cfa014c00700523cf2000c0071e7a0004780802985220a2c0148df88003001c79e8d311a6a000400790151de60a5c6fc4015803a006c79080071e7a199c00a8f0105220a2c1478df91de63c4c252803f014e07dc24c88d31e863cb479a8e6f0e7612f418786e710fe39547fb82c7214610e419a8e90802b007400d8f21000e3cf43338001002a009c77982971bf21294034901503ee23847a08e551e6a1cbc1b54015803a000400d8f21000e3cf43338d31002a432c7a0868d0e5e242c0228e5512260d52000c0071e7a3c4c00086b8802b001c79e801b1e4234c469a8015001a01bc03480771cde37e479682991e26468c02482c7057e3954578805d06a901268d1826904da0cbc3218645202609fc1558366803b00746fc804d00923cd2007c683059249bc135800f001a0ccc197828320261934155836704f901260038f3d052e3bcc1488f0100921cd439d8f411e7e432c006926e8093013c79680071e7a009c00d8f21005a199c1b58c071caa22fc0248ff7100a3cfa027c0071e7a0a647898027052e3bcc1488f0100363c843338d311a6a01dc67790cb059e3d0446a8e54809b006c79080071e7a199c0278f2d009a0f1c361404d809e3cb4026801b1e4200746fc802d000e3cf445f88c51fee1f8c05884bb00a2395479a880507ae3cfc73784e51e821a3439a805380363c840038f3d0cce00cc9a7896123e63bcc0218b551d2101460038f3d00363c8445f8ff70fde3cd2027c01b1e4200746fc8007260e3cf2026c01d1bf2001c79e801b1e42013c02693071e59013e79a801b1e4200746fc802d000e3cf43ee87e31fee231405887ef100a18c425d8e551e7e1cb4166870e809b3cd4789801b1e4200746fc802d000e3cf433383d7154e39bc75e84e51e821a3439a86c306d622fc72a8ff7009a3ce431c8cf31d223c041298bb0809b00746fc80071e7a006c7908569265631d43298f0117622ff40eb8e908093001c79e829700123bca019c05500a63c0444f8ebc804f001c0268f3c803b2b940138f2d003a3c040038f3d00363c840248ef3052a3c4c80a91311e8239540278f39231600ca027c01d1e02001c79e80491de60a5478983d91d2240547a080271e5a1a4400d8f2110ca21c482689ad221e3af473781eb207901260138f2d003a3c0401f80071e7a006c79090152262238c7a08e55006739bc79a87350dcd009e00e8f0118ea151c3588f7300d2094c00d8f21000e3cf43339131232644dc8168e6f069a043c0138f3900663a44432887b0fa6012401f8ef3208a3c4c44f8ebd00b23f92024c06904a6461401181b1062649f2019c03d10aa008c0a08576804f44c4816810f05d20b5489b834d0d62464c7378c750a8e01a412980071e7a22ac2b48e911d7a04e402c80271e264ad40e68313033a008c401803f203641147794027a2623954055801b1e4200cc20e8d31196e43ac779811b04921f2a00ec0071e7a006c7908693003a3bcc01f8027051e3c4c05386d11e863cfc0248f2d00d6028c79a81f70c7e3ce2024c01b1e42007477980071e7a009c3688f3f009239541aa8871209a00fc1478f13217e3af434989ad1e72462c3194049803a3bcc0038f3d004e0a3c789801b1e42012443981331e5a32ac79c4027804e3cfc00e80298da23bca013c01d1de6001c79e869300363c8433380270d8222fc7fb83551caa00a4796804982663732014c01b1e42001c79e86930cce3b24013c00701a23cf200ec0071e7a0a2c01388bf0039009e00d8f210072001c79e828b1fee406c058888f09760ab401480270e1e3cfa013c0071e7a006c79080391fee009a014c0071e7a006c79080391fee00a439680071e7a0a2c349801b1e42199c3a18f411e6a47ac32b8e551cce39ba014cf3f004f201479a401d80363914790401380363c840038f3d0516391a003c01b1e42009c78080131bf200a40248ef3000e3a4402781f1003a))) (q (q (ReplayFast.packedGroup 6 0x1eec5fb436797f21ed45f943659b4e31da1b0c7bf0f8231521a9c4b30e0e183c474835286bf1844946433f867e256a1adc4450d0a24c21aac60f07e21c7c8338c971356319c1e4877d01ae09943b48349068605c41d843538e3e45dc26a910b0e910d462f085e314890d3e5ed80bd14850cfe2b590e885d31684174433d867a0cfc236868a867f3c9c2438dec867b3c5478d847b1bd50cee020804b03f50cce1c78cac8327064c4c3897d029a2672198d01f0cf637ea192c32502c7058c5d542e988b20ba2192c16306490cbe3c283ac864b279c1ce8b8286472f2c1cb8a0686432e2c5fb876317c50c762798f8686170c2c66b430f936a27043b1899e8617492c509430187620d1a177c4010816101a13fc4ff179906be2e080b6834b06bc0d240cd819a09fa0dacc11085e30f2045c613082a3f1c12181b5011506960d2802285d342740d78f4e85cf27e462042e1802e1192158c5df0b1210bc311874d098909fe06f8022828b1d5c0a285188313062462241fd8b5218920c4c27f031207f41718be683fb2f9c49982d8831309fc0c482e117ce0b9c171860b2452254c4db82e90b5207f45bb8a9b183e302c07980bd09ee0ac2174d0670826400c3ba871f136e258c89280f116ee2efc60f8909101a0b7458042e797ce0b8c13f926b14a909fe13f8c40859f105c83342c5a1f64aa2155c44124b50a0e15f82c507b508c611782310eea207c7e085cb108a219c38a82aa845f0ffc1cb818d0462207c40e8fc1108a2144433822e8313062462241c3814a37ea0c4c9fb03122f9c3d98b23188d04f60e18937027a44ca07bc5f501ed06260c4912b050506265f38283059e0b82003c189000d002e0c4800a859f0b3c1748c1f05be26dc1f1829f05c6203c833886908260b9c20d42ed88360b7443342e992a60b8e3d98c46859f0b8c4db82df07c61ecc54d8c4720ce104c1738da7059d0b8e3d982e285cf0e5c5df42e392a6074452b42e185b22f9a16fc3ff07fa29ca16cc7bd18850b562959020859f2ddc1678bbe85a332e4927900a859f101469b401f803e1dba159c14f24ed0ac67de892a81930fcc06442ab876e0b82154c30906bd0a963898f3685070a0c62042a381e20072141cc4504ff1efc5f340c98bea48647db8043015f104406480af227109e6379802884ef21bc263427181ea0de2136c4e5114d09a6342844484bf08342ec41e78b3617dc0f3425d9bf60bec63c40198832006201bc68f01b617ec070815b006d095605781fb1c9200ec011425382d2433493880f5035e023c0fd42518c2614442fc820b04823f1c5878085079e45920c4c96b03121efc49f424d8a2e06d40b08bfa8493068c0d680f4847f08f458242298a4a23bc649403784520efc11e823f161e069c01b80c2847b040407d802284771054045823e845f0d941b040378b9200da110c06b263615ea10fc06b237906260c4895e841f12d40294189831224fa0fec4b30be62c8c00e88e90232402c62e844a83cf12cc84185110422083c0f381af08c248fa0f3c0790046110c29e418983ce25c4305818915ea25320eec603033234245f58558839b011c7e740f787ea20540668fb701be03da0c4c62d03ce25c4935890d03fa254c2f681dd0afe25ac48b8793040a108c20f83ff12b2180c0c481cd113606642ab89390eea31820eec1e712e2165c2cf857f24d607720fec1fd12c9075e3d0834d03ad08263c5800083ff111c222800d263507760ee890c83fb1ef44b541e78f6625aa0eec9571202107421185e9029e15348e841d78f161de400041d5861a0e9c67041d18c1a17d431541cd840e108c21085bb104208d20d9c09b0269067e90b819f03631efc3dc8c5a833f485c5fb87b117f1017e2fc805f0a850676853845283131084211885c8303113c862416f9e063c2c2368f0482c7058c1c983971715058e4f1838f13d905660389030806f03d44a280b6803f007c01b415782b603d20a5cb97186a1d8c62741478cca175a064c60d0192090a0a0cab3217d04fe15480b682770fd411441398c1245da096c12d0272271c0aa89ee827305340a88a48825b28cc4f0814f1719048e096914c8033006447d411f80322ec208ec0191901024e00c80928217006439240fd803231ea07cc019162103de00c8c6281eb006440840cb8032032a074c0190639035e00c892e81a3006456e40cf80324d22064c0190365031600c8ada818700641dc40b580322462054c0191269029e00c871a81430064481409980320db2045c0190215022600c8a1e810f006450c40858032273a03cc01902dd01de00c870280bf00640b1405d8032032202cc01912e5015e00c88ac80a7006432f40238032008a028c417082609fa027c1710b4e35a42e79008809b17c42d74049a52601247b782891c6d012614b828b1c1101161f9891480730f342e687aa806f1ddc7264033873631a2014c0c11dd232fa013c0db0bf6185c0838b0e8043036c817401f8ede1ddc268401d8e3e0b7a00cc93d12d21efc00c895c80370fc42c84019927a00842fa914f1949005621585d88027491c35787a4801f0dec1ba83da800f04e402c87c28003001c79e801b1e42000423f8f348003001c79e80011e6a003c3f188c514f5003e0098f13000e006c007801d09523cd47908df9005a000479e83d7154e39bc75e801500aa) (ReplayFast.packedGroup 6 0xad4157831e86c33b9c2608f5286b3040c011405d92f232241e581a1034e030c02e9252854f0f8422d4271854e1b8a127c08f004508e61398360832f104c81491c504e21eb20aec15d02da008a0cacfc106b1054e22c862f0ed5002e93686f30182143c30183ef0f2617b410288f1057648043af8839107a3f0442f88951d2608e42588527032a065c0a9824f0015129664481071922126e8c891bd230d118e2708d4286c310bc77b42bd85420af2176c36108c60bdc17642dd85ba219c24ac3fd09290bb617689ec89071d8c29442ed86c21294241849b13ba281c1f1898101e60ffc50482ed13b113161ca89e685db419c80184130eea279c1ca82ec896b1a846e086d2894b0d8417d8462893728244a989cc892b0e5420d408981123182231c9ff06c2118c4f689331412120e3d98a0688c727fc503846313da1ecc504446393e649ac4ee89ed13b61bcc01489c888b74afc1cd9174882f0ff41c7830910320a1210ec5ed0182087463443d59f123e942428e2a878f27144f4815513bd06760ce89ec86c3281c4f687bd140909de1d88d78836300940c8c3c717b5050e0c8818f14f9021e0a1880c804b00941b081b112a600943df8aa300be00943df81b104ee021c62293211f82219c3df8b4f20ce2c8c2098b8106460a12043c4fb05f6021a142c3df0d8d09de2ef8c4507aa2a8a0d8c1b10049059617d8b4e804b00941b5414391323f6a07fc2731d95009621289530049025e0a191f4810b0fbc37982a1082d00962128b2300be00940c485870bbe2a2c0938b6309f60ba2012c4251646017c212808517ce161c545818f20ce1c7c80184130049021602f8425012e41bc2fe8b8b175602145454097950e2e1c2ff906f174e02163a88276804b1dd40e08eb31d763ad42fe811b0c3616b42d88b6317562a2c0b28d09103a1f542ae844f09d603fc081828500463aac012809704e602146ee445583221de47ed4451a04a2f8a221cfc11a122eaa21fc191031e262a21ec44f0ab110e61d88eac886f19546a14435a3ee007a219cad921be1f1a218d2ff175510a61fd83ff14f9017e02f84279646109630d819e87730ee4523442388a610861cf90a0883f100c93c441d80ae007a20bccbf0182483215ec3ed0de61e4c65f80c1101a204c40b885b107e0af21c1c0bf017a289a138c6ab2161017e02f83c70705061e0088270828307ac0a0406180c2061a02fc4bb00bd075e2a381d6882b1e64629440b86d62612203c36713f90f6e028818884431254110412380ca048a07cc6df01f1061e34e818687b3072421243d7852a48421eac6030e550dbe2f18622845f11cc281408588ea1a5202fc05f09e60e0c3df8c11010a0e0c3df861b06d6281c5c08aa3033e1e1438f9003045e2f2a042c38300be13e427d861b077a1ee41b7808518ad0f361fe83ff14ed0df61fe840107fe29e2042c95b08321164307810709d2229c25c856b010a025c1be43c78f7e30b21c1cbdb00be0e0c2798bd087072f6c4f6805f0c3613ec1c183c7033e116430785b50e3e3ed430f8bab1516049c833900307920efc3ba80fd04ee38143658b8b0e920bec1d8920e878f017c1c1861b077b254c0cf438389f22fca02fc05f07060e963df8b8087072d8c02fc3b70c36017c0cf87bf140e2a8c2da83fd0f7e0dac6168bcb0bbe0634508858d18221c7c801822f96d61dd4078822e837b0e741ee841a80bf2f741db89ed0c362a2c0cf836b081216d41de820b17560634508858d0b162f4428885f907061c7c801845911fe0e9425c8c9709d61df402981bd0206381421f805e877b186c0cf85b5076e2a2c2ff8bdb06d627b45fb8bab1486131c40d880f12123e5c17d8126877332fc59a43b78c36067c4a9836a849b053c5c2423f8c26093411f80d3018e08f40428240847f184c12683b7047e021411e81ae876f0fcc0b98222835f3f1c1e581af161d086e599821a83c7020c0f143b58c2216d400943a58f36379a1d1c60f13560c5408543938e2237ba0bac1a502e90e1650287bb140d0e0e3cb855086fb116430784ab0b72202488d437b85e63d421bcc6470dad0dde80a88f286eb010401e853c83cf183c0f342879fce0a1c1479106850f3bac1438efc86a7010499141db9e5e3c1c1478ef8838b07146e88de903b637c2185d00124f6491c13e86af21850ba62ff86e918ed09fe927900682ff0c6c08c817e80a30144093c9a5010f1efc4e040518c3601440cf861106d64a344a9835280a30ba41b580510c36067c308928d16c6254c801871f20ce2a2c3be8781079603cc63b808701ae207c86d87f70172049c13f86cb0e910ba61b580510f7e186c0cf8c2d09f618449468b8112a6400c8338aa30efa1e041e5865901ae02e486d41758b4231ca028c61b033e18441b5928d0b6a0dd45b18b8b12a6400c38f90670f020eac028817505d22b541c88baa85d33c3c77a82db1cd242141a78e4a82eb186c0cf85b506d60eac38f80392006254c308928d06ea2d8c3cb8a8b0bfe03cc63b8fc111620ddc2fc817506f20ba418543798a220c9473481bd0ada15d4783859904fd0dde389832125ea0ddc17492f904fe188a1bbc3251e210dd63df8bcb173e2e041c783dd06ca254c5514373891e120c70b436587fe0d921b7c7c1137d0d9e1b387c10f721efc62c436d8e4e325a1b5c36117e6)) (q (ReplayFast.packedGroup 6 0xac02a4037820a00da20bc3ff083500ce1ff8032856b0ad4205432b8656290a1c2c54708610b9e1c289ea84ff100c13f428398620b9a002c00505050e961ff83a4880f151c03b4025897600921b9c57f06e50fde03990108783096c35d8eea87730a4c0fc420197c610bc5e8416b813605ac89685a7040207ec12483aa85230e3c5e540e18ec630b2010c91507861a3c0ad80e101b62e4c9298291012600821d2c40d08122d920afc1a302bd0e562d392c886ff298c3bc8a3a86db2d3c3df8b30858b0b1469f436787f62a0a1aacb430b022cfa1a8d3050da50a261dc8bde83af075c4f6427584ea068430d82cf033d09d60d08b2306cd015602a82891b0609d2158c63d09460a1a133c43f12ed094e8fb9300849f11d47cf4239890e3c6201fc03f1bfd08de039887881a303441114235833227420d8c6470c861e420d0c1a10362075e3df8a0683ab1c7c27541b193da06861b5807701f60edc0d881a103aa0ff414a8a171036203c0eb87bf0656474461e41d7852a06c42c38e7b0292317c3df861b033e0aac19141a1834206c40eac5470c360cb40cf41a1852a10245f18c2b0eea186c801819e81fb1d444ba40a9812a093a03bc07706da2f9c03bc07700be0dac07d861b056202a43df819101fa067c19581d5179605c40eb8b4e82e31efc2048c69072a2c4a07ec1910f7e017c1a88b4f12de049c54b825324e216848fd8c11036a13cc78b40a9856201dc02f836b01f6186c0c880fd152e067c52180a91036203c65f8355166102a630d819f0c2205c42cd8511081217fc11b823501e20614867871f0efa464405487690a7d03f60c8823903420bec0c88239081217fc02f90cd0c36067c5218b31197e20347e0823701e21c7c833900315e64a7467b83c9077e03f425c8e0502ba008c1338348847301441bf41a1832217fc02f861b06a20dfc7ea825324e216f42d0819f166202e48fd81d51756004c11c86f303422f8a11ccbe517a608e456b437f966225bc09341a183422f421a8cc0107b501de03b835106db1efc622435180ee2f9a196c71f20ce185401c91770f4a104c20a8ff480ef0ac41b580fb065a186c0cf85b503ae01dc3df8a291796007480180f10eea0b7458940778c36067c20485ff06a2290c598801d0e3e400c833836d01e21df41e58077046e1bf43a4881b01fa203c33d92b3264d09fe1509262804317ec01080db04fd0cb630d819f0c221e5c2fd820b003a1c7c801856d22ed0ac61db829595161efc55141d785f60f6a0d7c1991421069e124831e834313cc15840fb874a2d8a07acbe70b0a2f42053c1d71795025e3bc89a0809708340534037806e43a485d80fb0c3210643cb820d05f64b541fb8fb9012d0066347801900960a5499c40c5820e185c4bc8c89077e06840d380f5030e06bc06241b392f20f2c64489f724a60cb2065d2e1020e185c64481a1034e032a0b6c45502da11540d5809503f5032e84f80cb223e06cc8de43598f7e2e7a195c7bf14c10ad6390819e841f1e0c3bf8077041d0abe1ff82a68557104c833840a85331bc42034291a4a60d6409a428f8206119202bc0570815029e2fb81070c2e105488f87430556029a02bc19f00ae2e5a107c4d52056110410740698262007202bcb07253201a417d828f0dca0ad41578b2d17de096c3ce832b083243a422d829925aa4b0c077837f0d4e1c6402b829126590cae5f7879305f22d8417d8b2d05420f9412d8a89040e1024267832a855f254c15782fb1692096c1478a9f20de081c03482fb0dca0ad417c8b7b16922f141d58d3d082d0a2e1458e0305233d941488f4a855f0a3c3ce87930dca0bec1e08b4720de0a8412d83fd05f62c5c03482b507562f0c69c92b0851f4a6417c82fb051e2fbc5a48b7b162e0aba147c069051e0be417d879307d211f45968b611512096c1508207081249a4267c30920de2ea2147c2f905f643a414c92d5052a4b0c1479179056a012223ec3c105f62d1c1f482af84b60a8415c883b055d0f0617c8b7886c30dcc1b0406fa05a0a0403784ea80d301a40cf42db87823b12149c011001a071a147c28f052642c4321826a853304c485d42958e8603ba145c29505160a5c70542959ee20a2471c428f89a60a5414782991c110a567b7828d1c6d0a4e16d847d05260a5471b447d9c260a5c7c142db9ea63d8c14c8e0080d3102c0348133025e0bec17c90a3099e2c1c5cb8c2308fa1d1c3a284cd25323d245a3825b0de639cc7aa8f4505b62dea23ecdfb0e3e13321b9c47d06e60f5223ec47d0912122c70d44d39f06384c1488f6889a33a2473c81d31ba111de7158f6708ee38821b0ce191c5101d603a81be80d3102c03482fb099e134490d8b07172e2d1c1b08c2289a3133c17c82fb0e3e2c1c26682871dde3eea266d02d06f613aa1b0d29904b60d8472b4069899a01a438784cfa0de0eaa034c069099b0bec4c240698e1e488417c8747160e4994143828100de01a409a44c7a4f635d409a44b191220e0222dc12f2175116681f824285cf07241734179801a05e2173d05105cd115695390cd04790cb604a80c28653180422a431fa4a207e215acc712369057e189815f24890abe434828480af29d426a80570f51080604d85a704010866628878b2522000210ac3fb07be106c4348205029a0c24424880f04320854194832d0b6e) (ReplayFast.packedGroup 6 0x182c1ff9229187a0a9c58943558f7a0caa196c7bd14c10cae192831d06560cb4378805d16a10cb61968b4f05f63152196c3550659086e914821b18750d56305922906aa086c59f435996ea086e316876304350d5630592290c5a15fc0b582fb18750cb65528b15055e18249148c3e8657297c17d8a26864b2c845cf82fb04990c7618e87b3169d0c7617d87a1056d089607d8189254e0894952430981f6062447b82ef844e0c14177819e84730d841b9823907aa12047c842ef844e03ec0c4835f05f90a166e1828485d300646064227844e0b162fa80fb24760622113c227019e0bdc0d2422780320fd407d8189044e052c389819f08161acc06782e902220b1413a42e9803216d45d48b611b760c2c1d58ad104e63daa162c5b520061dd400c80f3058a0f8c5e182dd160d0b1600c8b99178a2c241ee82dc81f703ec942822c804b143c2f3802481f748d407d42b7856e0b143de87b318ad0b165f987af17f10ade62a8c5b0f6e2fda07dc01901f62e5a10cc01904310a5600c8b0681f7014407d817705220a5215ac01917850a5600c819f056a1e9c5e182b715390a46155819e851f00645a3427580322a7207dd23501f509363de8b9c81f703ec115822d803204a44dd422b80322e5a07dd23501f508a68f08243044b0efc7ad42158f6630fa07dc01901f6151c10a817712a603ea10ac1a90431069600c8d6e81f748d407d819e83431ef455040fba4d6006454e80fb0342033c00c83e906322de409382ab1b75068691a805083232cbc3798bd8830f1bbc3768b2882ef00641ae412787fa369c69f411180322de207dd23500ed03d600c8c34819f00644dd40778032313a028c01917d9013e1df824280730ffc1b34019876e0a541b58425164600e400c8127045a03ec02784ff09f603d40c886150e3e12cc8bb88df21fe124c7ff404f8032049c63b83db00a204440d085ff009e0cac07181910bbe0ba42c08225017205dc03b404f9f8222c440d880f00320f6c08881a104ea049c2f1836f034a160407a804f0322242414f8bf6809f00640288707009e01de61e87bf25d900e65918019024e04440d085ff0c3601dc20380fb18ee20743ea82150c4213ec0c886150e3e400c19682ab096645dc01c87750caa370422780cf0aba4bac2fd81990a1e0cac0c38b24842b0064093811101f631dc7e088b10342101c13a85ff042a0cac0b483f3044a02e40bb822b0bb617ec311819112de0d52112c0190cb2049a10ac019024e044407d81a100ee0b141b640b381661d4a088c1110849075e1bf8a54834b17f427f85850c45025e04b89c2830f0b1495492e716ad059603381be82230dac4a98019024e0a5430d82ab164603ec0c385ff0222207442890030eea2eac0b28ad4830f1efc1ee829106c905c61ee839b08350096217802482cb0e44154405f87ba0e6c3634037a146487411240238f2a1e4c62d401da55642f200cc61b033e186c205801d049a1efc00c81a10452311200cc24d07ba1efc00e8c4506be16d407d8bcb07fa0e3c01182fb169e0a84142886700320a5415181948033093400e87bf188a0c642da8bcb071e008c17d8b4f006e00640eb82150655008e12687bf003a31141af80fb0322017c35982950e3e419c94e83c9077e0f2c011832b02e20592011c1870046031c9294023834a49fc011424d803a093400e8be70b6a2eac1af80fb0b6a0d7c18c83ab076a488c56a424d83422f9c114c35f00ed007600e836a843715fc169420f878e008412641b3870a2fe20d7c0c3048105460aa842f0a9a48aa00ec61b003a067a010c14d02a228fa00ec01d04ea00840d0c35917150086010801d03ae068419585e30d920be407d41a192a60a520b5c50f090503f659280c1177500760d0801d0f7e186c0d9801d00420edc14a832b07c21efc107401d85f6186c00e82ab17550076598802102d60edc14a832b0bc60664684881b103a203c3ea821b263202e40a4801d072a03f45f1401d8a8e185438f9003003a45dc356828e82d72c8c010832b02d60f843df861b01f606bc14a82ab1796083e6848fc110ce125458941718f7e186c0b881b385562f2a0d7c6190832256c84c8fc70eea2f2c58980f105b905ae0c882fb02d5068659180fa82d70084195861b16620edc14a8cbf101a0aac221402186d6186c010819e804b1d8c1144021884e009406d801901f60a54204816b004206840eb82fb142e3f0443381af0f7e06f45cf41af852a10240eb8a171036224c0c7854717162cc415083e5035e2fc42e481b30826083c3d441b397160a5410381c117560c941d6830919e906be5c583210bba1142010c021004905ae0128019052a109c2a3861b004206840eb85b1238e063c15581b281eb2f443df8c10804b064407a802503ad03d60c8842701f6186c07a87bf07fa06bc608816b187a16041db82950556400c5e587750ec906be21380fb07fa1efc2ef861b0b0a13cc15580c5179606bc14a40f58322177c30d80f502d60aac06286150e3e400c5d582950eea2fdc10381990bfa1e4c5f1850f12ea226c450885d104212bc74980f109d905ae54b816a81eb06442a3861b01ea0aac83390031b820efc11385ab088a2f44100831c8367070419283ad1da5068e0d186c481ab0bbc5b284031759017602e80d5036505d620283ff1755015628b81748057)))) (q (q (q (ReplayFast.packedGroup 6 0x26a41a185350ef5001689584e080071384895838d01220c341f884e10c12077417d82f500320e845f98bdb17ee1bb400187af17f21e5c2098197003643842d980050f060b0c20e875a83c7374c6eb847f1bb1077e25f8136812313840ef81e303ba0064274843105f60bd49218287076202442ce8ad509a23c1c57284f5161902461d881c10616168c18080910317134456a40918daa3ab4785818b031a0242180cab914362b1c53284d107c20c02185c32d06aa28745338acd159e0c2c5fb4355872e0ac2196ca1b157e2b1c5608a65061723e415942b185620f841858a6f0f462c0a185c3e106021ef453543018f461ef457f42b1944228942898a0a843f04c48c3821f23210a1e17d81dd0862077c0f182f51a9e431c14383b10b5e0ac4173c2c7059210d2143c59d0daa0ec414382c70592407c00f427787420e645d542079eea3dfc25f8e6083fb081c80f41dfa2560b9c17d81df22562b4a0efd12b03fa0e6417a8d4f01c6037427484310afe077417d805704ee077c96f85f70592401c2998531060109de13b835c83bf141c1cc830b07ca0fa421383ef03bd0c2e1cc83e1083621a440791d1084a1ef41aa41fd85f644ac22184410f7a0cb20f1c4310afe077400c850503fa2bbc1858451174a490c2cb859d14722ed45d783e103c50c2e0fe8aef05ea0c2c0ee80190a0a0fd413b835e87eb10c427481fd15de0bd418581dd05f616741d886d5152a0064282818d1d5a48bc7dd41fd83ba006428284e9038214241fa92430a162edc51c81fd14f90fd61fa847d080a144e1f187a28a17077427480190a1a0704285450d82860634548450b8032141421c450983ba006427482f515962d745d28a85031a09cc6a78eaa8a0b14141d08399174914165658397157913a637882fb056d13461d083971589113e60a8bb50ef2306a173c1dd05f60b9a0ecc349061a0ec20e7c4d1039e072c0ec8eb4839f37c40e78ddc886318b427041dd89c20774316437b95921edc57441dd85f60adc17a837b205a113c270860b15ea0bec37885a90daa167c921857f0a0a10c4284850b09d2008c2868c3b15422c34621850f1f7607741d38bc88a1b1ef461686b7187913a65ed8be30d6e2fca1bdc4e10a06182c57a82fb05ea16a436a843109d20dec284833d0a17059c5e8450985f613842d486d50b3e490c282843123da0d6c657802315a9059e0b38c0e8a0f12ec1ac840907d1141628285a509c1141628285f109c1141682384e080b3016483d45038b822da2280c023064113fe2e08ec6893746f4892400f801e499a218c4e10262026c04782fb0c5a167c15b860b093618aa101c64304050cae9428045003108f652f92350655047e1f99219004a42ec08f90e880b3023c04a81ed03e604cc0988058836710c40d98be882cf1ef460841578f6e304a08ec11d0c1a17d40ab8167047a2c3a27dc60d0ee50d1689580188167381c059834482db167c0b6425b851e096c11542bb87d6210415d44f98c7a404485243f7a5960fdc31e44f38be6496a269ccd918d6072c6784493850e2bba171c1a505c61edc24942a58b5a0a0c0d3c14b054905a6186927102d230041f981a682ef05dc0cf906f09a50bbe177805c89a708b426944ef8392133a270c2fb0815136e97d90bc85db120495b42b38c06063c159401980320bb20a5c0190295135600c8c6e89a700646dd4129803204a2267c0191ff912ee00c8a7e8973006487b4137803204da249c0191371120e00c8c4a88fb0064612445b8032296a22ac0191845114e00c89b088a300645dc444380322ea2220c019178910fe00c8bc6884f00645f04425803230da203c0191871101600c8c1c87eb006454943e980322a221f2c01917dd0f6e00c8bd687b300645c443d580322e6a1e6c01914050f0600c8a00876f00644ff43b580322d221cdc01916750e5600c8b2c872300644eb438f80322bf21c2c01915690dfe00c8a6886e70064568436f803229021b6c01914b90dae00c8a4c86cf006451a4365803226221b0c0190a110d7e00c8b7086bb0064516435980322d821aac01918650cb600c8bc08657006462443258032313218ec019184d0b8e00c89bc85b300645be42d380322d2a118c397031a0ffc0798230857b006421082ec849b0ecc229821d87b23a0210dcb13161a1ef456a42078b4647da026c60b0c5a0134315420596460ada0fec3e10f4506861f183a1082d05461f0917523a1017600c8a58806737a4785848d1e0d00962fa8cfa8047015c011805d0de2009454d8a55172a311410383ff0f7a310c499926116ee0af460f40258de2182c012821d02a205ac15681a118aa00cc0fe924d0daa2c4c1e08c10806730b40198b1283431ef410d416b83422a8a0a8c60b229e24cc31692612452176c1e687d70afe05ac6168c3d02a230420b5c20506b20af40b58c16843b2e7c126893324c22d4c13c8b90804b28dc0128a6081c329843de8a5e804b182c316926124521f5c2bf8a4f14a20094525402380460b8c6224023804618343eb84a50c55008e02e82a700460be415b4023974248dc1e680230c5a15fc16c8b81187a0a84169821d2256038216cc16b04290a9e53187b314c10546287815080bb01745a18c4505f60b6202ec05d00af006402b405d86560a9c3de805d169d0a9e18e832506560cb41aa8c5b1546) (ReplayFast.packedGroup 6 0x71a16cc091046216742cb844480db01b42be41fb8032169481b407f80fe00a20d5c02908460ecc05281aa82ab2b3450e8155155d06fe033910322c606fa0b3c1fb02cd0b4e008801701450b0e35886a5046108e611c84ad00510ae627a8028856300a42d78238825b04b458642ad874a2132154c4c116390a662b48230839f00a40e79031194d0a5e3409056850f1cb4205427180fa0a52137c129045500860e4802084b7160c5f14097812e26da127c9c113861ecc4d2418b831609dc26289ec8317062c4ec4083810600a2048c4ab012200a206cc0d91ebe08c211fc2071cb612f472e42318952089e19e802883c710bc014419384b60a52043c0872395026618180f7060900a60c98bd1182200a43de8c0e8053254c5e88c1101322ce40f18bff0de60ba43de8c0f126649ac5b680291495026600181e3151e02645e841e3a2560ba204cc099135d073e0f181cf1d3e123475041cf890e12047524167839e00620abc15707420e7c1ec415786e60e741c2409997fe059c5258099044e303c5918156844f059c5258bff046202620b3c16705d2046c16282270031059e0b3823f20de304a11fc7b31821089e0b3822716da08c617489330325089e5d982e90462064a04cc11b04260f8414f880d1f822db407987d90132304c801906f0eea2ecc16e8ae4820b490c942822681a3167c316408d87e608fc3cb90e90832093c0828ab31b0e2b84068808d0dc210da130c3e307da0e52127d0e900da42ea080c2730201093612683d907c20d9a126c3dd07ce0dba05dc11b01d602ec72541b987d20f641b792e9084d042e02d8fcb03b902ee1c180bb07350406194885306c502d63098101037102c6475883b07da1e7c6d782b88123024405a80b10216388a107c20f1625050e2868143176d091e3238786841f2bdc3b18ab6817f17cc259854e817702ec22980c106c902ee05f80bb06d5077634b91728043083c0108a3082af055c5e841bb8be2420a0d5cf07253e3c0a0c9cbd118221ecc60941138c5e42aa086c71302fa064c1878e9a813326bc5ff8a4b17a2197460740798f2e067a025c04b00ab0ef40d2404b8096015c067404b845a1bc41168003045a08fc02881070376135402a80790f660774241845b08820f041da839718d2054423e804b084901e626a81dd06da0f3421f82d3064a0e5c6348151063a012c203405580aa167c359819e80ab18b402892a7048e026403c8055022101e604c8079254d0266970809905dd01561f080990d664b840bb80550356184c1fe82e3049e433c91f8541212613947024079a5c21acc04c810d022601e40bb824707c20934200824f84563f8407a424d87c20b641ea840707fa3f8204cd2e10459015635981ab067606ac953810d0132145c02a857508be4ab44a5878912963f0c1bc844a80bf0aa4435805e83bb1cb414c41979f063df42608e5e82df1ef4616412d87422fca085c0b508e638ca06ec4c3002502d604880b1091211c471240b1891a122c127409188ee3d9c24784791f3101062df862680670ecc21187c48007077427080330006006406e85f318b9000e27090c7000607741d984e10c120244274843105ea01040988377032e461c31540418082000c270924303ba077c0be84230066190c1d982f50f8a42c47dd40418006138492181dd03be05f421180330c860ecc21882fb05ea1b54251867d0f8a42c431e4033800607741d984e124860244274843105f60bd401986d5093a128c36792c50b4616743b686a100320e1c0ef85d507ed00ce00181dd07661384921809109d210c417a811b008205bc3b68019084600cc25480b1025a3c0c7828de90a3610ca019c1dd000613840b7876d0032108c17a82fb086213a4048924300820ecc816824d0b4600cc18a810b096e02d2019cfbb00660dec571424d88460ecc0be81df0f8a37ec2b485d504dd042e17a902d03ba13840b7876d003210c427480912486000c02083b30c120e8c18a810b016a13b4326827102060b242328dfb0b46077e0be824c82df0bd40ee843109d2024427092430006010489583b3003205bc21185a30b3a05f422685d50f8905be1d9801923ce111422484230f8a165c2ea4041876604cc0988377032e43140b78041093e11220cbc499231201ac1c380a30ad217520b7d00b0032108c1d9811b1e063bd4782816f1c96077c783412d8032108c1d98f0a816305f419e812d1d063a2c6e88e85005a2b64348905b10fe0a5c7fb8e7f016224b417340319d7200c46fa413788c211742d740a19952134a030c56709222652018c1cb1d19006e75b81cb1d1500160028ef10ce23b8a002c6750ce63c7a001c09107e2138417d90ab0b8a000c1618591056d000e0ee84e12256006485585c50b86431c0028091061a0c64274843105f60ab408d800318520adc2098c61014216d448790e122420dc433085af08ce006c77f8f310e7e04dc79d84971e51006e233873d1ca23be47598ee70e7200c47978261092e128c4118f2307260182001c2fb056e138489590c705ce077400c90ab0b8a170c002800301220c3492184e908620bec2098c610b6a43841b887830b5e007c8dc849f195e0ac456a40058006024418682fb1a22343c002801b1e0e3c3415b873d082630a487084c11c95000e17d80030435006e0028091061a0fc421882fb0592)) (q (ReplayFast.packedGroup 6 0x12943218257269602cc68b8dfb02aa073a04ac2db00b2002431491fb0552084c00193250266041c85d860d1f8e10440a081b3079e09148f0820d200a0f2c007878b01b20d04316825726960b9c0e381cf0e2614040aa828d1c7d0166004860d020e3f1c1e581bf026a016404a85c1016e06ba0a0c0090c1a041c7e38411079209148f082a90426000c0cd8133028221540df92510045066e004860d020e3f1c20891e105b60aa41098003026a066c31480ec83370aa410982db000600240838135264a09643068fc708220f2412291e123f608e415882572696066c0114259801218340838fc708220f2412291e10552084c315862d0be2095c9a585af04b2008a169c60d04620244868836b19fd06fe8f0813505a606fa016c2a100590bc61428b0081db361c55980ec851b0a341818f6c85cf3e0470a83031ef50b6e6468008855300240e886f1054e290a11fc30b1bdd081e10382a9047d0646001818797ee061c0c84279867a37ba015c3630be60d9c00c8005005616d405282e7049e0ca41af424b877e40a2015c02b000a0d8c2f985f10b6a092c81b8f17049e0ca45ed424b80564ab42da800506c617cc1b380190be2093c15b807f049602946f5424b888e132c8fd88f50e9202ae4c682f1023100ae1b185f317b60d8c2f883650be60d7400283670032078c4d18be500fe242405e832902550016002862d06c500161b185f30be20d9418685b5000a00ac2b3856900060adc17c902d01460e2c1c381e307f20e34100821514a631a45a040a385ce2f6a015c42d005500161b185b506ce17c42f98365056e1cb417c8005005607f481b8447099623d400687491eba00fe657802f96262c543d98ad480570adc17d80078e8a044a002c003023600641868319069a159c2b48001205a0e1c1c582db06d63abc77b824b0d36001c741928b22aa0ce419a8deb000a3b8c04187f900562b545778b1304f2288a003cf170032072c6f58873231601ac7268e6b014600bc055803f000e4064445801f06c10dae0fe844523ce1a14720436781a20d8a17dc2fb06ce3c6c1778f2686cf0c741808f1486cb17d400485f5045905360a6826e86c70024116431f874e0c3418f83bf09610bee7918f1705f63cba1a2c345076d08ee299900a81170bdc11d808b126d08760be821c838b16740e2435f80fe37ba1aeca3f03c628f21acc1e31bd50d561948aee85eb37b417a8dea81f703ec0c443419f1e3e7417f8e30867b3cbc1968f1685af37cc16b8dec860f389c1778e2e8113022438c84c285af0c046f742bb825209ea157c609054646f473a42a38c12427c73890648537462413042878b3e3fc2142cac50ef22c52053c0a718b5098663a838684b3412c327835084ab48d400442119c723ea41818fa083e344ac00441eb8d52139423281e7a64a04d20e9c0f10343464485541958c5a00220c9cde91e12074c756418183263b820b8c08100fe0e420b4c50320c902c68a184eb09324492046c0a50652372a042c3ef07da289a034c38f0f460dfa02bc1991d7e1252016c14f0575002603b819f0556102c14a805705f2000c058808d010a102c1d882950162067c14380691e0e0be4001811b1bd2032c63c8f03005a3c343a38009098e3eea065c63d244a4292046c169019602c40464169852a02c402b8170811b102c17c829500ae000c028805d16660a540cf840b02220ad424a828f04ea219c15081950546021202bc057011a0e342678169016312e4028408d80ae0a4402280510006102c03b82610f26015c1f9819f05f2044422a82b5051e17ac37982a1030200641d8808d04ea06840c6886710d20b5c18380b08303102c17c811100060a3c02b927101720a120b8c00308160be403b808580ba021408883fd02e102161ca83db010a0d620b8c45518d20a3a0afc603031e3f0444c82330ab203c40c041279f121b347c540f98eba3f1410740938f7a270203cc1f70c5a09640d48259074e08ac12c83a700f2026c18480cf071a07dc0f58295049a07c4028805d04ea0ffc157841b01ea21a40af880f01260a7c10884551a26244421d90091ac61be420a867f01f209542c9407984b20e9c03c829b019e0c2409392ad052a0144115805d04ea0ffc157817101ea21a4407829f03ce1152093c259074e0a6c184824d019e07ac1c68189052a0144115805d033e43a413a83ff024e180c0b8811110ce21a47e0880f1a760a7c0788455096640e430a8729071213c214ec247134d0a6e12c83a700ad096619e80cf09c20cf4067825905f2102a12cc05103ee0a5419e80cf01360eac6ba838d00f60444099927114520ad4139849510da20dc14e829b0d6a09647e982e91df50cf609483aa80531214014433b8d7600a2196c487005102060408028865313dc0144325890200a218ec47f00510c562458028861711ec014430588f200a2181c47500510c06239802885ff11bc01442fb88da00a217ac46b00510bbe234802885db123401442e9891200a2010c021078d018e34e806283f712740fd402d805a0bb206ed28701b9056e0e48422823b056c08e41dd8392108202dc05b03b909ee08d830881ab2d6c06a41458ade05120cac4030329018e031845704f50b9e61787b318590b8e1d08aee82f30e841ce83971559005e00b817885bb0bfc0018302838f42b41a089a9262a) (ReplayFast.packedGroup 6 0x7c4003800b26421e8c40d83a105c6203c5118cbf1551002e12a800b03e2004c17c8007001e000c00e837d152a28545388c69074229b200ec00f000e002c17c801304aa151c0e4871f20de419c2668dfd03820ec41fc8023153205445058a0d01fe283a009c19503e200742bf80130166002c17c800700060024016926b17f100b60c78603006e102496b881b101e0a2480187750ab600b201bca2b16322d945af83eb0ea2021a016ca3f165632fc5ea401d84aa001c059818f0039004e0598007031e004c00e80090be2453c5fc401380262b5200ec6051036203c00181f11f2d004e00485f1000e07240018c8702b60ecc01b8b8b1fd22cc2005c00f001605ac545400b800e00240098bf7003a002c521802304b62f8c2878c6502be2032011d0c70011002e004801d0016000c0098b3117ee1bbc003804501b61a3c3168b8b19ba08ec5f1401d8016000c0098b3100122f6c91a8a43077608145b1401387fe001c9908fc110ce06f4005818f0392000c0048013003a0f7c3de87a301c20adc5cf832310963184643857f0eea156c61e401d8f7a2d3a009c0072642206c407800b000600243de8b4f197e44ac0b7400b800e000c0048bf3169a08f4990881b101e32fc8958c28800f07c40ca80090032167c2d285a90082001c00581ff0071002e00c80070082004c004859f0016008c0d680570b4a16a400e823100b202b200ec0090b3e16942d4801d2062140401640138032001c0208013007100b60168f9b1c5e0bfc7c640398012140c02b859f0b4a182491a906509ce008c08487130a020bcc16e8745046207f41458ad48027002491a80090b52167c2d281ff18ea015c00180230072004c23286430d5a4aac135838703ea073c0aa85010515015e004859f0b4a16a403c808f03da23d402b80710962104c04282fb07120982042d011053a0e1a038c13307a20c4c92980a880af04cc02b8313021e02a202bc0090b52167c09881ed00f2015c8ed90908083001c004801900060c341d380710136023c02085a50b3e07b40f988f5063e0be402b86d505f50106047813302620024001804109fe0214054815d034502161d3830d016e04fc1e583c324a207948a44071832a006400383a7061a002419580030b5216942cf90d100e20be40428095046200e423286ad016902562d285a9074e0c3404a86a1016b092c1014095874e0c341a886d3077e48f40f48380810b000c63a82c304620a0488b81e680e3434418686d505ba089c02bc40f18ea4634848403980e2079a009c003001240c43048094801707a41249132800f095400c8007032a00242cf838d001e000c00580131452021401c86ed0de62d0c5548b2514e22d341fd860305f2015c58f40398026003c001803914c231a45a74085985a000c00c8009032a167c00382550016004c59e800f14521bbc61482f9183e10a45b98a950c062eec02b8aee8027000c5fb8b310de62f6a005c0090b3e16940f785a90afe02d40098a430006004c5fb808517ce2f6c56a80031662180c5fb8003001203040ba8201175624ec5f181990a1e034417c8b630542497c005883901e2226421e816881a31c3c36a8bf306763b72009c38d000628a41ff80130836219c4348fc1101e034449580fd1a122d0c6348c1e81a30ffc0688d09184231a45a240d1964e31a45de4013854e295452880090c16038417c8a231476293c51780130332078c1398ecf1cda3b3205ac00f016628540078aa3001e000c0048a6d14e22a5454080c10f7a2a8417c8a77252a20e4421841f04fe1c540e940b3801e2a2a056c71300061c3c0c883210169025600681030165008619283151f25001e00c8021000e026c004821f2155001e0038019004200240ca85a90b4a02b436a800f012a08c2056c00705ba00640ca80ad1a42001c16e8019001200840ca85a9000618240849235016502d67ca8e3d064a3eaa059c13503d64ca2056c0090b5207e499581090d520682003c00f0032002401081950b52169404a800700b208c204ac44720760ee202cc009000648d485581eb0e924644910928e800f002400c81950b5200843a2800702b20682003c007001100b60168f850606387a016c325060d008600c80d10011003e00482db001e4ab4010801902da4a9c1d58131050d008600182a90012003c05a9005255a09f48cf86f101aa0b6c0e483b1031600840a88ef5005a31a410a8b40805b2dbc5da827315d5008616d8bdb0012003c95681c903160ec48cf860d05b60aa41099005000601640108095015a081c372802c815b31e40564021804205f41908e9a815b094c1a3931308b10166004800f255a07240c583b1233e0b6c00187132032016404a820721a202b40e240958012003c95683b1233e0aa4109860d000604bc8f082451f8e0f2494d81b680b3002416d800f233e000c80c92ad03160ec40998353040d003e96d800e805b17b45988b6317c60304016400f8012003c27d82db200a1bc402c81950b5200640c58ad517562f9c5fc8b6302022f8a02cc00f0de2401406a80030552002427d82db0fae1e2c00c818b02a200042278c69167d003e16d82a9042600243068003020e47847e3841100b203b4154821305b6000c02c932502660504004860d020e3f1c1e7824523c2083480283cb001e10441e4862923f60254818931d0936))) (q (q (ReplayFast.packedGroup 6 0x1c4298852b00ee138c71e85d91b9e0c9c26e8823021638ea082c2ed1e61040e080852b017d040602a80bf008e112c323864305c2146207fc019010e02140ff40fd893e23d202bcfa300ae3eca07cc07100ba47ea050c0a1003103de6f08ddf063a378a01ac03507ad008625380208127024c4df40f5810a019200bc4f3002d03ce0b4801681db0b4c00b40298052005a044c089002d02c6058801681c7068400b40df855e005a06dc2a3002d036607c801681ab0b1400b40d383f6005a068c2d9002d033e83f8016819b06ec00b40bf817e005a065c113002d03260fe8016818f496400b40c58a06005a012c025002d0136026801681871f5c00b40c182a6005a05dc905002d02de1688016816b04e400b40b3a18e005a057d12b002d02b657a80168153489c00b409f997a005a04ed14f002d026e93080168133449400b4097a33e005a04ac773002d023e80580168117165c00b40878b4a005a042c59f002d01e62ce801680ef182400b40718be2005a034c60b002d019e306801680cb18b400b40638c56005a02fc5f5002d01762f9801680b3420400b405786020c2c71840559972005a028c5c3002d013e0ad819c8087411c00b403d8e26070418782671da900e68558016805b48d400b4021804237c479282ff1e31005e00b8003019d008e818800d1811005e02a81a5023600b40bb804f076e005c2fc802302520ecc01c827502364a8401e8065031100f608d85470a2216641ba809d23e23b0c03580671cd23bd47828ead01e6063403140238236013c02a8129076e05dc0d2802d076600e46f4807d1e0e0e141b9837f02420f741ff841700d2219c2cc8fc1190a064a00bc04f02520ecc02783b70046046c0bb8e81002e010c01e92d11c95005e0278129023601540bb83b700463a0400b8fd11d5a014402c8057031101660d288ff0059014608d807f013d013e094829500a20164027819f08320694148811b02ee4a5c17b8775022209bc02f82b480b30144027827b033e046c126805d02ee069401682ab00ee12ec2f7841b10d2203c14f930903061152027c05104f6017408d8071049a05dc0278059083621a440780771a0a0a3a038c27b023605dc0d2802d017613640c0406582ca063c75640598522135202bc18f04e9012e3c580970001011620682b2805b067c4a9802d00ee000c0c4804b01f60174155822d00ae01141154057845a06e4221404b805a000c02585ad045a069a027c2ab0755012e14183b6805b01dc1b18785005a0edc02580030611012e02e822b00a2011607a8333056900b60a5871309de07241978f10805316a42d290d0804f00a4013802c8073033c05281711bd100b601480e303a2067c92082fc805300a401681050c1a17d4112811d22663edc06980c70186013a016c02905760314067402980720d8c001803901920ec4306803907e64864012816102e6032404c808b05fa03348b382c7005a321c08f804b003200a40659313008a41f403f8359159a2bec3d98af8809700e41f9801908aa486401280c902c205cc28283b1000600b4025808b05fa0b1c6f480290196011403f404b8006026422a40458bea254c3b58189050a082201cc0190072011402b805900fa01fc30687730766056c389804a80b3046c016860d0172016420891390486468407881850afe04943fa880b02b6078202cc3a91bd205e40b140578072046c022801902ae015c1d4829500fa37a4091914d2176019c12086130431015e00c81570072046c02283b300ae09c46f4405782464a8c8a640398006011401c80df262d00e6067802d0bea011405783a9005249d401c878f027a091412890871f6d00a6067802901ee0b1c065404b841e3c42022c1d10032011409d85f900960a92022c003262d00e62fa860d045100b601680670e024534899402d8c1a47841218065077e455a014d243132d008e0a6805c8017002c78b402185ea00a41828f14801f2f8c61e87bd1875002e6f782ff1e45001e6f583031e2900161928df48007002c002825514aa008400780050016008c17c82df0006001c63481f1183d008e01080050059000e002800b00062d0a010c00b000a2f9a009c2ed004240dc7d64007800e0e84009400983b20eca002c19503e200242ce8607000e07240118013057a09dc002862b0011007613c801d1bd60c746f9401d85da0072011c009000e072401183b10b3a00e201bce871d160bb46e84023804600242cb859d000e011481b88f523ce111c2228e6d23f600343218037032e01647078c8f0616015a02cc2ed1b921304709403798520be4140825d006d011601180090b3a000c02c8c29008a04cc7838f031c960c741778f0b1e0a2cf43a390d91e8d0116004859d00890166004859d00b201166f480451e0d01660998f071e0612fc72540578ad23dda022c3251e05006e797801b060615a479340419db60c9476c40238e5a00242cb859d0c0e1b5401b833b008a2bd4020833b000e000c1c681dd17c61cb48688bdb030e0ae40114045800e00dc1d0872d0012167436a833b008300242ce800703923c2c1d880398766001492c403795aa00dc0078a6c806f0ffc003801300160024580919f246a2bdc0a88a22805b002c62187bd1889008e0f18126803b3c6c192833c8027001c0e4818b00162c042da802e8017000c00982551452) (ReplayFast.packedGroup 6 0x290a022c04f002601f4086404187de2fd201ec85d0fe500ee00d8ec0806f30b45278c17185e2a540228c1e8063000c01880a312a600ec0518031003600dc0ea800b00320b3c08c8c0920ce41bc80183c9077e1a841d88351035500ee03280370062028c005906f2006159c25a4037814600c400d8037000600ec01e826d01dd00f600d80310146000c00c8037007600f4032800b20de400c8c485670286010201ec00b0e3e400c3a4806523560034030403b807643a4167800b03aa1c7c08c91ab0e9100ee167800b046207544a9913c806f000c005895300ca013404b85b5216e111c4bd8298806b08e40ff8090806330a40b78bda805313f405e812b042d006e00d80010409006e00082dc802f1d1416e40158932127c25180010e5a013c7818f0b1c963c1c1178f048017000400b800b20de0eb2005c71f0002005c027800312a6002c0348095059e1eac26180dd077e1d1c17e82c900b202ec0c4803d016237ec18b801502fe088a00ac1c10e26087410780151da9005e4a9800300ca01e4801805520ce0efc1e4906f0e3e002c0348095059e00041d880c509da3fec08c926f068500564ea82351395002e001895300d236ac36580890002062c0348dab0d96022400080bb038210e405d81891b5601a4365808900021f3c04d80188003030c0328001010e0054062800b002e03f414b805d09ad005e02480288017012417d400181ea0004035800301f607240054001800603d423286ad000203d48de903108ca1ab46bf80fb002e00540478c750392002c01181f703da0a6c0ed82f0802f03d404381c90442000c07d800a802b000c07a80fb002e005403281c9015e034c00d803b000d006e83c80da802f0054032808701ea000c81880fb001a039c0729303002d005600a805100ca02e407a801b003a01ec0fb81ed231200ec035829b2006000400180d50312012c05381d71fba037a00dc08701ea072407f911304420404105800300150056032808701ea072417d80f9008e3f3c22591ed013a091c00080151e563c8c7938ee5006207dc0f681f31e0a006c74283570069005603282fb01f2027407a8087008e112c12380011f9e000c0c48555003607bc0f681e9002a00c401b8f2f1e66051c6f74055848e41bc6e040178e0e005a024c745019500a601880288017002c05780fe801700748188159015e007403b80e7131a26cc00f8741018a13b2003c007001500c6024830305da3c9a014cf23047e3cba00dceb11d6e0c047594015803600547bb82ed1ef1005618583031ef9004600a805b230200442b482d6802b00440428003002a020c0408980802b0044042800300622762008c0b30b5e00a4059805b0022000c8c081ef002a06a402a91ed214a265c05580b680ab47b422390a50156265a00ac051002206b4059805b01f247ec03b8014805302cc02d8057016a00a200ac0470992112c2508647002900a676081ef0166016c02b918123da09a4014805480af320c32d81ff0d32027c215805d00a2138a02ad0a5041e0844795830b1bed004602d9181016647b40088085018e01742238445001a42dc3218879067e00fa008c05b016601cc0088055096609a202ac07100b602cc02b8ab300a9015e038805b0166015c02ac447249e015202bc0b300b647b40f481ef068e01cc0089181001a0a4c25991ed03fe11143218dc110f237ec02b8463217501ce02d9181016601740ff8447088a09a40068ab30526191c32181ef01da1e3443c833112b6015a008c05100e2016c059807300222acc49040739f9e0a4c10680670ea500460f780b300b647b40f4834700a201cc03891810022191c32186811b8210ac99584d700ae111c034825f05250046028844b088a00440068293041a019c2ec814525fa026c02b4073a30202cc8f689f51bf601cc43c864f0c8610ac22585d900ce0a4a038c00300b6460405991ed01f2011c8fd81cd0992112c323864308564cac0288071011644440348067036207040f781e9068e015c11b8dfa80af083c1788056811702cc225918123da08341e983c509420704324807303de37ec1078d2c80e302cc22591ed010a15841e983c51a1612841a48073075e070c06c8d2c80b7000c83680b3046215a432882310ad202cc32d842b18ea15c43858051017e09e47dd8355132d016616e82cd0e91010607b8041065a0bb476b40138766004a024cdf3060237b2018c07f132d006e7078e0d06023842003c007064a0bbc6f64013809e37a2002c0051bea0c0c79840059e52004c00d80051c59008e0518329049d006e00983251e61004e69280310036004c02c8017096601dc02e82d50ac60402009c0310026006e6da8d7d0cf603a2009cf1d00ee040c0188d250092008c066903b206e3e9c18a8013003603fa011cd2503fe008c0388fa70bb20c542958fac8093407c081803109be13740458c7503fe008c7d38049062a3eb429891e71ec639dc7d78f6f1f623a9c02d8fcd064d022e2e081030062117c021932b0116479c07f90371d4e072c76e41038062387471b867b020611142248071001a40c40458042820719ec6458d2500aa02fc023844b0a560162018c1051c3a00c471a82e91c5900c60818569020e479c01880fe820f040c2af8c8b1a4a02fa081cc8b0d6a34940818c751c12322c692901f23ce07fc70080491bb6)) (q (ReplayFast.packedGroup 5 0x3c000814f0016001400140158ece000a000c001008d004e0008040801f0004007401180022dfa006c00117e5000e00189a50002000c049400b8002086a004c0010259001e00082b6800b01f40144001815e001417b80030002006403280b30afe00143918077001a03c408b802d01d600241c6800700f60294950800b00f205942738189095e012c4c789831532328c64f8e4f1c86049454a85e50a1e154c01e4007800a0194003800100120ec420783b3001a00440098231002a32bc17283350142241a00ac2eb0009004e06482eb195d002600680070012004400282eb1f75004600282cf005d00260018065000200640028007001a00b40758009022a02cc052849f0eb215141a39019003e0bac2494009800600040598009002a0292006c0050e46038a005c00309320292003c00100ca001c00c80b3000a1c8c167800b0196125c351910b09b601fc029801d1be9002e0018005059e093a003c0030695001600289530006093c0028067015a00144a98003000a009c018800700020064017807d00a2015400590dd01ce0b2c16382c100264c4427c400b800603140328001003200bc03e8031000a019c0468dc7093e126400f874309cd001e05e82a7069d001605780050e3e013c0038017005e3eec81682f301e50026001804503bd001e003805500020ecc1f883b100ca02cc0028021009e01dc3a2806300a216fc2e2800b001200440068137264608c2008c055004200041d883b3000a014403b80630b7e171400587450e3e013c140803e80170fc41328337057e035c1b48310800f000c00083b307620e340168065016615fc002871f004200640a4928b066a0a0400382ad031201e40158038800f00140278a6d0e8a32ba002c0030002013c03b8005000e03040218095019e026402f8119063605ec0264007800a002c017804f000e0084037800500f202cc0058001003201547dd8caf076647dc19a82c704c649bc0128036800f001424b8048800b019400880210002006402a804f016642f401d86d322121c1400280070ace400c00ec0030062093c011807f1c5e385c3ce81b4800f00840089109009e001a008c055009e00d400e80110166000400c91e706b600ca01ac04f00ee08e401a80a9088d00d600181190131008602780770c861c7402b802100b2117c01d80a90069016604880d10075015e001871d0c86013c8cc925d023202cc2264021800601dc35086a309ce13ac84e85cf023201b4604803b0041015600182fc80a701dc960867700a646b48bf404f800600048a180a500ca1264079404d80ea059a01bc01f006d01061f08040809745ec119404781c2) (ReplayFast.packedGroup 1 0xd802d000e2c8c00080b3001e0d140578031002a000c4078013001a004443483fd0012106a001c3450166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27176 : (runProg 6 (evenMask 217) (s27176,get4 s27176 0) p27176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h60 h64 h80 h84 h88 h96 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),(R Z5049 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1557 29),Z5760,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6801,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z160,Z3645,Z160,Z160⟩,⟨(R Z985 u84 84),(R (R Z5255 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,(R Z6000 u104 104),Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,(R (R Z4111 u60 60) u124 124),Z331,Z331⟩,⟨(R u88 (R Z1250 u84 84) 88),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z2050,Z6286,Z2050,Z2050⟩,⟨Z2770,(R (R Z7421 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z510,(R (R Z4748 u60 60) u124 124),Z510,Z510⟩,⟨Z1407,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1407,Z1407⟩,⟨Z2243,Z6556,Z2243,Z2243⟩,⟨Z3042,(R Z7710 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z715,(R Z5082 u84 84),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5805 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2452 64),(R Z6848 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3724,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1044 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z6042 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z7251,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,(R Z4276 u84 84),Z360,Z360⟩,⟨Z1321,(R (R Z5440 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2152,(R (R Z6326 u16 16) u80 80),Z2152,Z2152⟩,⟨Z2822,(R (R Z7451 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z539,(R (R Z4846 u60 60) u124 124),Z539,Z539⟩,⟨Z1430,(R (R Z5651 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2277,(R Z6616 u104 104),Z2277,Z2277⟩,⟨Z3211,Z7784,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R Z5143 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,(R (R Z5854 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3795,Z267,Z267⟩,⟨(R u88 Z1124 88),(R Z5357 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1940,(R (R Z6110 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2651,Z7309,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5492 u126 126),Z1354,Z1354⟩,⟨Z2186,Z6378,Z2186,Z2186⟩,⟨Z2867,(R (R Z7484 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z561,(R (R (R Z4901 u60 60) u124 124) u126 126),Z561,Z561⟩,⟨(R u93 Z1485 93),Z5698,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6690,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z908,(R (R (R Z5190 u60 60) u124 124) u126 126),Z908,Z908⟩,⟨(R u103 Z1809 103),Z5958,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6987,Z2522,Z2522⟩⟩,⟨⟨Z291,Z3854,Z291,Z291⟩,⟨(R Z1172 u24 24),(R Z5377 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2019 103),Z6206,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2720 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,(R (R Z4700 u60 60) u124 124),Z491,Z491⟩,⟨Z1383,(R Z5537 u96 96),Z1383,Z1383⟩,⟨Z2219,Z6508,Z2219,Z2219⟩,⟨Z2953,Z7546,Z2953,Z2953⟩⟩,⟨⟨(R Z590 u16 16),Z4981,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5733 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R Z6771 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z5055 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1567 29),Z5775,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6813,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z165,Z3675,Z165,Z165⟩,⟨Z992,(R Z5263 u96 96),Z992,Z992⟩,⟨Z1835,Z6008,Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4165,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),(R (R Z5410 u84 84) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2054 u39 39),(R (R Z6296 u16 16) u80 80),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2781 u126 126),(R (R Z7437 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z515,Z4763,Z515,Z515⟩,⟨Z1411,(R Z5603 u96 96),Z1411,Z1411⟩,⟨Z2253,(R Z6572 u104 104),Z2253,Z2253⟩,⟨(R Z3047 u124 124),(R Z7742 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),(R Z5100 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5811 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6856 u104 104),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z194,Z3733,Z194,Z194⟩,⟨(R u93 Z1082 93),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),Z6062,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2613 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1328,(R Z5455 u96 96),Z1328,Z1328⟩,⟨Z2159,(R (R Z6334 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u103 Z2833 103),(R (R Z7456 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z544,Z4861,Z544,Z544⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5658 u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2286,Z6632,Z2286,Z2286⟩,⟨(R Z3260 u128 128),(R Z7805 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5150,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R (R Z5863 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2509 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3811,Z276,Z276⟩,⟨(R u88 Z1134 88),(R (R Z5363 u84 84) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1957,Z6130,Z1957,Z1957⟩,⟨Z2660,Z7318,Z2660,Z2660⟩⟩,⟨⟨Z459,Z4608,Z459,Z459⟩,⟨Z1358,(R Z5501 u126 126),Z1358,Z1358⟩,⟨Z2191,Z6412,Z2191,Z2191⟩,⟨(R (R Z2887 u104 104) u128 128),Z7496,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z565,(R (R Z4918 u60 60) u124 124),Z565,Z565⟩,⟨(R u93 Z1489 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z930 u84 84),(R Z5203 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,Z5966,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨(R u88 Z1179 88),(R Z5381 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6218,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2742,(R (R Z7404 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z497,(R (R (R Z4722 u60 60) u124 124) u126 126),Z497,Z497⟩,⟨Z1390,Z5545,Z1390,Z1390⟩,⟨Z2224,Z6518,Z2224,Z2224⟩,⟨Z2992,Z7583,Z2992,Z2992⟩⟩,⟨⟨Z595,(R Z5005 u96 96),Z595,Z595⟩,⟨(R u29 Z1507 29),(R Z5742 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5064,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z6833,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z174,Z3694,Z174,Z174⟩,⟨Z999,Z5279,Z999,Z999⟩,⟨Z1846,Z6020,Z1846,Z1846⟩,⟨(R u49 Z2578 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z4213,Z343,Z343⟩,⟨(R u93 Z1287 93),(R Z5414 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2785 u126 126),(R (R Z7441 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z522,(R (R Z4788 u84 84) u96 96),Z522,Z522⟩,⟨Z1415,(R (R Z5622 u60 60) u124 124),Z1415,Z1415⟩,⟨(R Z2266 u60 60),Z6580,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3051,Z7748,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z745 u16 16),(R Z5116 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1733,(R (R Z5840 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2490 49),(R Z6861 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,(R Z5342 u84 84),Z1102,Z1102⟩,⟨(R u45 Z1880 45),Z6074,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2617 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4374,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1341,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1341,Z1341⟩,⟨Z2176,(R (R Z6342 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u64 Z2842 64),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z548,Z4871,Z548,Z548⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z5666,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z6644,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3267 64),Z7834,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5175 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),(R (R Z5867 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2513 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨Z1140,(R (R Z5368 u84 84) u96 96),Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z6148,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2677 u84 84),(R Z7345 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z475,(R Z4614 u126 126),Z475,Z475⟩,⟨Z1365,(R (R Z5507 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2199,Z6428,Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z7516,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,(R Z4940 u84 84),Z573,Z573⟩,⟨(R u93 Z1493 93),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,(R (R Z5219 u60 60) u124 124),Z934,Z934⟩,⟨Z1823,Z5978,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z7082,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨(R u88 Z1184 88),(R (R Z5388 u84 84) u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2029 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2750,(R (R Z7408 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z501,(R (R Z4727 u60 60) u124 124),Z501,Z501⟩,⟨Z1395,Z5554,Z1395,Z1395⟩,⟨Z2235,Z6536,Z2235,Z2235⟩,⟨(R Z2996 u124 124),Z7620,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z605,(R (R Z5018 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1531 93),(R Z5746 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),(R Z5075 u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5800 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z6841,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z182,Z3716,Z182,Z182⟩,⟨Z1009,(R (R Z5295 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1853,Z6034,Z1853,Z1853⟩,⟨(R u49 Z2589 49),(R Z7240 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,Z4250,Z347,Z347⟩,⟨Z1307,(R Z5420 u96 96),Z1307,Z1307⟩,⟨Z2133,(R (R Z6316 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2815,(R (R Z7446 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z531,(R Z4798 u84 84),Z531,Z531⟩,⟨Z1421,(R Z5645 u126 126),Z1421,Z1421⟩,⟨Z2270,(R Z6604 u104 104),Z2270,Z2270⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7770 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z750,Z5129,Z750,Z750⟩,⟨Z1737,Z5846,Z1737,Z1737⟩,⟨(R u49 Z2497 49),Z6871,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨(R Z1117 u24 24),(R (R Z5352 u84 84) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6090,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2644,(R (R Z7302 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4503 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R (R Z5470 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2182,Z6357,Z2182,Z2182⟩,⟨(R u64 Z2851 64),(R (R Z7472 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z556,Z4894,Z556,Z556⟩,⟨(R u29 Z1473 29),Z5675,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z6664,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3585,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z883,(R (R Z5184 u60 60) u124 124),Z883,Z883⟩,⟨(R u103 Z1796 103),(R Z5871 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2517 113),Z6952,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z3845,Z287,Z287⟩,⟨Z1166,(R (R Z5372 u84 84) u96 96),Z1166,Z1166⟩,⟨Z1975,(R (R Z6174 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2681,Z7356,Z2681,Z2681⟩⟩,⟨⟨Z483,(R (R Z4683 u60 60) u124 124),Z483,Z483⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨Z2211,Z6440,Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z7524,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,(R (R (R Z4949 u60 60) u84 84) u124 124),Z580,Z580⟩,⟨(R u93 Z1498 93),(R Z5721 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6758,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,⟨Z960,Z5234,Z960,Z960⟩,⟨Z1827,Z5990,Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4050,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1237 88),(R (R Z5401 u84 84) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2044,(R Z6264 u104 104),Z2044,Z2044⟩,⟨Z2758,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z506,Z4738,Z506,Z506⟩,⟨Z1402,(R (R Z5578 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2239,Z6546,Z2239,Z2239⟩,⟨Z3018,Z7699,Z3018,Z3018⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5039 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z618,Z5050,Z618,Z618⟩,⟨(R u29 Z1564 29),Z5768,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6803,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z161,Z3647,Z161,Z161⟩,⟨(R Z986 u84 84),(R Z5256 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1832,Z6002,Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4114 u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u96 96),(R (R Z5406 u84 84) u126 126),(R (R u88 (R Z1252 u84 84) 88) u96 96),(R (R u88 (R Z1252 u84 84) 88) u96 96)⟩,⟨(R Z2051 u39 39),(R (R Z6293 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2772,(R (R Z7434 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z511,Z4751,Z511,Z511⟩,⟨Z1408,(R (R Z5595 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2246,Z6558,Z2246,Z2246⟩,⟨Z3043,Z7718,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5808 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2457 u16 16),Z6849,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z191 u84 84),Z3725,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1070 93),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R (R Z6043 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z7257 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,(R Z4277 u84 84),Z366,Z366⟩,⟨Z1322,(R Z5441 u126 126),Z1322,Z1322⟩,⟨Z2156,(R (R Z6328 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u103 Z2823 103),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z541,(R Z4852 u96 96),Z541,Z541⟩,⟨(R Z1437 u60 60),(R Z5653 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2279,(R Z6620 u104 104),Z2279,Z2279⟩,⟨(R u64 Z3216 64),Z7794,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5145 u60 60) u96 96) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,(R (R Z5857 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z269,Z3797,Z269,Z269⟩,⟨(R u88 Z1125 88),(R Z5359 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1943,Z6114,Z1943,Z1943⟩,⟨(R Z2652 u60 60),Z7310,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4548 u96 96) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z5496 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2187,Z6386,Z2187,Z2187⟩,⟨(R u88 Z2870 88),(R (R Z7486 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z562,(R (R Z4902 u60 60) u124 124),Z562,Z562⟩,⟨(R u93 Z1486 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6694,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,(R (R Z5191 u60 60) u124 124),Z926,Z926⟩,⟨(R u103 Z1810 103),Z5960,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2523 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3855,Z293,Z293⟩,⟨(R u88 Z1175 88),(R Z5378 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2021 103),Z6208,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2731,(R (R Z7401 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z492,(R (R Z4710 u60 60) u124 124),Z492,Z492⟩,⟨Z1384,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1384,Z1384⟩,⟨Z2220,Z6510,Z2220,Z2220⟩,⟨Z2965,Z7552,Z2965,Z2965⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4988 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z6773,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5057 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6815,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z166,Z3689,Z166,Z166⟩,⟨Z993,(R (R (R Z5265 u60 60) u96 96) u124 124),Z993,Z993⟩,⟨Z1836,Z6012,Z1836,Z1836⟩,⟨Z2575,(R (R Z7196 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z340,(R (R Z4178 u60 60) u124 124),Z340,Z340⟩,⟨Z1278,(R Z5411 u84 84),Z1278,Z1278⟩,⟨(R Z2055 u39 39),(R (R Z6298 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2782 u126 126),(R (R Z7438 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z516,Z4772,Z516,Z516⟩,⟨Z1412,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1412,Z1412⟩,⟨Z2255,Z6574,Z2255,Z2255⟩,⟨(R Z3048 u124 124),(R Z7743 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z722,(R Z5104 u96 96),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5812 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6857 u104 104),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,(R (R Z5329 u84 84) u96 96),Z1091,Z1091⟩,⟨(R Z1869 u104 104),Z6064,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2614 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4345,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1329,(R Z5457 u96 96),Z1329,Z1329⟩,⟨Z2164,(R (R Z6336 u16 16) u80 80),Z2164,Z2164⟩,⟨Z2835,(R (R Z7458 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z545,Z4862,Z545,Z545⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z5660 u60 60) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R Z2289 u124 124),Z6638,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3261 u128 128),(R Z7809 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5154 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R Z5864 u126 126),Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,Z3813,Z277,Z277⟩,⟨(R u88 Z1135 88),(R (R Z5364 u84 84) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1967,Z6132,Z1967,Z1967⟩,⟨Z2666,Z7321,Z2666,Z2666⟩⟩,⟨⟨Z466,(R (R Z4610 u60 60) u124 124),Z466,Z466⟩,⟨Z1359,Z5502,Z1359,Z1359⟩,⟨Z2193,(R Z6420 u104 104),Z2193,Z2193⟩,⟨Z2893,Z7498,Z2893,Z2893⟩⟩,⟨⟨Z567,(R Z4921 u84 84),Z567,Z567⟩,⟨(R u93 Z1490 93),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z6723 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),(R Z5204 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,(R (R Z5970 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z297,Z3874,Z297,Z297⟩,⟨(R u88 Z1180 88),(R Z5383 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6222,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2743,(R (R Z7405 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z498,(R (R (R Z4723 u60 60) u124 124) u126 126),Z498,Z498⟩,⟨Z1391,Z5546,Z1391,Z1391⟩,⟨Z2225,Z6520,Z2225,Z2225⟩,⟨(R (R Z2993 u124 124) u126 126),Z7585,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z599,(R Z5007 u96 96),Z599,Z599⟩,⟨(R u29 Z1508 29),(R Z5743 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z671,Z5068,Z671,Z671⟩,⟨(R u93 Z1592 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z6834,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z176,Z3708,Z176,Z176⟩,⟨Z1003,Z5280,Z1003,Z1003⟩,⟨Z1847,Z6022,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z7204,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4215,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5415 u60 60) u84 84) u124 124) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2786 u126 126),(R (R Z7442 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z524,(R Z4789 u84 84),Z524,Z524⟩,⟨Z1416,(R (R Z5635 u60 60) u124 124),Z1416,Z1416⟩,⟨(R Z2267 u60 60),Z6584,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7749,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z746 u16 16),Z5117,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1734,Z5843,Z1734,Z1734⟩,⟨(R u49 Z2491 49),Z6863,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1113,(R Z5345 u84 84),Z1113,Z1113⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6078,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2626,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u88 Z391 88),Z4442,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1344,(R (R Z5462 u96 96) u126 126),Z1344,Z1344⟩,⟨Z2177,(R (R Z6343 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2843,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z550,(R (R Z4873 u60 60) u124 124),Z550,Z550⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5669 u60 60) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2297 45),Z6648,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3268 64),Z7840,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5176 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5868 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2514 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨Z1146,(R (R Z5369 u84 84) u96 96),Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z6152,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7346,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z477,Z4649,Z477,Z477⟩,⟨Z1368,(R (R Z5518 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2207,Z6432,Z2207,Z2207⟩,⟨(R u113 Z2927 113),Z7517,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z574,(R Z4942 u84 84),Z574,Z574⟩,⟨(R u93 Z1494 93),(R (R Z5715 u96 96) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6754,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,Z5229,Z941,Z941⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z7084,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,⟨Z1193,(R Z5389 u84 84),Z1193,Z1193⟩,⟨Z2041,Z6238,Z2041,Z2041⟩,⟨Z2754,(R (R Z7409 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z502,(R (R Z4728 u60 60) u124 124),Z502,Z502⟩,⟨Z1396,(R (R Z5556 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2236,(R Z6540 u104 104),Z2236,Z2236⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7689 u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z606,(R (R Z5026 u60 60) u124 124),Z606,Z606⟩,⟨(R u93 Z1532 93),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),(R Z5076 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5801,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,Z6842,Z2435,Z2435⟩⟩,⟨⟨Z185,Z3718,Z185,Z185⟩,⟨(R Z1010 u24 24),(R (R Z5300 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1854,Z6036,Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z7245,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,(R Z4253 u84 84),Z353,Z353⟩,⟨Z1309,Z5422,Z1309,Z1309⟩,⟨Z2136,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2136,Z2136⟩,⟨(R u103 Z2816 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z533,Z4828,Z533,Z533⟩,⟨Z1424,Z5646,Z1424,Z1424⟩,⟨Z2272,(R Z6606 u104 104),Z2272,Z2272⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7773 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z767,(R (R Z5135 u60 60) u124 124),Z767,Z767⟩,⟨Z1749,(R (R Z5847 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2499 49),Z6874,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z261,Z3773,Z261,Z261⟩,⟨(R Z1119 u24 24),(R Z5353 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨Z2647,(R (R Z7303 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z429,(R (R (R Z4541 u60 60) u96 96) u124 124),Z429,Z429⟩,⟨Z1350,Z5476,Z1350,Z1350⟩,⟨Z2183,Z6358,Z2183,Z2183⟩,⟨Z2852,(R (R Z7474 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z557,(R (R Z4895 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1477 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z6666,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,(R Z5185 u126 126),Z894,Z894⟩,⟨(R u103 Z1797 103),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2518 113),Z6982,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z288,Z3847,Z288,Z288⟩,⟨Z1167,(R Z5373 u84 84),Z1167,Z1167⟩,⟨(R Z1976 u104 104),Z6192,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2682 49),(R Z7371 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z4689,Z486,Z486⟩,⟨Z1380,Z5531,Z1380,Z1380⟩,⟨Z2212,Z6444,Z2212,Z2212⟩,⟨Z2942,Z7525,Z2942,Z2942⟩⟩,⟨⟨Z581,(R (R Z4963 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1499 93),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6759,Z2329,Z2329⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z962,Z5248,Z962,Z962⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z7174,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z4070,Z328,Z328⟩,⟨(R u88 Z1243 88),(R Z5402 u84 84),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2045,Z6266,Z2045,Z2045⟩,⟨Z2760,(R (R Z7416 u16 16) u80 80),Z2760,Z2760⟩⟩,⟨⟨Z507,Z4739,Z507,Z507⟩,⟨Z1403,(R Z5579 u126 126),Z1403,Z1403⟩,⟨Z2240,Z6548,Z2240,Z2240⟩,⟨(R Z3023 u60 60),Z7703,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5044 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1554 29),Z5754,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6793,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5051 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5769,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),Z6807,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z163,Z3649,Z163,Z163⟩,⟨Z988,(R Z5259 u96 96),Z988,Z988⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z334,Z4138,Z334,Z334⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u96 96),(R Z5408 u84 84),(R (R u88 (R Z1253 u84 84) 88) u96 96),(R (R u88 (R Z1253 u84 84) 88) u96 96)⟩,⟨(R Z2052 u39 39),(R (R Z6294 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2773,(R (R Z7435 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z512,Z4755,Z512,Z512⟩,⟨Z1409,(R Z5601 u96 96),Z1409,Z1409⟩,⟨Z2247,Z6560,Z2247,Z2247⟩,⟨Z3044,Z7738,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨(R Z719 u80 80),(R (R Z5086 u84 84) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5809 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6850,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),Z3729,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u104 104),Z6052,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2605 113),(R Z7266 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4280 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1323,(R (R Z5451 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2157,(R (R Z6330 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u103 Z2827 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z542,(R (R (R Z4856 u60 60) u96 96) u124 124),Z542,Z542⟩,⟨(R Z1439 u60 60),(R Z5654 u96 96),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2281,(R Z6624 u104 104),Z2281,Z2281⟩,⟨(R Z3258 u128 128),(R Z7797 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),(R (R Z5146 u96 96) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1759,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2507 113),Z6918,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨(R u88 Z1132 88),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1947,Z6120,Z1947,Z1947⟩,⟨(R Z2653 u60 60),Z7314,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4567,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5497 u126 126),Z1356,Z1356⟩,⟨Z2188,Z6406,Z2188,Z2188⟩,⟨(R u88 Z2873 88),Z7490,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z563,(R Z4910 u96 96),Z563,Z563⟩,⟨(R u93 Z1487 93),(R Z5700 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6696,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R Z5196 u84 84),Z927,Z927⟩,⟨Z1815,Z5962,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z7054,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R u88 Z1177 88),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2022 103),Z6210,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2734,(R (R Z7402 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z495,(R (R Z4711 u60 60) u124 124),Z495,Z495⟩,⟨Z1385,(R Z5541 u96 96),Z1385,Z1385⟩,⟨Z2222,Z6512,Z2222,Z2222⟩,⟨(R Z2968 u60 60),Z7554,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z593,Z4992,Z593,Z593⟩,⟨(R u29 Z1505 29),(R (R Z5736 u96 96) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5059,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6830,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z167,Z3690,Z167,Z167⟩,⟨Z997,Z5271,Z997,Z997⟩,⟨Z1837,Z6016,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4179 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2056,(R (R Z6300 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2783,(R (R Z7439 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z518,Z4775,Z518,Z518⟩,⟨Z1413,Z5610,Z1413,Z1413⟩,⟨Z2260,Z6576,Z2260,Z2260⟩,⟨(R Z3049 u124 124),(R Z7745 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,Z5110,Z724,Z724⟩,⟨Z1712,(R (R (R Z5814 u60 60) u124 124) u126 126),Z1712,Z1712⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6858 u104 104),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,(R Z5340 u84 84),Z1095,Z1095⟩,⟨(R Z1870 u104 104),Z6068,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2615 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,(R (R Z4358 u60 60) u124 124),Z380,Z380⟩,⟨Z1330,(R Z5459 u96 96),Z1330,Z1330⟩,⟨Z2171,(R (R Z6338 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2840,(R (R Z7459 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5662 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R Z2291 u124 124),Z6640,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3263,Z7818,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5160,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z5865,Z1763,Z1763⟩,⟨(R u113 Z2511 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3816,Z281,Z281⟩,⟨(R u88 Z1137 88),(R (R Z5366 u84 84) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1968,Z6142,Z1968,Z1968⟩,⟨(R Z2675 u124 124),Z7322,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z471,(R (R Z4611 u60 60) u124 124),Z471,Z471⟩,⟨Z1360,(R (R Z5503 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2197,Z6424,Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z7512,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z568,(R (R Z4934 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1491 93),(R Z5708 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5205 u60 60) u84 84) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,(R (R Z5972 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨(R u88 Z1181 88),(R Z5386 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6224,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2748,(R (R Z7406 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z499,(R (R (R Z4724 u60 60) u124 124) u126 126),Z499,Z499⟩,⟨Z1393,(R (R Z5548 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2229,Z6524,Z2229,Z2229⟩,⟨(R (R Z2994 u124 124) u126 126),Z7603,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z600,(R (R (R Z5009 u60 60) u96 96) u124 124),Z600,Z600⟩,⟨(R u29 Z1509 29),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R (R Z5070 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),Z5796,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6837,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨Z1004,(R (R Z5282 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1848,Z6024,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z7212,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4229,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,(R (R Z7444 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z525,(R Z4794 u84 84),Z525,Z525⟩,⟨Z1418,(R (R Z5640 u60 60) u124 124),Z1418,Z1418⟩,⟨(R Z2268 u60 60),Z6588,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7760,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),Z5122,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,(R (R Z5844 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2494 49),Z6864,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z5347 u84 84),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z6080,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R (R Z7300 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4458 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1347,(R Z5463 u96 96),Z1347,Z1347⟩,⟨Z2178,(R (R Z6344 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2846,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z551,(R (R Z4886 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1469 29),Z5673,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6656,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R (R (R Z5869 u60 60) u124 124) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3842,Z285,Z285⟩,⟨Z1148,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1148,Z1148⟩,⟨(R Z1973 u104 104),Z6158,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7350,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z478,(R (R Z4662 u60 60) u124 124),Z478,Z478⟩,⟨Z1369,(R Z5521 u96 96),Z1369,Z1369⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z7518,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z575,(R Z4946 u84 84),Z575,Z575⟩,⟨(R u93 Z1495 93),(R Z5718 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6755,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z957,Z5230,Z957,Z957⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z7089,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z314,Z3881,Z314,Z314⟩,⟨(R u88 Z1230 88),(R Z5399 u84 84),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2042,Z6251,Z2042,Z2042⟩,⟨Z2755,(R (R Z7412 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z503,Z4733,Z503,Z503⟩,⟨Z1400,(R (R Z5569 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2237,Z6542,Z2237,Z2237⟩,⟨Z2999,Z7692,Z2999,Z2999⟩⟩,⟨⟨Z607,Z5037,Z607,Z607⟩,⟨(R u93 Z1534 93),(R (R Z5748 u96 96) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z696,(R (R Z5077 u84 84) u96 96),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5802,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2440,Z6843,Z2440,Z2440⟩⟩,⟨⟨(R Z188 u84 84),Z3719,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1014 u24 24),(R (R Z5304 u60 60) u124 124),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1858,Z6040,Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z7248,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,(R Z4274 u84 84),Z354,Z354⟩,⟨Z1310,Z5426,Z1310,Z1310⟩,⟨Z2150,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2150,Z2150⟩,⟨(R u103 Z2819 103),(R (R Z7448 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z536,Z4831,Z536,Z536⟩,⟨Z1425,(R (R Z5647 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2273,(R Z6608 u104 104),Z2273,Z2273⟩,⟨(R u64 Z3169 64),(R Z7774 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z768,(R Z5139 u96 96),Z768,Z768⟩,⟨Z1750,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2500 49),Z6875,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z262,Z3793,Z262,Z262⟩,⟨Z1120,(R Z5354 u84 84),Z1120,Z1120⟩,⟨Z1936,Z6094,Z1936,Z1936⟩,⟨(R Z2649 u60 60),(R (R Z7305 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R (R Z5478 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2184,Z6359,Z2184,Z2184⟩,⟨(R u64 Z2854 64),(R (R Z7477 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z559,Z4897,Z559,Z559⟩,⟨(R u29 Z1483 29),(R Z5678 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z906,Z5186,Z906,Z906⟩,⟨(R u103 Z1798 103),Z5954,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2519 113),(R Z6984 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z289,Z3848,Z289,Z289⟩,⟨(R Z1169 u24 24),(R Z5375 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2015 103),Z6194,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2688 49),Z7383,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z488,(R (R Z4698 u60 60) u124 124),Z488,Z488⟩,⟨Z1381,(R Z5533 u96 96),Z1381,Z1381⟩,⟨Z2214,Z6496,Z2214,Z2214⟩,⟨Z2946,Z7532,Z2946,Z2946⟩⟩,⟨⟨Z585,(R (R Z4976 u60 60) u124 124),Z585,Z585⟩,⟨(R u29 Z1501 29),(R (R Z5723 u96 96) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3352⟩⟩,⟨⟨⟨Z158,Z3642,Z158,Z158⟩,⟨(R Z983 u84 84),Z5249,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1829,Z5994,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R Z7180 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z4083,Z329,Z329⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R Z5403 u84 84),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z2046,Z6270,Z2046,Z2046⟩,⟨Z2763,(R (R Z7417 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z508,Z4744,Z508,Z508⟩,⟨Z1404,Z5580,Z1404,Z1404⟩,⟨Z2241,Z6552,Z2241,Z2241⟩,⟨Z3037,(R Z7706 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z614 u80 80),Z5047,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1555 29),Z5757,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6795,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),Z5774,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6812,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z164,Z3651,Z164,Z164⟩,⟨Z991,(R Z5262 u96 96),Z991,Z991⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4162,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1254,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1254,Z1254⟩,⟨(R Z2053 u39 39),(R (R Z6295 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2776,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z513,Z4761,Z513,Z513⟩,⟨Z1410,(R Z5602 u96 96),Z1410,Z1410⟩,⟨Z2249,Z6562,Z2249,Z2249⟩,⟨(R Z3046 u124 124),(R Z7741 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),(R (R Z5099 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5810,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6853,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z193 u84 84),Z3732,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),(R Z5318 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u104 104),Z6060,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2612 113),Z7278,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4288 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,(R Z5452 u126 126),Z1327,Z1327⟩,⟨Z2158,(R (R Z6332 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u103 Z2830 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z543,Z4859,Z543,Z543⟩,⟨Z1442,(R Z5657 u96 96),Z1442,Z1442⟩,⟨Z2283,Z6630,Z2283,Z2283⟩,⟨(R Z3259 u128 128),(R Z7803 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z776,(R Z5147 u96 96),Z776,Z776⟩,⟨Z1760,(R (R Z5861 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2508 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z3800,Z275,Z275⟩,⟨(R u88 Z1133 88),(R (R Z5361 u84 84) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1950,Z6128,Z1950,Z1950⟩,⟨(R Z2654 u60 60),Z7317,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z455,(R Z4582 u126 126),Z455,Z455⟩,⟨Z1357,(R (R Z5500 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2189,Z6408,Z2189,Z2189⟩,⟨(R u88 Z2879 88),Z7495,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z564,Z4911,Z564,Z564⟩,⟨(R u93 Z1488 93),Z5701,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z929,(R (R Z5197 u84 84) u96 96),Z929,Z929⟩,⟨Z1818,Z5964,Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨(R u88 Z1178 88),(R (R Z5380 u84 84) u126 126),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6216,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2736,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2736,Z2736⟩⟩,⟨⟨Z496,(R (R Z4712 u60 60) u124 124),Z496,Z496⟩,⟨Z1388,Z5542,Z1388,Z1388⟩,⟨Z2223,Z6516,Z2223,Z2223⟩,⟨(R Z2970 u60 60),Z7582,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z594,(R (R Z4999 u60 60) u124 124),Z594,Z594⟩,⟨(R u29 Z1506 29),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5061,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6831 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z172,Z3691,Z172,Z172⟩,⟨Z998,(R (R Z5274 u60 60) u124 124),Z998,Z998⟩,⟨Z1838,Z6018,Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4198,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),(R (R Z5413 u84 84) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2784 u126 126),(R (R Z7440 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z519,(R (R Z4781 u60 60) u124 124),Z519,Z519⟩,⟨Z1414,Z5611,Z1414,Z1414⟩,⟨(R Z2263 u60 60),Z6578,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3050 u124 124),(R Z7746 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z741,(R (R Z5112 u60 60) u124 124),Z741,Z741⟩,⟨Z1723,(R (R Z5815 u60 60) u124 124),Z1723,Z1723⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z6860 u104 104),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,(R (R Z5341 u84 84) u96 96),Z1101,Z1101⟩,⟨Z1871,(R Z6072 u104 104),Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4362 u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1335,(R Z5460 u96 96),Z1335,Z1335⟩,⟨Z2173,(R (R Z6341 u16 16) u80 80),Z2173,Z2173⟩,⟨Z2841,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z547,(R (R Z4865 u60 60) u124 124),Z547,Z547⟩,⟨(R (R Z1463 u84 84) u124 124),Z5663,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2292 u124 124),Z6642,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u64 Z3266 64),Z7833,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5162 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R (R Z5866 u60 60) u124 124) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3818,Z282,Z282⟩,⟨Z1138,(R (R Z5367 u84 84) u96 96),Z1138,Z1138⟩,⟨Z1969,Z6146,Z1969,Z1969⟩,⟨(R (R Z2676 u84 84) u124 124),Z7327,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z472,(R (R Z4612 u60 60) u124 124),Z472,Z472⟩,⟨Z1362,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1362,Z1362⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R u49 Z2902 49),Z7515,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z569,(R Z4939 u84 84),Z569,Z569⟩,⟨(R u93 Z1492 93),(R Z5711 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),(R (R Z5206 u84 84) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z299,Z3876,Z299,Z299⟩,⟨(R u88 Z1183 88),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6226,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2749,(R (R Z7407 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z500,(R (R Z4726 u60 60) u124 124),Z500,Z500⟩,⟨Z1394,Z5552,Z1394,Z1394⟩,⟨Z2231,Z6534,Z2231,Z2231⟩,⟨(R (R Z2995 u124 124) u126 126),Z7618,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z601,Z5014,Z601,Z601⟩,⟨(R u29 Z1510 29),(R (R Z5745 u96 96) u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R Z5073 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6840 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z180,Z3715,Z180,Z180⟩,⟨Z1005,Z5292,Z1005,Z1005⟩,⟨Z1852,Z6032,Z1852,Z1852⟩,⟨(R u49 Z2588 49),Z7213,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4243 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,(R (R Z5417 u84 84) u126 126),Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z530,(R (R (R Z4796 u60 60) u84 84) u124 124),Z530,Z530⟩,⟨Z1419,(R (R Z5644 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2269,Z6596,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7769 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),(R (R Z5124 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,(R Z5845 u126 126),Z1736,Z1736⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨(R Z1116 u24 24),(R (R (R Z5349 u60 60) u84 84) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6084,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2640,(R (R Z7301 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z406,(R (R Z4502 u60 60) u124 124),Z406,Z406⟩,⟨Z1348,Z5467,Z1348,Z1348⟩,⟨Z2180,Z6350,Z2180,Z2180⟩,⟨(R u64 Z2848 64),(R (R Z7471 u16 16) u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z555,(R (R Z4891 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1470 29),Z5674,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),Z6660,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5182,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z5870 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2516 113),Z6948,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3843,Z286,Z286⟩,⟨Z1160,(R (R (R Z5371 u84 84) u96 96) u126 126),Z1160,Z1160⟩,⟨(R Z1974 u104 104),Z6170,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7354 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z481,(R (R Z4663 u60 60) u124 124),Z481,Z481⟩,⟨Z1370,Z5525,Z1370,Z1370⟩,⟨Z2210,Z6436,Z2210,Z2210⟩,⟨(R u113 Z2933 113),Z7522,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,(R Z4947 u84 84),Z579,Z579⟩,⟨(R u93 Z1497 93),(R Z5720 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z6756 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z959,(R (R Z5232 u60 60) u124 124),Z959,Z959⟩,⟨Z1826,Z5988,Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4042 u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1231 88),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2043,Z6254,Z2043,Z2043⟩,⟨Z2757,(R (R Z7413 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z504,Z4734,Z504,Z504⟩,⟨Z1401,(R (R Z5574 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2238,Z6544,Z2238,Z2238⟩,⟨Z3012,(R Z7697 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z611,Z5038,Z611,Z611⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R (R (R Z5750 u60 60) u96 96) u124 124) u126 126),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u109 Z2360 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z714,(R Z5081 u84 84),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5804 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 Z2443 64),Z6845,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨Z1042,(R Z5305 u126 126),Z1042,Z1042⟩,⟨Z1859,(R (R Z6041 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z7249 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,(R Z4275 u84 84),Z357,Z357⟩,⟨Z1316,(R (R Z5428 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2151,(R (R Z6322 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u103 Z2821 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z537,(R (R Z4835 u60 60) u124 124),Z537,Z537⟩,⟨Z1427,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1427,Z1427⟩,⟨Z2275,(R Z6612 u104 104),Z2275,Z2275⟩,⟨Z3183,Z7776,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R Z5141 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1752,(R (R Z5851 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u49 Z2502 49),Z6881,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z263,Z3794,Z263,Z263⟩,⟨(R u88 Z1122 88),(R Z5356 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1937,Z6102,Z1937,Z1937⟩,⟨(R Z2650 u60 60),Z7307,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5491 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2185,Z6362,Z2185,Z2185⟩,⟨(R u64 Z2857 64),(R (R Z7481 u16 16) u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z560,(R (R Z4898 u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1484 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6680,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z907,(R (R Z5187 u60 60) u124 124),Z907,Z907⟩,⟨(R u103 Z1808 103),Z5956,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),Z6986,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z290,Z3850,Z290,Z290⟩,⟨(R Z1170 u24 24),(R Z5376 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2016 103),(R Z6204 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2708 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,(R (R Z4699 u60 60) u124 124),Z489,Z489⟩,⟨Z1382,(R Z5535 u96 96),Z1382,Z1382⟩,⟨Z2217,(R Z6504 u104 104),Z2217,Z2217⟩,⟨Z2952,Z7533,Z2952,Z2952⟩⟩,⟨⟨(R Z588 u16 16),(R Z4980 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5724 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6769,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3353⟩⟩,⟨⟨⟨Z159,Z3644,Z159,Z159⟩,⟨(R Z984 u84 84),Z5253,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,Z5996,Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4094,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),(R Z5404 u84 84),(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨Z2048,Z6282,Z2048,Z2048⟩,⟨Z2764,(R (R Z7418 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z509,Z4745,Z509,Z509⟩,⟨Z1406,(R (R Z5581 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2242,Z6554,Z2242,Z2242⟩,⟨Z3038,(R Z7707 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5048 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z6800,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27176 ok27176)
