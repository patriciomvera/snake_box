import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775456473) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 7895963147455695224848) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504451858438) (lf 7527172394363048755240) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7047258149) (lf 118756383326216) (lf 7047258149) (lf 7047258149))) (node (node (lf 92918464454789) (lf 141304224555201) (lf 92918464454789) (lf 92918464454789)) (node (lf 3691421747) (lf 131952670539816) (lf 3691421747) (lf 3691421747)) (node (lf 16040845455) (lf 8855392030659290234956) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052579048063176) (lf 101164599672846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745222791) (lf 3391789) (lf 11745222791) (lf 11745222791)) (node (lf 135802505322663) (lf 136353133035596) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 1130504671606538262) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773485231) (lf 8560118002699601379364) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546511) (lf 3162467) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 105565330604086) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 138001863278660) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618513108) (lf 17181769832) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2483101701) (lf 9187586568371679461560) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8855355968876922372112) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 7379508371979579588652) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 140746615734280) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 100067235512366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192721) (lf 85221278531592) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792478797) (lf 81369229738004) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 138553498501216) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603593) (lf 1130537657895387172) (lf 48934106603593) (lf 48934106603593)) (node (lf 1657386792527921232) (lf 101166210285606) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 29140078338053) (lf 3342709) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341855) (lf 136352864600136) (lf 8523341855) (lf 8523341855)) (node (lf 1135030266232471756) (lf 118757658394704) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 113039213253971786519461942) (lf 107757508804676) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 11074183301) (lf 9445872513900345131228) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 1572928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044953874296242312) (lf 7379517383576880857140) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257831) (lf 666609716033650700) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3178765) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 136351522422836) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 135249997512726) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116560313360530) (lf 3227975) (lf 116560313360530) (lf 116560313360530)) (node (lf 1116998273120780456) (lf 136350046027806) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136903762043093) (lf 12349038648) (lf 136903762043093) (lf 136903762043093)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026919682631049348) (lf 3359103) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 175926223028284) (lf 139654620758136) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587295) (lf 1130537662727225452) (lf 17114587295) (lf 17114587295)) (node (lf 140204310323383) (lf 135247849717830) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10134560903) (lf 9408965512754617893054) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 8855355989767643299894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803303) (lf 882782498147827724) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961448981879765196810) (lf 3359007) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93696104730989123407855654) (lf 117660629778496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 10403037198) (lf 119311307415701) (lf 119311307415701)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 3359063) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 16375832692) (lf 778323) (lf 778323)) (node (lf 139104933028083) (lf 16509747270) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1035927981531660455) (lf 112159850332176) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907840344261) (lf 7379508364282998194206) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1153003977105915912) (lf 843877) (lf 843877)) (node (lf 66528306077785) (lf 1099005860212703312) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 155659) (lf 141303956283609) (lf 155659) (lf 155659)) (node (lf 128105521160359) (lf 8855220860888101011472) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 9150485872852442087464) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 8560117987306438590472) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 141303419248833) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 130856783528078) (lf 9372026965513663807564) (lf 130856783528078) (lf 130856783528078)) (node (lf 9150666052579047833768) (lf 127552879132686) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9346855575561) (lf 3457327) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 123159530176596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 137998776270870) (lf 135804250415315) (lf 135804250415315)) (node (lf 16040911023) (lf 9002893903664964468772) (lf 16040911023) (lf 16040911023))) (node (node (lf 8191210140077751713934) (lf 3178857) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 138550679928886) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 10402529350) (lf 6510321749) (lf 6510321749)) (node (lf 9298262528114529304756) (lf 17181818990) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630618117) (lf 1024123) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 9298113855443775946768) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 8265042159511796252716) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 1107960283043332104) (lf 7986815079) (lf 7986815079))) (node (node (lf 42332338626571) (lf 3375365) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025331) (lf 116559910174766) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078755344) (lf 972862740790706184) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 68727060930637) (lf 140747421122580) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 138555109113976) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882121) (lf 1130504672680280102) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303419347177) (lf 134151559610406) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10773348927599370608644) (lf 3424633) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114341567) (lf 136353133035596) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 138004682096720) (lf 8523604055) (lf 8523604055)) (node (lf 136905775538391) (lf 972885277557784644) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1105927) (lf 9335178535360133824700) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1753174) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 7896107282434980642868) (lf 15772262603) (lf 15772262603)) (node (lf 1108016365787996326) (lf 90169349013516) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7527046280383705464964) (lf 3211535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 1130494775330652172) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104396091565) (lf 972859988790345750) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836371475) (lf 3244363) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 95668786282536) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 1269830) (lf 123709622493385) (lf 123709622493385)) (node (lf 9224480056519836713138) (lf 13153910852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10847144907794660253702) (lf 3473791) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17248559295) (lf 9150341752166807830558) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600517712) (lf 140753998405750) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363702) (lf 140751984590918) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208417415) (lf 141304359002305) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 131951999451166) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 9298122883533751631926) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915945) (lf 1098955282677628940) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956875) (lf 3490079) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 139650862661696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206549) (lf 1130494775867523092) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438324271) (lf 1153012775078117412) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963857191810515078) (lf 3211609) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 131952938975276) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 2097307) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576181) (lf 15838576720) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1384489) (lf 136349106503696) (lf 1384489) (lf 1384489)) (node (lf 125907571875973) (lf 9371909846634584522782) (lf 125907571875973) (lf 125907571875973)) (node (lf 1594336947366314084) (lf 8560027915313891016712) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 13872496543863466164312) (lf 140753863868496) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204357) (lf 136905641107641) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 9297969740255699828752) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 8855355982071061905448) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 7969876220142187741192) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294115631236) (lf 9482770506746634698944) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1089971177462849682) (lf 112161729380396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843418185) (lf 138004682096667) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040960235) (lf 90169885884436) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 3424567) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101266) (lf 1130538756467507222) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 62129856946281) (lf 1044925280483328036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15101075601) (lf 3244399) (lf 15101075601) (lf 15101075601)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 127553751547974) (lf 8389369941) (lf 8389369941)) (node (lf 66528440377399) (lf 101160439038008) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 78582687194285503361908741) (lf 2056435) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1053937981860438154) (lf 9372026932528314974224) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502109321) (lf 8855392013067104190508) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 9003056017858387312648) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 138550143057966) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 1130533257969762312) (lf 5704933395) (lf 5704933395)) (node (lf 68726792429613) (lf 90170020102166) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 94568603549726) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 137999850012710) (lf 66526963769417) (lf 66526963769417)) (node (lf 140753663541484) (lf 1044926379994955814) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99517145063557) (lf 3219847) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 136353669906516) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 17181925456) (lf 1843423) (lf 1843423)) (node (lf 140204444672183) (lf 140750642348100) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4764803079) (lf 14093884496544902398014) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 2064508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 9298059832039456702516) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 7969732107153134878732) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3522833) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 85221546967052) (lf 119311307530437) (lf 119311307530437)) (node (lf 130307497500845) (lf 1153040261929697302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044239291965458) (lf 3490125) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 94905178124558540946620442) (lf 116559507521576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627905638600) (lf 14496784472) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727597867061) (lf 130855037943876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96218610196615) (lf 86871082516496) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 7379472335485979164702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457315920) (lf 78074452492296) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372058511608756486326) (lf 140753326932038) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9740205138888510980100) (lf 141304358904033) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 95668786282536) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 8855355999663247949896) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 6125057700878335901710) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96217938927759) (lf 3260709) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505339063) (lf 123158724870216) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 137998641971220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192090799) (lf 11006509092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 3318163) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 98967723868206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 138001057972280) (lf 2056413) (lf 2056413)) (node (lf 139104933028021) (lf 127557845188696) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31338833174537) (lf 95667175669776) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276964864197) (lf 7379481348182792060968) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925351) (lf 747672309632122888) (lf 1925351) (lf 1925351)) (node (lf 13872496542763149099064) (lf 1153056759033544792) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 80273610948740) (lf 136904835801273) (lf 80273610948740) (lf 80273610948740)) (node (lf 1044928033423917192) (lf 7527172381168909221904) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 8855392010868080934952) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 972852292208869384) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 136350985551916) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 16845438984) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943787) (lf 127553281785876) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 3359035) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558569) (lf 138552827412566) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568621101206) (lf 1130504672546062372) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13577312605488510992464) (lf 1153040262869221412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 123158188507280) (lf 3457393) (lf 123158188507280) (lf 123158188507280)) (node (lf 4228309023) (lf 112163608428616) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 135250333057094) (lf 16980386013) (lf 16980386013)) (node (lf 66528440148023) (lf 1044936275599687736) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13221568645) (lf 14020088513050675347516) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 1409068) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118760746287240) (lf 7896026214343152943150) (lf 118760746287240) (lf 118760746287240)) (node (lf 6912794663) (lf 1153056753664835592) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 3227913) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025317) (lf 109963242962996) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 140747891343368) (lf 16309215443) (lf 16309215443)) (node (lf 132507057873069) (lf 747680006213517334) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 3293509) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614280873) (lf 109961766567966) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900407449987498056) (lf 1130534359494672422) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986913395) (lf 1153040263003439142) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229436549) (lf 3441021) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 140751984877656) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421719) (lf 1153055658179723332) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617434119) (lf 9445881521099734106334) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 7896107283534492270646) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 9395814412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25840603750411) (lf 3211543) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258007) (lf 139650191573046) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510599237829) (lf 1130538755796418572) (lf 121510599237829) (lf 121510599237829)) (node (lf 8855504637150434525356) (lf 91270471270436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 3293521) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 136350717116456) (lf 1548443) (lf 1548443)) (node (lf 1117015867454554312) (lf 15838961772) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112434676557187077582389300) (lf 14496235590) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 127004935774343) (lf 98965710602256) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953868503918762827780) (lf 7527055295275178770462) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15101305049) (lf 8559955857719852957704) (lf 15101305049) (lf 15101305049)) (node (lf 66528440393785) (lf 1062968266563715152) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9740205152083120300036) (lf 141304224751841) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071961176664260750) (lf 109962437656616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 8855446071655795523656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905372803273) (lf 7969732108252646506510) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671480971) (lf 3260711) (lf 10671480971) (lf 10671480971)) (node (lf 100617327796375) (lf 139651399532616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1130493676490096662) (lf 1761367) (lf 1761367)) (node (lf 17114734831) (lf 130852890460196) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302559) (lf 3473761) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 138550143057966) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 1130538758749208632) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 135254426697816) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276964839556) (lf 9371729708147047514152) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069)) (lf 136905775554745))))) (node (node (node (node (node (lf 90117) (lf 136905775456441) (lf 90117) (lf 90117)) (node (lf 92919941079177) (lf 9150341744470226436112) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468229559387742214) (lf 7896107275837910876200) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499205) (lf 141303956250849) (lf 110510650499205) (lf 110510650499205)) (node (lf 3557187603) (lf 136350717116456) (lf 3557187603) (lf 3557187603)) (node (lf 15973728458) (lf 9298113888429124780108) (lf 15973728458) (lf 15973728458)) (node (lf 9150666052579048063144) (lf 107761669537806) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745353871) (lf 3457325) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 1130511268676403222) (lf 65426781003799) (lf 65426781003799)) (node (lf 16040943791) (lf 1153022670682914852) (lf 16040943791) (lf 16040943791))) (node (node (lf 12819095703) (lf 3195235) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1130522266879852612) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513076) (lf 135255768875116) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630585349) (lf 9445854497302006923448) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 9150503874056812068880) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 7527082324569524437036) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 972852292208951304) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 105564793733166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755400) (lf 137997836664840) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792478765) (lf 1044916484390305812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 66524279119913) (lf 136355548954736) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1130538757407031332) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192107241) (lf 11140726822) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 138003205521488) (lf 6510338135) (lf 6510338135)) (node (lf 113038991888536552793096246) (lf 972885277557702724) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13221666949) (lf 9445872513900345131196) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1638472) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7896026217641687826484) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 6051207673089068548108) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3244301) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610195) (lf 738667307118845964) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507057823949) (lf 17181098006) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087049461892) (lf 3260743) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1116998273120764072) (lf 138549069316126) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 123709622509769) (lf 16845832248) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880275) (lf 129754720993336) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (node (lf 175926223028280) (lf 139654889193596) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 1130537662861443182) (lf 1843297) (lf 1843297)) (node (lf 140204310192311) (lf 17180524614) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11208302727) (lf 141304359002361) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 116558836432926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 8855392018564662329398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 7969876222341210996748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448981879765196806) (lf 3408159) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104730989123407855638) (lf 123158187999296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 16845488142) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826572574827) (lf 8560036937906308562980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782210711) (lf 3408215) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 109962706092076) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 16846323828) (lf 778315) (lf 778315)) (node (lf 136905641320661) (lf 2097222) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1035923583082487942) (lf 116557896908816) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713432342661) (lf 9371756724247253647390) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 6125057697579801018376) (lf 942181) (lf 942181)) (node (lf 66528306077753) (lf 140753058463824) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1161938600137375748) (lf 141303956283577) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104447402121) (lf 9371729694952907980816) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 9298059825442386935848) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 1153022668803866632) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 9482770506747171700960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 15973728398) (lf 9298122900026426048596) (lf 15973728398) (lf 15973728398)) (node (lf 9150666052578913616040) (lf 129751902421006) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898509) (lf 3506479) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076626847213796245654) (lf 131955623329876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 1130522263792844822) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718383) (lf 9076680879959936892964) (lf 17114718383) (lf 17114718383))) (node (node (lf 12953313425) (lf 3211625) (lf 12953313425) (lf 12953313425)) (node (lf 16980091053) (lf 139650191573046) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 16844980294) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040562678857908) (lf 17181868148) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2483200005) (lf 1040507) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 9150548910053085855760) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9150485875051465343020) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 140746615816200) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740152582149) (lf 3416479) (lf 24740152582149) (lf 24740152582149)) (node (lf 99517816152213) (lf 117659421818926) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078722576) (lf 1130522262853320712) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 68727060930605) (lf 1153040261795479572) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974313) (lf 139654620758136) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287332425) (lf 91269867552806) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153054011731837160) (lf 17181229094) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 138552156323916) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 138005084799056) (lf 6376054815) (lf 6376054815)) (node (lf 136905775538359) (lf 1044942872669454404) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1006706695) (lf 2089087) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 1835104) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 8265042163909842763828) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 6789140486433576091660) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 3244303) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857884217955877012) (lf 112162400469046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 10403020812) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057627309) (lf 1107967979624726550) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836371463) (lf 3342667) (lf 47830836371463) (lf 47830836371463)) (node (lf 516147) (lf 100066832859176) (lf 516147) (lf 516147)) (node (lf 136904298930389) (lf 2056262) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007157) (lf 13153992772) (lf 2007157) (lf 2007157))) (node (node (lf 10847144912192706764806) (lf 3506559) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953559225) (lf 9297915704756752678942) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 140754334695542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968232630) (lf 1099005860212703302) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 747680011046158471) (lf 141304358969585) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 131403384971431) (lf 136350046027806) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 9371909859828724056118) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608430249) (lf 140746884251660) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87420906365063) (lf 3178789) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957927) (lf 112163608428616) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 10403086356) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503521126143666995246) (lf 101166076067876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870386419851410) (lf 3277145) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 136350985551916) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 2097403) (lf 1827037) (lf 1827037)) (node (lf 134706483601589) (lf 15972810832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31338833174565) (lf 138548129792016) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 9372062969021915398174) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581)) (node (lf 13872496543863466164280) (lf 140753998102608) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1138823) (lf 141303956185305) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 9150404794865009737744) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 9150503887250951602216) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 9482770504547611443392) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 138005084799003) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726091) (lf 9076536755975767752724) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 3506487) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953558581) (lf 123159664394326) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917878962176150) (lf 1130494776941264932) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 62129856946257) (lf 140748494782500) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12886196368) (lf 3285391) (lf 12886196368) (lf 12886196368)) (node (lf 4362592287) (lf 131954281152576) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 138004279394374) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511271) (lf 1107986671322316856) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 9463472261) (lf 2056427) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 9372062961325334003728) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9150666019036560490540) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1153049057083326472) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270329483274) (lf 3383707) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103916265447573) (lf 139649654702126) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 1098963530357309448) (lf 14430150867) (lf 14430150867)) (node (lf 68726792233005) (lf 7231862349700968775702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 95668115193886) (lf 136901614297257) (lf 136901614297257)) (node (lf 103972048137830297584173128) (lf 1044926383417786406) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140753663541480) (lf 972868784883367974) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 125906229469349) (lf 3375485) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 138552693194836) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1044953871208480856) (lf 17114603743) (lf 17114603743)) (node (lf 136905775440087) (lf 8560262135479863541828) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1543626759) (lf 14093884496544365527102) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 2080894) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162635) (lf 9371846808334429126708) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500509225) (lf 8560027917512914272268) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204107) (lf 3195157) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508519) (lf 131953610063926) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 972862741059141644) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127393965) (lf 1153049058022850582) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044238822162438) (lf 3178833) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 117659019165736) (lf 1564861) (lf 1564861)) (node (lf 1117015867454570708) (lf 16846094424) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528305913909) (lf 134153572876356) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 127005338443943) (lf 92368640737296) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 9150359766565317345310) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 81372987424776) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2039929) (lf 140753863868486) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79791760605864921497911300) (lf 141304358904001) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 855780147877691534) (lf 98967321215016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464516) (lf 9298113886230101524552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835899593) (lf 90169483231246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671497359) (lf 3309861) (lf 10671497359) (lf 10671497359)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 137998642053140) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735783) (lf 118758262374436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302683) (lf 3375457) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1130522266074546232) (lf 1810587) (lf 1810587)) (node (lf 136905641205973) (lf 129756868477016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 57728185999399) (lf 116557896908816) (lf 57728185999399) (lf 57728185999399)) (node (lf 954875284611965060) (lf 7527055300772736909352) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990887) (lf 747672310303211528) (lf 1990887) (lf 1990887)) (node (lf 141303956300021) (lf 1153056760107286632) (lf 141303956300021) (lf 141303956300021))))) (node (node (node (node (lf 1089541) (lf 9445854497302812360920) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 7822320286348798918672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852101) (lf 8855446054063609479208) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 1044909887320539144) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3195139) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 138550008840236) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 828747552714588168) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224444023324234301610) (lf 129752305074196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 3391803) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 139652339056726) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 90170355925028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1657386792662171752) (lf 9076843009546522525732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15033958544) (lf 3482023) (lf 15033958544) (lf 15033958544)) (node (lf 8523341879) (lf 116561655005256) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 138005219033158) (lf 14832804045) (lf 14832804045)) (node (lf 69826975260759) (lf 1098979471933440056) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 14020088513050675216444) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 1425454) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127556839309448) (lf 9150404811357684154414) (lf 127556839309448) (lf 127556839309448)) (node (lf 108203214782563847118569510) (lf 78074720927756) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112711552835723) (lf 3260681) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 112162266251316) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 698139315498287116) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639757) (lf 10066903062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 3342661) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184553) (lf 116558836432926) (lf 136902151184553) (lf 136902151184553)) (node (lf 12691900407449987481672) (lf 1130537658029604902) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 7986896979) (lf 107764488110136) (lf 7986896979) (lf 7986896979))) (node (node (lf 1026919682631073957) (lf 3473789) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1441187619047702584) (lf 138552827412566) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 140754334449752) (lf 14967038111) (lf 14967038111)) (node (lf 140204310421687) (lf 118753162035270) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764917767) (lf 9445881521099734106302) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 100066161770526) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 9150485880549023481910) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 9395896332) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603750407) (lf 3227927) (lf 25840603750407) (lf 25840603750407)) (node (lf 65425170161703) (lf 109964048269376) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007239381) (lf 1130484879860072462) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368015970476) (lf 6789149506826970382372) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532435) (lf 3375445) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 138549740404776) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 16846258284) (lf 778333) (lf 778333)) (node (lf 112434676557187077582258228) (lf 15570108486) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 100617059360903) (lf 100065222246416) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512800755716) (lf 8855220868584682405918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17248821469) (lf 6124994647185017716744) (lf 17248821469) (lf 17248821469)) (node (lf 66528440295513) (lf 1098997064119550032) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 92918464454791) (lf 141304224751809) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664227982) (lf 112161460944936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 9150593976835685220424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 9002749776382260445198) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222795) (lf 3309863) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 117661435084876) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 1130494776001740822) (lf 48934106587159) (lf 48934106587159)) (node (lf 140203907735727) (lf 134151425392676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551960965571011592206) (lf 3490145) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 139649654702126) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 140754334187576) (lf 1826971) (lf 1826971)) (node (lf 139104664461493) (lf 17181638744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727112224777) (lf 6715371526736136437776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468229559387750471) (lf 7379508369780556333096) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437)) (lf 141303956300009))))) (node (node (node (node (node (lf 90119) (lf 136905775325369) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 9371702673355143708688) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 134149546344456) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 141303956250817) (lf 110512261111941) (lf 110512261111941)) (node (lf 12282405043) (lf 138549740404776) (lf 12282405043) (lf 12282405043)) (node (lf 14899822734) (lf 9150666036628746534988) (lf 14899822734) (lf 14899822734)) (node (lf 8855486620552901755048) (lf 9530114062) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6420178585566483398790) (lf 3506477) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010591510958326464662) (lf 139651667968076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 85222218055702) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718439) (lf 882795691616272420) (lf 17114718439) (lf 17114718439))) (node (node (lf 14966579351) (lf 3228003) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 112162400469046) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 1044942876092203076) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618382004) (lf 17181802604) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1409392645) (lf 9445854496202495295672) (lf 1409392645) (lf 1409392645)) (node (lf 7181033515) (lf 9371864802941729341456) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 7379517379178834346028) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1044909887320621064) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3326211) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632368042000) (lf 85221278613512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727060930661) (lf 140747421040660) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 138554572243056) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287348809) (lf 11141341222) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419363565) (lf 118758396592166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10773348923201055662084) (lf 3277175) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953575599) (lf 116561923440716) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 127553751547984) (lf 8523620447) (lf 8523620447)) (node (lf 113039213253971785714155574) (lf 1044942872669372484) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 13221798021) (lf 9445872513900345000124) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1671244) (lf 130303739125925) (lf 130303739125925)) (node (lf 1486246156249423882) (lf 7379562419573154644020) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 16040911015) (lf 1153003977374351372) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 3326221) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 738667312957390860) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057823917) (lf 82468741365782) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 116560313360516) (lf 3293511) (lf 116560313360516) (lf 116560313360516)) (node (lf 516157) (lf 139648580960286) (lf 516157) (lf 516157)) (node (lf 136904298930391) (lf 13154607172) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577880243) (lf 135252279214136) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724216359) (lf 3408255) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223011896) (lf 6641584558137745408030) (lf 175926223011896) (lf 175926223011896)) (node (lf 53332690018385) (lf 1130538762775740532) (lf 53332690018385) (lf 53332690018385)) (node (lf 135805189939383) (lf 1044953867785797702) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10134610055) (lf 141304359002353) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 117658348077086) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 972854491232206860) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87420906365067) (lf 3440927) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104703966975552176150) (lf 136352327729216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 1130485979774369812) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856897071) (lf 9002758795676143108132) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782145159) (lf 3424599) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 112161729380396) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 16510050422) (lf 1007711) (lf 1007711)) (node (lf 136905641320629) (lf 14496235600) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1035927981128999046) (lf 117657408552976) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377215173) (lf 7379517371482252951582) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 90169080578056) (lf 942183) (lf 942183)) (node (lf 66528305946681) (lf 1099008059235991632) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1106053) (lf 136905641238745) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 7527082309176361648144) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 9371846801737359360040) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 882780298453483528) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 9482770506747171700928) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 130856783528078) (lf 9150666047623862812768) (lf 130856783528078) (lf 130856783528078)) (node (lf 1925227) (lf 134149948997646) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 3391797) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 136353669906516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 1130533258909286422) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372026984762366017710) (lf 1153029267752779812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15100797073) (lf 3309929) (lf 15100797073) (lf 15100797073)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 118757658394694) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 17181884534) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 2072827) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 9150666003643397701648) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 9298059827641410191404) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 8560262102494514708488) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 123156980039726) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1044920334828765192) (lf 1728595) (lf 1728595)) (node (lf 62129722466349) (lf 1153049057888632852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3506497) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 139654889193596) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 137999849930790) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153054011731837160) (lf 8560118003799113007142) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95119098552453) (lf 3506553) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 139651667968076) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 138005219033168) (lf 8523603999) (lf 8523603999)) (node (lf 140204444672231) (lf 1062957271447371844) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1543577607) (lf 14093884496544902529118) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 1966192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 8855337974269622157364) (lf 1925323) (lf 1925323)) (node (lf 66528037642313) (lf 7231862344203410636812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891447050372) (lf 3293455) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 116560447045686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 16845471756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590605) (lf 140747555340310) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 3391821) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 109962437656616) (lf 516139) (lf 516139)) (node (lf 136903762026697) (lf 1269840) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727329415221) (lf 118760409858116) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10847144912193109417990) (lf 3539327) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17248559293) (lf 9371702681051725103134) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457348696) (lf 76974940848136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 1108013059601662022) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1122313) (lf 141304358969569) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 138549069316126) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 9371846814931498893376) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803301) (lf 8707836057283482812428) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96216999387271) (lf 3195173) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669491) (lf 116561655005256) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 16845537300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735787) (lf 107763145932836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870385950048390) (lf 3391835) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 138550008840236) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130511270958104632) (lf 1810643) (lf 1810643)) (node (lf 139104933028069) (lf 16375513168) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 22542605918217) (lf 139647641436176) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 6641611585233067819048) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 13872496543863466033208) (lf 1153049062452035672) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1204359) (lf 141303956185273) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 9371765723749927010320) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 9298077839840896450600) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1153029265873731592) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 9482761497348356702400) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 117659287601196) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 698140414741495816) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 9932767252) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 3178809) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772813353) (lf 131955757547606) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 11007123492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856913489) (lf 8560262117887677497380) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15033680016) (lf 3375473) (lf 15033680016) (lf 15033680016)) (node (lf 8523358271) (lf 136352327729216) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 138004547862598) (lf 15101305045) (lf 15101305045)) (node (lf 69827109511255) (lf 140749836959800) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 10000343173) (lf 2072701) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1294366) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 9298239971626505338924) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 1153051256106614792) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797121270329483268) (lf 3178761) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702859493557) (lf 100067638165556) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 1130537656016338952) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091627) (lf 738672806958759958) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288703145) (lf 98966650126366) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691792317210438565960) (lf 1130533259983028262) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140753663525096) (lf 1044926379995037734) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 99517413499013) (lf 3391869) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 139652204838996) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 1130538760896692312) (lf 15101321375) (lf 15101321375)) (node (lf 136905775440055) (lf 8707836088069808390212) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2617368583) (lf 115457101795695841518534718) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 92369580261406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 8855355988668131672116) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820872) (lf 9076536751577721241612) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 25839664226315) (lf 3277077) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424767508503) (lf 136351656640566) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530389) (lf 1044920335097200652) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368016167116) (lf 1153051257046138902) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256777044239291965446) (lf 3211601) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548467) (lf 123156577386536) (lf 1548467) (lf 1548467)) (node (lf 1117012018962530504) (lf 15570526312) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 68727329169461) (lf 17181474884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100616656707719) (lf 94567664025616) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 9371720695450234617886) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 666607516339306504) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393833) (lf 140753998102598) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9740205152082650513412) (lf 141304358772929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260774) (lf 100066832859176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 9150548940839411433544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835899561) (lf 6789140487533087719438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745239183) (lf 3326245) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669479) (lf 136352864600136) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1130537656821645332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194343) (lf 127554355527716) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269907) (lf 3408225) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 105564793733166) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130533261190987832) (lf 1827027) (lf 1827027)) (node (lf 136905641205941) (lf 130856380121176) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 57727112241161) (lf 131951059927056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878649892996) (lf 9150368779262130241576) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (lf 136905775554793)))) (node (node (node (node (lf 872488965) (lf 9445854497302812360888) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 8855337954478412857360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 9150593959243499175976) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1098953083654291464) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 139649520484396) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 882790748243132424) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941613) (lf 134150351650836) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 3473723) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279136297) (lf 131956428636256) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 137999715713060) (lf 1777753) (lf 1777753)) (node (lf 1657386792662171728) (lf 9076897052742051069988) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1351717) (lf 3195253) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 117661166649416) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 17181139014) (lf 16980353237) (lf 16980353237)) (node (lf 69826975260727) (lf 140749837041720) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074117765) (lf 14020088513050138345532) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 1474612) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296242312) (lf 9371765740242601426990) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040927463) (lf 6051198665889813790732) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 3293449) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 1130484879725854732) (lf 16309182611) (lf 16309182611)) (node (lf 139104127639725) (lf 10066984982) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 98966046916740) (lf 3162439) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 117658348077086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709622509781) (lf 1130538757541249062) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896691) (lf 12348686392) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026915284316102788) (lf 3506557) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1441187619047702584) (lf 139652339056726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 1130533264412213352) (lf 2089183) (lf 2089183)) (node (lf 135805995245751) (lf 127550328799302) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4765048839) (lf 9445881521099733975230) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 105563719991326) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 9298059833138968330294) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487591464) (lf 118756651761676) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9961376916589078724614) (lf 3277079) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424633159703) (lf 112163071557696) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 1130485979371716622) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298226494919463764140) (lf 7231871364596804927524) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 3391829) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 139649252048936) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 15973179502) (lf 761939) (lf 761939)) (node (lf 112434528969722038816768052) (lf 15838576710) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 127005875364007) (lf 105562780467216) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565910847266820) (lf 9150368773764572102686) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17248821465) (lf 82472499068936) (lf 17248821465) (lf 17248821465)) (node (lf 66528440295481) (lf 1108004263508508752) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 110510650499207) (lf 141304224686305) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 116559507521576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097415308) (lf 9372062992111659581512) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132506789159081) (lf 9076536752677232869390) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 3326247) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 123158993305676) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 10403102742) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194287) (lf 135250937036836) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551960982613777399830) (lf 3514795) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 109963242962996) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 138001863196740) (lf 1728715) (lf 1728715)) (node (lf 139104664330421) (lf 134155988795496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 57728185999369) (lf 7379454313390888255504) (lf 57728185999369) (lf 57728185999369)) (node (lf 1468220762355195910) (lf 7527082322370501181480) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7852597349) (lf 9127378952) (lf 7852597349) (lf 7852597349)) (lf 141303956299993))))) (node (node (node (node (node (lf 155655) (lf 141303956283625) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 8855211853688846254096) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 8855337967672552390696) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 17180983304) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 141303956119745) (lf 110512261177481) (lf 110512261177481)) (node (lf 12148170899) (lf 139649252048936) (lf 12148170899) (lf 12148170899)) (node (lf 15973564558) (lf 9298239989218691383372) (lf 15973564558) (lf 15973564558)) (node (lf 9150634525732254580904) (lf 118756785979406) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 3359023) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 117661971955796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 137998776188950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773452463) (lf 7969876235535350530084) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12819095695) (lf 3424615) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 136351656640566) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 1130538759554515012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9150688575524852891828) (lf 134156391448686) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483134469) (lf 2056315) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 9150539902853831098384) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 7527172396562072010796) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 1098953083654373384) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226405969936) (lf 137997836746760) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722662957) (lf 1044916484390387732) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12013707411) (lf 3408193) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750364200) (lf 139654083887216) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526963769431) (lf 16845684774) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419363561) (lf 127554489745446) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10773348927599102173188) (lf 3342711) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953575583) (lf 123158993305676) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 138004279394384) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672243) (lf 140750642266180) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 7231862348606289805445) (lf 9445872513899808129212) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 1736788) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 7822320306140008218676) (lf 1679563) (lf 1679563)) (node (lf 16577781927) (lf 6125057699778824273932) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 3162383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 747682759690207244) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091597) (lf 140747555258390) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 94569274638376) (lf 499763) (lf 499763)) (node (lf 136903762043081) (lf 16845930564) (lf 136903762043081) (lf 136903762043081)) (node (lf 16309182643) (lf 17181376568) (lf 16309182643) (lf 16309182643))) (node (node (lf 56628003282983) (lf 3441023) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953575609) (lf 6715371534432717832222) (lf 12953575609) (lf 12953575609)) (node (lf 53332555800657) (lf 140754334679156) (lf 53332555800657) (lf 53332555800657)) (node (lf 9372063017957968363734) (lf 1108004263508508742) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 11208351879) (lf 141304359002337) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 123155906297886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114897932) (lf 9150548930943806783542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 1062926485121794060) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96216999387275) (lf 3473695) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 138551351017536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 1130493676355878932) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574767) (lf 9076545771971115532324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 819742003734659206) (lf 3178841) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 778267) (lf 16846340214) (lf 778267) (lf 778267)) (node (lf 139104664576213) (lf 15570108496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1035927981531652230) (lf 131951059927056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111478853765) (lf 9371864810638310735902) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 6789140484234552836104) (lf 942187) (lf 942187)) (node (lf 66527500640313) (lf 140753326932048) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1138821) (lf 136905641238713) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 7822230214356251344912) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 7822338313941447966760) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 882780299124572168) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294115631238) (lf 9482770506747171569856) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16308920467) (lf 109962706092076) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 2056219) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976939) (lf 17181032462) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3359031) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1130537656955863062) (lf 135804250415255) (lf 135804250415255)) (node (lf 1974385) (lf 972867685371658276) (lf 1974385) (lf 1974385))) (node (node (lf 15101075615) (lf 3211631) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 116561118134336) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 138003205521478) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511283) (lf 882806687403638840) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 4630814725) (lf 2089211) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 9298239956233342550032) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 9371846803936382615596) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 1153040260990173192) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322573461) (lf 136351119769646) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1130531058946473992) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429645) (lf 6125057705276382412822) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161436819) (lf 3522881) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 92369580261406) (lf 106115288719529) (lf 106115288719529)) (node (lf 66526426865737) (lf 91269867634726) (lf 66526426865737) (lf 66526426865737)) (node (lf 132507124990184) (lf 1153022670817132582) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 125905692598437) (lf 3187075) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 131955623329876) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 17181139024) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672215) (lf 1107993268392165444) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 2617319431) (lf 14093884496544902529086) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 2031736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 9150485879449511854132) (lf 1663115) (lf 1663115)) (node (lf 66528037642281) (lf 738667309400621068) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828891648401540) (lf 3457297) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 882790748511567884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127590573) (lf 8560262110191096102934) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777031044682629126) (lf 3457357) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 417835) (lf 112161460944936) (lf 417835) (lf 417835)) (node (lf 136904298930377) (lf 2056272) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867093) (lf 127556503011396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100617059377319) (lf 1179664) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559289) (lf 6715389548831227346974) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457348688) (lf 1152998479547695112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957162926262) (lf 140753058463814) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 40134926016521) (lf 141304358969537) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458746023) (lf 139648580960286) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 9150548936441364922432) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 1153049057351761932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956871) (lf 3227941) (lf 9731956871) (lf 9731956871)) (node (lf 105015777091751) (lf 117661166649416) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 1130504671472320532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194347) (lf 11006427172) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870386419851398) (lf 3490139) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 139649520484396) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 138001057890360) (lf 1810635) (lf 1810635)) (node (lf 139104933028053) (lf 2097232) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 57727112241189) (lf 94567664025616) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840311429) (lf 7084333443002902364200) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885)) (node (lf 13872496543862660726840) (lf 1153055659521900632) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1204363) (lf 141303956054201) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 7896071233846752313360) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 9371864816135868874792) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 74772159971336) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 3162371) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 131952938975276) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 10402988040) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956877) (lf 3211577) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068054) (lf 16845668388) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 62129722695761) (lf 9076770951952484466724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15033958558) (lf 3408241) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 138551351017536) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 138005084799046) (lf 15101305037) (lf 15101305037)) (node (lf 69827109511223) (lf 972878680488017976) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 11074084997) (lf 14020088513050675347548) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 1376296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127557845983428) (lf 7527091332868290822190) (lf 127557845983428) (lf 127557845983428)) (node (lf 7986798631) (lf 1153055654153191432) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 3211529) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973625493) (lf 105565196386356) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1130538755527983112) (lf 14295916691) (lf 14295916691)) (node (lf 132507057873101) (lf 9076536757075279380502) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182981059645083369476) (lf 3227973) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184565) (lf 100066161770526) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900403601495457864) (lf 1071947981182058534) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1990771) (lf 140748629082150) (lf 1990771) (lf 1990771))) (node (node (lf 125906229502117) (lf 3416479) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 131955757547606) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1827031) (lf 140751984590875) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 1153049061109858372) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4764852231) (lf 141304358953199) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 94568603549726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551710733) (lf 7379562420672666271798) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487820840) (lf 101164465455116) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 25840603766799) (lf 3162391) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 138550679928886) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 1130531059214909452) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007368016167084) (lf 1153056754604359702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517546408279781031942) (lf 3244369) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 131952670539816) (lf 1548459) (lf 1548459)) (node (lf 1117015867454570696) (lf 16846225512) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434676557187077582389332) (lf 655430) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 127005875314855) (lf 95667175669776) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565911115726917) (lf 6715398556030482104350) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 17248821471) (lf 666607517010395144) (lf 17248821471) (lf 17248821471)) (node (lf 66528440393817) (lf 1044953867785797712) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 9740205152083120300038) (lf 141304224751857) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071952929991475342) (lf 105564391079976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062962225558880396) (lf 9298122893429356281928) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 128108474212521) (lf 738668408912248846) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938911371) (lf 3162407) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 138551887888456) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 1130538756333289492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192058031) (lf 129753378816036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 3440993) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 136351119769646) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1130537659237564472) (lf 1827019) (lf 1827019)) (node (lf 136905641074869) (lf 134154915053656) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276696404100) (lf 9297942731852075089960) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 133056612319460) (lf 1153012773199069192) (lf 133056612319460) (lf 133056612319460)) (lf 136905775554777)))) (node (node (node (node (lf 1409359877) (lf 9445854497302812229816) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962452104) (lf 9150485859658302554128) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 7379481350381815316524) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1107960283043250184) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3260675) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843385361) (lf 1130511267736879112) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930667) (lf 17181081620) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1204243) (lf 3506491) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 136354475212896) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348821) (lf 1130534359360454692) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792662138960) (lf 1153056755543883812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 29140078370853) (lf 3309941) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 123158724870216) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 17181925446) (lf 16980353229) (lf 16980353229)) (node (lf 69826975031351) (lf 1153040264211398712) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221601413) (lf 141304224719085) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 1490998) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127557845983368) (lf 9371864819434403758126) (lf 127557845983368) (lf 127557845983368)) (node (lf 16577798375) (lf 7231790286609372577804) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787525) (lf 3326217) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460773) (lf 131953475846196) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771796639890) (lf 698140415009931276) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 130307900154029) (lf 118757322850326) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558232961156) (lf 3211591) (lf 116558232961156) (lf 116558232961156)) (node (lf 1116994424628740264) (lf 131951999451166) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 119311441764553) (lf 12349300792) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443662547) (lf 118759604551736) (lf 16443662547) (lf 16443662547))) (node (node (lf 1026919682362613892) (lf 3539325) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1441187619047702584) (lf 138555109113976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 140754334580840) (lf 1826975) (lf 1826975)) (node (lf 140204310323415) (lf 134148203872326) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9597689991) (lf 9445881521099197104318) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 109961766567966) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 9371846809433940754486) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205353373736) (lf 17181016076) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961448974183116652550) (lf 3326231) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 116561118134336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 1130493675953225742) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007367613317292) (lf 747687702794911780) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488007) (lf 3424597) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 16846274670) (lf 761931) (lf 761931)) (node (lf 112434676557187076642734132) (lf 16375513158) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 819750800968704134) (lf 109960827043856) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747322053) (lf 9371729702649489375262) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 675614715594063880) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 66528440164409) (lf 140751984590928) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 110512261111943) (lf 141304224686273) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 9372081006510169096264) (lf 16040681615) (lf 16040681615)) (node (lf 136904835670185) (lf 91268994875406) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671480967) (lf 3424553) (lf 10671480967) (lf 10671480967)) (node (lf 105015642742935) (lf 131955086458956) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 16845553686) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718443) (lf 17181212708) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960982613777399822) (lf 3539297) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 107762542051396) (lf 2056403) (lf 2056403)) (node (lf 134705544077493) (lf 135255500439656) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10920940896786378424328) (lf 7527028265980833103888) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1468229558448218118) (lf 7379517376979811090472) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7047258181) (lf 9127460872) (lf 7047258181) (lf 7047258181)) (lf 141303956299961))))))
set_option maxRecDepth 524288 in
private def p38346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232a8b7c011001a059a8b6c5ef222e1d241fb812d22d700340b451698c5a01640e551678e7a1fe43e6516582420b440e5916382a623e446ec99311b90b360d8813b05930b341aa82c8a2c305c441585a5074221447fe817ca2bf16dc288515d8b7614528adc5bd0df2216282bc3b320ad05be2b8856b075e21720b5c16f002a05aa8acc31f22a5455e1c985a72175455618a831f158d454e5608325156d1e2e22384848f0b049409e46df8f1617bc3c246db8dbe17b436d515186b60d4c433885ea29f20a42c980ad217e1acc11e914d9376240e4cd8902a297122c24180a102094526315865aa28f088c132514585322b128a1c6910e19450604c80c4a273056409582cb06790bc617882ed06e13f6e1d583049f373e6c89c8fdb1fad44fe0928168a27b17ac89dc5ed0e1944e67cd8f989fb71f947f0493d935e24f41ff4027804e08d40d24f9b9f363f6c3f18f969f371f9c3f08f9aa26f1cf48905135824a050a899c0990209032604c80c8a26320bc416888ea25f1d1414847cf8e7a1e1a3e5c7cb0be61f3a896cf691ed61c447b3512b8c8e079a894c3a520c1449e7b68f670fc23d92490c9cd06a224c44905125938e24464d58910a2471e643ca8ad8a243190c42b87c8a23f093c12b8229018d44763e487c70606144a88dc099018d44660bb80c6a22f12d43a45115827a13c2889c93f133b26c44ce511184520062887c8570e1943de02890f6a21b0b4c0e5510b8c720ffa884c05d0801441e1428370a20b010c09f51038c8a17da880c1cb21ff403445a50fd825a142c25f4a298b621212508c2070c8a018c0f14a0f945228443a78a0e94531d443a98a2891db01cc47689b1116d43ee806898892b325c44ac50f9a1ba254a87bc3ff21eb01cc879c93d135e22d2878cd630faa359a877c42b0822328a876c22704e543ae6bb829919e9257e4d5895e932f20a44cb50e98862439e01c83f6a1cb17dc41887430b0d438e2178680a1c318f434149b586a224944e1891893530e441de48ab936a22ac4ba85cc915b22b44d450df86f220e241bc58d106d38fe013802f1c7d43764d7893ca1b715cc2c28474907320a441c50d980c2022a41bc829106d435e4f289db029a2742869c83121a543562ff841d07b5434e39f8586a1a30a64300802b034d24562ff84210cb523de19388f7135e2452867c227013e0412866c77d1089432e092813e819f17041da885e8197032c00780cea17742ec2e650c98b360f7c23a50c7905e16e43e1885ca18b19e439a50c3875220bc3d3886f10b9424e1c890928ecf1de43b385f6a18320ac3ca884ca17f0dfc359883ca17b173c85dc3c1216f25ec4be892c908f20bc1d485b310ea217432183850b32211c2afc6910289119e2d990b688c7118c2af8466a173164c3548996a16f20bc43a90b58752217a859c50712ca2392858c59f108d42be22688330b7a1bfc42f835f0d3505164168845108e1cf430b85f6828305040088144812300dc30f82b9041a06fa047c091001a023a44ec04307e5226e005889d113542b62e7885321573fec4b950a987662182853c61307e1429630a82050d09428e179820903c9428630081a4a13f0ebc42d509d821e01447ab44e589ae13942c3509b851a0dc284cc59b08f1425e3bb8820a12b0a14183496b830225ac082509386f20f0248bd07f122d25ae00b8168914322844b58536a12304940b64861905e2182847c045003142362598586a117186423683f8a113166c2c3499f844e0932469c9b111a5228e451899ea10f41fc4c550858c4201141fa508392e224e2840c18102ce005c082507f936223b283ec293067923d61898a72914f229c47a40a582ee0292823c99312d5238682388e0a0f7165c82e5079855a187c3a08788a0ef06b400c5065a0ca238283ac6e104f122ce47088b312e6173a839c61b0db141c641781e70c8a191c430506f8c8e0792836c12b02cd41ae0928166a0d31c2c833c10304f141964e18972a0c7040c830c22704f1417e2cd84eea0bb111c23a505b831e28d282cd0490b9d415e41785bd0e16217a82ac6cb08ed230e4d188c291ab264c46a50538e7a1e02828c59708e9413e2cc8389209b20b4423504b936224d24b0c9c312c124064db8900a093400c4ba5047938626ca4b2c8ad12c9411649c897111e5410e1c1902ea08324d44d8896890b720bc42d503f926a26c44c5503d8ea20df441d503b8d221b5a4e0c9c10e3940e61138274a06f18fc340468b8bd61f22344c6890bd61a2a81ac6430f9127064e089c3132926661d08be4915f22bc4cc50339ff626ca818c4b7003140be1138252a05b112c2c3502b905a0e2c3698848a053193c38f5027a02a0ef2812c1ab070e0932486c9b71219408e29184af099d40862578506a03f0a9480b501d8d5608f280dc285202d40661bc8ba2a02f089c1c38370a02b400c493434f869e0b8a809c6110d01404630e83f6a01f23ac806c9af11ed402e1e283c293032734497c3bd116322c44974899913226042f4490993362422804c265132a241e4e18906a00f049400c5005896613c24cbc71d107a265c801c9b7136940064928fff938623827fec9cb11d325f44744ffb938627027fcc387049d174e1e083c59382270c49243c3878a0d141e145d1889211ca2adc5d30ab617427fbc69b06d6161a7fac44d0905) (ReplayFast.packedGroup 6 0x261e02e9210930b0ee48ac497d905242fa4bdc82d2199211e423846692e316a4860496f8c26438a4b6d05b148105fe0b8817e82fb05c40be417b82e205ea427c82b109d2156415885490a320ac428484d905621324abc829207920ee414883a907b20a441e48539056214a4a8c42124a124c63f991ce91a324c4468456992fa15a24a7c97d12f5248e4be8950914b248c45248c59246231245fc923117d25164b88944919b25c4466494d9336253a467c99b119d18ee4d5863a91ff26ac47f491d936e247244fc9b7113d252e4db894c921f270c48749499326269248dc9a31235247e4d18956912f26bc44b463b930e18ea2f4c9850bd115a64b78568923b25b42b444459296111248dc94908890d4648f8350915324741a8489f92360d42018c8a90061002e44f800a912f225c00548a5914a002a8cfc83f0c2e467a946c5f50dad476603091faa39b01748e65117882e4762303c831222d009e3038026a2b720bc8ad510b80ba442a8a8c5b322a138fe0158e3ea16320b485850d183f2434285ac82f2169429632090a4826305d4098474990621d2242cc82f10b12176417885c90bf20bc42f469b90661a6a422c82d1089210e4168842908320b4420418982e60622424c82d109141be034906e930716f44c150a380d2428a863c3af218d033e41780cea057167c815528b80ae0174738528986ca0d7c18351a78c56469c1fd526789661442274c4e92195231e463893281cb039400c49a78842269a8b9c62d24ce072a12bc61722e50946128835704ad4a1e2b78488a50b1bf43975283812a037a928c02d24a14a0600b80c4a4ff1a4436a527d807210da8f3c61923cd406e1d5901aa4f704642435273824a49ca93cc293028549de0318207136123f649188fca4eb215c3e5524783e6491a939c30302d949c6225847885d70bac1b8526f888e11e246fc7390a0a0b7446f526d8b6e1e2a922c643248943ee87d8658a4d71a447fa51978c56465a934c6910bed269e0168915207e494247bc1f311ed237e0a987a3134e237a933d0fb0cb541be181906ea4cb468432c52638afa146a930c25901bd497e17a925d8c8e078292dc5bf24b3111c2415257902e45a292ac4cd24a725d44aec9b712b949462ff9190a49f191c17a9166a49b113436a524ba1a6161c09684be833316fc0cc5249a35a1f1a923c62d23e9477e8ef8261238d46663159198a48b215c3e3524380d20c0c89551cf8c2e473a920c62b07fd48fe2fe87e1229148f600f8074a47703ec00c523988e21b5291bc4ff080148d604e8586a46717742a952318bfa1f548a451d58c56468a4d8c64723a9263e81f914893071c2c85444d589aa161a375c6eb0bd2263c4d88982a2cb01648b2522f8b3613c2273c04307ee0fd4273848aa15b1694856522d8a562c32245c4470b0d121e2438577091548ae30484cb0eb9231e4d788c69323268c4c8516380a2048416e850522c64732914c0350119472630991c8934323f43ae89231341489e0c08168a44b046404551c989c2472248cc9c312320d42911c6750bed4886090921f898e00b409b521d8b62177a90dc73d0f8d481e27f9206a433183c90bc6910e461b6290ac5e107fd481e0f89206a427035c0aa52078c72481c908c2d12399483e01a808aa41b1edc185520b89c6156227bc035011113ce279856d09ed480e04a9202a3e301748f851c5a38a01e2904c7b70a2d480e90191c0a40f46d4200520587fe480e06f9201919625028ffc63f0d0524d62be85770a2118de49a89b100ba18da8fec1e923f700cc08d8088a3f300cc08d808aa3ef10cc88648d7935e235a8fac2d1039547ce2be8510a3cf00fc8f342b385ee0d02153c2b3054e0dc28f8d1c1236a01e28f7c447091147b63098682a3d704840a951e985ba460c8e691b5a36a25128f3c47107e911be237846b0b0d47960c0816aa3c716dc2c351c5a38a23f28f0c6310dd5477e31883fea3bb00ec0635197a32e23f28edc7a70bed476602891c086031d041b842fb85f60c041b851d78bc243da4d3c923134d24e64d889830bd11d5e01184c523361d5c451c8a31271443630986868c6f24fc88540798c6e443203bc077000201e28eac2f503c9474e01183dca3a3467436a51cf8e7a20fc3c047a5845e0dc23d0c7a50bca1e828e4c0432391473631c81caa147190485151cb8c6a43da8e4c42f07ed4406168910100ed471e4a291b50391471649189472215470e01d90caa38318d427e8400a2d317742ab48f785a21f8c14e88f722d146fe006861d09be0fda8dec21b14f146ee00680152373138409f51b7a09624fa8dac97111f546ce2bb8472a36324f449951af8c86215c89091ad8bea1c328d5c5fb0cb546a6286850b0b0d469e8d0865aa34b196c8d1c3ff234343744c4519f8dae46762fa8780a337182426283dca33322fc8cbc923128e0ffa28cc29d026d145e28b85750a3146562598514a3271cf430e85f6a323131c1ee518f8c3a137c874518d804601d28c5c03b2235462616e9168a30f10040a788dd1285461627f8aeea30718d48c0c505080145fe0c2913ea2fb4524028898d22f701d445ec97111790c36030808c86170c2c1ae830ca2f300cc08a80c8a2ef18444078686a2eb1e0414486dea2e7202441f86d5088e11d42cb84db0ab145c616981f3039643ec32e48cb9346)) (q (ReplayFast.packedGroup 6 0x3922757cef1223a41745758eed08b63922255c4ab1e0a00940318ef11d6207a41038eef00a62bbc27f8eaea2cf04e40984eaf9dea3bac779862b23f20ffc724893f21ba412c4c485191dda463c77d89a78bfa1f8c32d45198052269a012ce73004a3c142558eef0a324a4c75745199dde12ac782802522ce023c083910b127e251c47e8eb10236471c28c8aef0c72015c2828149029a073406c8e491dfa226c94780290c263bb228cc4ab1e0a00948b3808f020e3bbc758811b238e442c4a388fd1282232c49f8aef11a618e402b84ff029205340e680d91dd63924779889b0052146294dc60907b9459e0f482131dde3ac48b3929395de13fc7798f091dd1459e9458eea804b39cc78284ab22ce023c08d8eb1011e041c53c8eef22fa3b6457784ff0a0a014c949910b238e24fc4a3814d029223f40e680d91c923bcc77e889b100a009401485551d22138477651679e0a12ac7588053042e07a477a8eef1db24074809910b13263be416790dd1dfa262432191671df6266c94d8ef2a53b0b3c809529ba4ae3bfa94cc5bf075a062294bc039252b184c1fa51398dfa121a782d1391e0a3c2477f451980a639247768095231e184c8e480dd1df643a474881490982009428c52938c5a18e47885291850a0b12782cf051de14a3e31f88030d0d4a2e1689012a4e7027406352518e4e1a028d8c63f0fea486a8bed17d1dd5197e2be84748cbb00a44d3862b2361178632f85e10cb9492672184ff1ca148fe30c926ea36b13ac80850c18fba4302782ceef081e3bca75bc5c1031139c622580a49a37346c68e85869c9f0b441698eb689573bc403084ab0022006c01c80331c9e3c140b481791ce2023c0838eef1ce6391e02b91c71c8e41bc32081e304b2038c46488cb209625041ff85e10c6a3c2c72a8edd88b60f6a723c0571c8e3b748da809501ba48c646488cb209625048e7d21507b53c4e30787230d0939c6727820b095602040f48061002205b416781691e0a00cc01c8ef11dde404c7389207236a2864786c5bf0f153c1672784ab00723bc47828f091de23c4c2038f0ca2b3203427a4e4f9ce6393c047810700c212ac008816902f23bc401c803322b2006c24391cf0c8a078c12c8eef00ae3bd4071862b119625041ff51cf9dde015c8e38e471dba3b8c04a89a7118e03728e3c057238e442a727ce731de201842558039006600440b4817922b2020472791cf240f042c72451cfa2b2015c77a862b07fe471e4a088cb01ba471604a8e48a36b391c22d8edc9c9f393c08589de8957018404691b50956084c77551b589560184045808d023644e48da82071dd546d60f48eef230f3b648c390131d220b3c84851a18a4e2bba8c3d28b1ce63b64724910b202602540128947059e229408f816ca2ff00642278488a2db17fc32c46578faa195a8accef5083a3bb2809d10b1e1f46d48e64f098bba204c2ab49a788b64352255c061011a0c440308f0f134e082c045811b1e12481c08384870c7a461488e81e91de23bbc8e7928b0b8617540c684850f1605ac0b4844d059e0a2c8ef855522b21c3c33884ab07ea17dc4a984f5201a437439e91cd07fe18d47734f09a2da461488e8eef1d22404c7848ef315de2bd4293852315e22bb42d884f109de1e2c30883f49e130c4433a87fb0fea0b2427883f71e322ae4576829d098e3c22809d28b090e18f40f4917f230e2bbc57a84fd0fca3c7c78e87272025461e77091c51e2d45fe94584870c7a07a41888ef10cf619d48bf83f5230e3954785845b15d5461e31a83ff127e251c82588fd00f23b847238edd004a131c22d83d8a2d3471c88549a780c245b44d3806103d23c3c04584870622085c3229185223a3bbc8b48303248605ac385818d0b7e1f2c3e885510f161fdc2f79186a2d33bd48d091691dfd46863158eff1ce63bf440480571df60ffc8d09230a42318641fa51e9804a226a4d3cf0f03d20c44030821722da121c77789a723d20c0c921870b0f95269e24386450fa647a4181924302d61c2c2df87d10f1617bc1fa8ef31d223bd4776862b134d47a678a8aee9e1f0c440308f0f011644e410591e9240f049489f816d031a060c2ab8785100242528f4c06122724614243863d04163bc4787808b062247e47778407239e17742ea818d090a1e2c0b58169089a0a2c8ef91590ce20fd478651df8cea200440687490bed473e8c284870c7a44742a885570cf619d4400880d22fe461e1fa84f4a30b15d42be8484a2ff447424384470f1611e42de85bf0d2205ac0b4870d05160eac183516d824a45fc242844f003144e67788eef08223bd2787c0611de23c3c243911d1e0a18f430983f707ea111c3c585790b7e022c0b5816902360a2c23c86910e4617dc34087ab0ec645b278ad1851de53c3e89c8f0f08223c528c2c4fd1df945f677a81f31db145c632281e29e0b3c1478784071e0d3c1620d840f1e0944762b5911ca2b31a042aa855712de18442ca84f4a29f16c43c5400b91aa002a89cc427081e3c4288ec56f090944060929138a1c7191c88e50cd80b6461a3abc4230ead43063169170a17f10648be50b983e24402840c829217140f63219248a03b18c48ef4ff7882e46124e1c05d240d26de1bf914e935f0194840496b80ca25aa4d5c8331fed26961bf901c934701a4939499b882a48fa4c9c05d23d1) (q (ReplayFast.packedGroup 6 0x197602b80950052037c75a88cb09fe25041fe45e780ae197480e920107f914ee77780571de203740e6820b00c647ec32081e5059e078c12c8025086610d420290a320de121c29d8e511e2e025431a92048a77015c39d853b227e05e40708e47119600a44a091c11ca914ee02b88c7198633147258e3d1caa3c742f3853a918f015c04a802901be231c46584c712824704749473b80ae39349018f0a8cbb3c1c27f8eb2839b03740318025080a3bc477780570e76081c93b91fb039a3c6c7298635021602541ff89411196037c12c8a11090d073639d80dd00c6081c8fd8ef1240e3bc47778057004a101439d80dd00c6081c8fd81cd086219720e6cef100ae101431583ff1282232c031820723f649dc4cd80570c560ffc86e8989128625244a088cb00c63bcc0e68f151dfa392432a80950bc6037c3d18259059e077a4cdd2391c92284404a92608e773bbc77880dd00c60094202899b08621cec77a41ff848e1a540ff48c7812a116c463495587460f423f1c02908b61f8a4a9c5cd123a25d23f1c4a712aa254c82590dd239d1cee02b873b0fc647f432e473b9dda19748fe873a93373bbc02b8ef101ba018c0128405086e00e48e28107240e3bd477981cd0c560ffc4a190dd208e262473e8ef70c3211c41fc84c1011207a42f0899b094246ac27e8532a38b3bd47778025086e015c06e8063080a18ac1ff894111963bcc2438645248e021c08d81e304b2471406f524781ba3bc47778057004a101431583ff21ba262401c8063011207340f485e1133646ac27e89e4a4731c5477c51e9850a0b0a8f0c64703c5471e1468606a34b1c9424350cd938a214a80eceb31c9a014c9414f1f845e17da071c5750afa1222070c0e3000a038278ec7d30fca1f7c78e8f1f0c221c9c34147e39dea3bb4775862b0fba1f8c1ff91ab21ba4a4a4c8c57b0b0a12123d0c4eb07f11cee31585ff2349179e2e285c700ae18d48e084fd127e25044a1904b119626444a480e301be1e8c3d08003012e179c2f1873b07420f6c48e8495138a47844294ee18be21b5273ac5bf031128ae34c81ff813608c20e6c7e70fb63bac93b8efc81bb037473941579646149c58a40dd9db2009406e8433086a10147778ef12216251c47e894311ba24fc825863900ae39d48e38ef31dda3ac427f8157020e481c86681cd006647ec7488eeb00260054063813d027e114415d84c11df618241eb41579dde3bc401284051cea471c75880dd086a3bcc27f84331dda442c49f904b03fe28ac0ab8e48945700a422d92150a5a0f620ffceef1de200942028e75238e3ac406e84351de613fc2198eed0c96442c4a1904700da4a8c74880351dc20c4480e811b23f607fc5158015066e04f280ec4ff221624fc8258e490052466c91c8efa9dc33ac477582d1162e2b3c18587fb1dfd055e08d89e481bb00942028eef1de2442c86e8989128e23f431c80571cea3bd48e38eb1248e3bac06e8107240e00cc8fd801302ae3b8477941579dea1014778851d086e055c73e8ef708e2031a06ec025080a3bbc778910b128e23f477a80571cea471c75892471dd6037477984310cba046c770ceff0bba0f3c0cd40dd804a10147778ef11dea39d48e38eb10a3a10dc06e81578fb61f8477e8efb25423bfa06ec03909fe1014885894711fa015c9238eeb21ba26244a1904711ba250446586391cfa407477b86191dc247a40bc80e301ba07140048156a3d3251c47e92471dd647a477f4ee1a42a14cc2288ee0a3d30f3c95451c7a21624fc02b806123b2481c8e38e4902f2025489f81691d22047c8f452ab82f24aa62e18196a54f18f430787230d054a963078682a19b18e402a8121005a226c06990cca547131c29b5215a21643e4252453b805a131c29d896912ce412c86e921507b94a7626383d8a473203c58b5213888e11ca8c3c3af06e139e62e18194942f411c4a14a01a38213f473c48ff80c202220ffca01142e07fc47f89290785404e2cc88409dcf0aec40583429dcb447490e4ee189820fe20e6c2d113ca484c0e64e7d8bf61c5c32a4e7b8c320fe273cc943208e14e273bc059248d39d6012840503d201fc8c3867f086a10cc3358213202639d476d8ee10fca1f7c7728ee725423ba273ad2391cea39e473b87e50fbe39ec73e873d253a1f3291ccef31dde3bac8f887e52471404e76c8eef1de63bb477591f12516404c77e8eb1059e05b43e681250e7a3a4427984c71619461e8c38ef4a4eb1d0c9225187804a085c93a9186a5433c14243527583d21014739901d9db2014c7778993203a404c77e8ef9059e3bfc919c7ff24e9461e7398025230e3ac49198ed8a53f149c4f25293931245b2919c40525261f4c03f81e9253e0b3c8488eef1de63a448858431127e3bb482585ff005a0f7426092331dfd4a7e20290131ddd4a4e0f487db0fc248e677e80551dde3bec77f901d1e0a3be28d5c7151df23bf477d8f051dfd461e03f81e9080a39cc7588ed900aa18b4777910b203a461c86e8ef91312178432d91ab0e1e17e42fe85ff1dee3bfc77d8eed0d2220fc91c526587fe1c549324f058e7a1fcc9224eaf8b2e11ca255c447219100967398f05004a018c255820b1d5d231e06f88c707b13ad675a8eb31c86015c04a845b246348c406f44ab804a018c78284ab1d5f023401c80331d5d197677a8eed0cba) (ReplayFast.packedGroup 6 0x117c23d8a44a77f107c6a653bd880a01da6c6c8f3117a42726c4d3bd1b1210a46c653bd8826105c6d053bb8c261a129dcc50115294ede179916ea76b169c9c653b38c82078a6bfc42b1afd4ec6043843aa75f0e4c1df53ad82ea05dc00c53ab881a43da4bdc59d071225ea50fc52b0a5a287a9d4c6b70d8617da98cc58d26314e9e0819138a74b0e3c16f83bf122224a234bc8330d2e161a9d1c15b02c200629d0c5170a3612cc2ac539f896614fc277539d845a09e29cdc6c10d6a17da9ccc7690ef617da9cbc5a5259e4e5685585cca72717cc2f58786a59f0e6c96748d18ab60444468897ea723198c21b538f8afa15dc28a538d82fe090683285cc847709041a4823aa7173fec7ff83a126be05fc37080d10919498e2db926309194e2625985b70a7e457c289878d028e45829c3c44708f54e167d58e25081a3ef29c1c1cf04ed4e060778486a6ff45d4161533f86ee4cfa9bec61f03814dee3858276a6f30ecc13dc7af0b72217213bc27b06be09da9bbc1cf06154dd643886fb26dd4dce0e79371a51209d2978c32125e14dbe1d9885ea6db0f1442853558b324d529b5c58d12ad4da611189b6a6cf12ec0985365870a41329b1c06703bd4d86373935f874216b4429535d8c9e3e029adc5b921694d6622780a4a6af186c0de5355910241328d6c5f323594d4e2c9883c924320ac3cb8281124221429a8c743097d4d3e179806920d541d60689074a69b16f485a534b8c3606ea485c8e912154d26373884ea68f162429685c8a68b06ec30f861b10914d0e34e933ea59f169496753418a5a133a99fc223047925f62c9897ca67b1bf407a8488a67721e499cc77110894cde22780e901494cd60ed8fdaa6671b14998c6b90bed4c062d49300a65f0e54428475586fa1d5441d49ad929e26b2996c599071616cc43383af209a217442f86bd26114ba61c592e8a64f02f4993532b844e03d438583b304f14ca63738852a64f02dc00c532583560852991c285058d4c862bb8478a63f18641fb531d8f1a051c185531b83aa0c1298cc3bd262f405441e53158afa11e2989c38b10f216644225125a24a2142170c1c305c14c4648888e4a5d31664974530f83c21c14243530d8c8a0782985c6fb076609d40338278a613190c0a253079ff6214a982c4b702614c0e0f68f26a5d321f497453018f2a214297fc24d25fb186c0df52fb8c9e1c8297cc1ab25ea4bde41f824ea5eb06ac16252f38966144a978c7530fd92df64ab8b7ca5df071417052ed80ce00624e0c6e713814b062f792c0a5d7126484052e98d924132973c9bd129e1722972c6cb0182094a4e0c9c110a54b8e293855aa5c30e8442892df9ffa05fa96ec2cb25b70d9412752d98b221d3c41d52d7a06620ea96ac3a504f1134e2698586a5a71e7c42852d187364b3e3cb8850a59b0a0448c52cb81e209e2964c61f03754b1e45687f0929b26ec4a68464a58b093411586d4a58713b40219210a58317d436a4eb9828e1e341844df1839e09ca6efc6150375376e46788e680b33ae402c805d00b6376a02cceb91be201646ef4eb9809a013c0288eb8a1e7013c20b863900ea43cc2004327a4620a6c19352bb8c224aea95fc02f246241148cd44e78c26139a803c065200d4af631c81c88e77019c39d509da13a01d2454c62d009e330c0e58281072e099448488a8a57718f439388070d054ae62d9885ca537132c94d45e780ce179a95bc62d0fce245283ed07d034d49e63109278998b183466252b586e24ace3a08290a56301a417981e4a55f010430f82c1037d4ab601f83f2a547188402283f8a53b08c41b852938d3208c2941c02100e9427684e8076a4f301141fb4137826e069a932c03b23861e1426082931e0e0f72930c62724c9494630683db034a114411980c8927b24f447551b5808646d2924c1172281491e15b81bea4630a6c918523d8c22201c34052378c1a0f6a918c60b034d3b763068edca44318c400e810f21ed4816142906c922f112434d48d5850a0c22193c917064d04de46a8136a1ff01cc87f81c8a40718c4028801d021e0ffc900d0f300e147f608d808ea36f11441ff91b707b547d60168299034d478e02c91f4a39f187c0df5087805e102c0d390872291471614283ab061146ae2b58514a32300dc0465171870e40ba80ec0c108ed3c76031808c9e3718540de4f178966478a78ac59b24dd3c2e017860d23220a64783c93b114e069a75ac03301153ace27f840f08013a4e31e92509cab00dc0454e53806e0942728c60d034a41141ee4e4d8c4206fa725c6210379228606e84ff1142250a005c02d0242002c9104e478b6e47ba721c037011123c602f808a91ab23544784e3d822a0222662c02f07ba069c2609278998718b40fa81c888fb013c0fa923c88ef11dc2b7847c942300b494e499b8d961cba4c7c5ff131e1462463d05d088e15ac241473b84e219140f3465d824a039489f45e784e245c229dc3ad0611137625e87450261135626e84d4839b0a4c0a040df942e0fea06ec05b246d02563b085f6804b0d1413340099ce603740318ef1039a082c8fd920701ba0734105806323f619040f18259004a10cc21a84051de23bbc02b853b0bce0024728809508b600a4918400980c6082c32081e304b247ec2f3805703ca0b3c32e92491c860ff44a089431196237406f800902a5)))) (q (q (ReplayFast.packedGroup 6 0x203c4018748999f00740118cce9aff221c0ca4c9d87a2065a4d8c05121ea445a48ac915084a35fa48acca5083a3272461c5850af6120a44cc0430f091a360288400839b05d4020813e81631a448814005800a332c0588d55039a1a3469f88c3192e00740fe842d213a22dc45e904b20fe26343f388991a8a17fc8cd891512a2358431286271aca185c39e92691ab922660ba817711320062461c0b11aaa07343468d3f21a24eb401c8037006a351468a8ceb03f23c2a346c1cd016235540ba81731186059c16782f305ee34946b293ad1dba26c439b87db22e62544027898b192e412c34650d1884e3532461c8c303993b762168421192e00e46a249b183de07d468a8037192d230e4618d4892a318a43ed865a918733f428e857b0b0213fc2898a488d1b00e401a8d4512a233aa0e6c0b11aaa332c0b993ad039a3524315868d192e00e401b8d451a2a102c0fc81ef1a7e34946a692770a324edc6b2893319fa437402d91808d1b07a40fe841903ea34fc69289b11aca014400d8173141a4edc67e9201230507360588d55275a07343468c970f9f10ac6a6468d8072351420e8d4c839b4eb466585850ae6073401c8d451a9a11d422d8a7b010a2baa0e6c0b11aaa4eb439b868d003635446658005192e23743e788c3039a34fa3e7ca0d00e51cde2ff86011a8a011468a41cd916e41fc825801b1dba359440287370f9e35140e6804119d64a6c6b0873d05721e1a0e6c01b1a2a073402347cf803601140218d1519d6069c149829f0f9e358239bd07f2096006c26083dd1a8a011468a8737034d3b7645e898d116e412c00d86290cb2196c38787d30faa35846b48edd0982137c1ee8d449dbb20fc1b58359233e1b7c6c6c1b50499230e45b907f209622646a285191a99226602280431a2a4344675468da75a006c0588d55199600140b985f90c32186c30b8d451a2a35844618899192e011c212868d09820f7449d88bf114e48c469f8a0d00e6013c0268d8c941b043c6a648dd80a23522346cd55192e109468a868d11e607360e681a68d1b420c34648999ac234546a283590ae60d9c2c08898918734546a28d6106b215cc1b3858103f6325c44cc03519d613d416584cb053e2af23abc175027d1cde27084df19d60a7c6b040b182ea05dc05880188d1b3b746a640b1816235145068c97269e354421188dd03d2006c002860f21b647ac34687230d224a9c2fb86d50fa61cdc41a87611ac218243ab468d9aa2351430783670b02357446186831ad2201c3fd8d610e923594304919b0e7217dc31789330d1a22629a7ca0d192e23740f480b11a8a332c00285850af63534087841f1a9201448ef92178c1e1f8c38793b90d0547ae2c2857b23bf18f42414a0d816228346a884351a8a332c6a690db08b635242038aea942317c436e4a0d9a8a00d46758ccb0ae6160428e84c709de353486d845b1749237605880050c1e16141b583590ae623743918691141a325c01b824d23bd283646e80050c1e1a443918a0d016201b46a88d45199615cc2c08d4d21b6116c90b86d919d6011c27781ad098e303a46eca0d1aa202c46a2801b1996237464b84231a9a116c90b8ceb23d6284290bc4230036010468a8edd23d724ec45f909c9b1b33f49a78d2491bb02c46a28a0d1aa200d467584c70b0215cc27780371996353486d845b11ba303a506c0b11a8a006c665836b06c22834312863d0c8209d46a48d8d192e00dc01a84351a9a436c22d840711ba30026c6cd8d275528360588d45000a332c1b58359141a00d40208c97049a485c8f58d5ca78310146a492211a99485e30785850ae61c8c34891df88ea1b62506c0b11a8a00143078ccb141a1c8c34891df086a353486d804708b61b640d68b4e941b02c46a28ccb1aba283401b8c9723d7353420f92211a91283605880050c1e011c21a92171186001246ecd1519d60dac1ac836106ce05dc0b980810416084c13a8d3f0586041414c8ce102162832058c0050c1e332c1b58359008a00e4021824d1a2a325c67580b111ba10bc8f588c3242f4ee434051df8c1e0d9c2c087230d221a048ef8684a3d733ac64b81730c4a190431f8d251a923594027916319fa308c27c916f059e4734879c8fb128a100a6c6c17702e6041c084810519c1308e0ba817302d1237601c8c970036354461188dd0c8218fc6928d491aca13f48794c238072325c307840507c635346a49203242e357246ec039192e011468a8d510036183c6a6810f085201dc45b907f1ad21ca4340923d102a35849188d3e91871ca46b440b183d207dc0f68d3f1a4a26c4851864103ca359467e82cf009a009c6a8850123d623744a191171a91009e21788190d0d00161b5835904a64eb46ac8ccb2782351402280391a2a325c6c6800503d207ec0fb81ed1aaa34fc6928613085e20643208686800b0d641b58253275a356466593c11a8a36340228d15046a00e464b801b004e23bc47988c3117a308c6aa8d4d08ba043c21580b1000a01ca611c045008610bc6658d591a2a08d4675835906d6094c2c2857306ce11e46a690a708ba137c6b082cb053e308a9dcc8131ad1363601c8c971aa236342148d4c9b1b00e464b8d51008a345411a801b0af616046c681e903f607dc0f68d551a7e34944d890a31aca14549dc8cfc9b1b363401353c1999635642c2857307a6) (q (ReplayFast.packedGroup 6 0x1cde39b8c971276264402f93d092774f3c6ac8c9d080a26c449d80049363327420293cf004e356403f89d3141a24ee88c84711ab226c449d4c9da79e4f2404548c38c1a00bc4614c2381821b524d8c1770496031249dcd151a8a00bc61148c3a5360a7c78347cf805e18340d247378e6e009c6ac8d49193a353449d89b11aba1f3c0028cc7199d1f3e6ac88c312761f3c6a48c9d0b0a15ec8f38d451846045c2424c23804e35640bb80c7018a1144119824b1a2a183466849b19ab224ec4618d4d0f9e352464e8051004e05dc318922121ee0ffc6658107021a24fc8f380c519c2412c83f8d450496494468a493b803a24ec66548c39a9a1f3c6a48c9d0e6e009c4d8842f1a8a008c461863f199e4eb2461ccbb0e6e26c42178d450046352464e85850af6308c46184831ab2183c01383590ae61a443918cbf0bee051439e86d50dae358422882330496182468a8cd187b641140d24c238b0a15ec24180271a92014464e89b11a9a1cdc2178d450046333c6118d650c6a32ec87b8173020e043467082712265308e6b2863502ea05cc692899319fa308c27c840102ce251c16788fd2399333e6b28ccf021a338403380651a4a264c67e4ccfa396359265dc737136210bc6a280231a9a35646a48c9d00a2183c013858506d60d642b98a0d199611d403993c108b622dc45a8d5d20964034348863d24320f6c2fb9217049a182410782051ac234fc692873d00f235924d8cd4d1ab2352464e873700da009c6a88439197600145068ccb003a48844d88d5d1aca331e31e8d69197f16142bd88dd0202121265dcd590f9e352464e8051004e05dc49d8471019a4464119824b020e345403988b720fe475c0d24c9d88263532461d3ad0f9f0034002803f1a8a4efc6a4800d000a00ec675803d1a2a00fc6a2801b1ab21cdc01380510f9e34fc64e8d25118618f465d8259197d3276320820919391f3e3e7917b11e532fe31c91689977183c1ac85730d221c8c2fb870d20b2245636a80c30dad1f3e30691f48e6f01b46ac87cf0e6e10148f389150e6e1f3c6ac840523ce361420f8da48e6f1cdc6aa493d807a006239bc7cf1ab2230c3488736914f468c4d34737804e35640bb8d4900a218ac453893b00e622dc45e904b20fe263449e8cbb019a00fc01d87371a8a33ac32c914907ba4a6c38787d3098235848cf93cc997711442388d4d21aa351249ec0271ab208cc12590a11a2924ee0bb8cba914f01446ac8177020e229c00d8023018e11c46a248a7820e009c6ac8177127a031c062845108e23534119824b1a8a435468a893b114e428249ec1070c56009c01e8d15127a00fc6a287370c5646da49ec0cb046624f48504cbb8036008c0108d451a2a11c412580cc8f9f009c002899100ce32ec3e78cbf198e34ac69b92211a5d32fe3e78d5522e618b4506802721ee352265dcd5513221f3c002806500920034506802719aa23ec45e894500e6333c00e801f19a232fc65d91b90c5603746694cd5804e1f3c5068cd50c5645cc87b4cd5804e26443e78cd51ab2001403280671a5634148c48d990c8623746ce4cd5800a019c024825919aa36446959183198533560028049141a48ac66a8d33003a18e487f522b800a01248c18cc31a49460e0028049141a23ec45e807322e700746655059a0b223740a250598af60d841b385810e9220fc42e4edd8bfe0f6a46ec69110ae1c94386448da0b220f2013cd59004e4f2c64b4027804e07a43e78d491aaa23740fd862b1a2a0ffc9e98947141a332c45f801d00e107866aa81fd1a7d009e9e581e90b0a15ec91593d3000a325c01393b72661009e0f0863f091a07a4307922b27a6001400681bf009228342bd83610b023b748ff8803251e45cc3879269080a217c19487cb0a26009c6658d491a9a1f8c6a241e183c212369e581e924564f4c64b800500d24cc476e80050b0a15ec032848c83c316142bd91df03d2460c0f08c9da2e635a20f0c1e90c1e48ac9e98005001a06fc9e58c9706d60d841b3858106123274998806703c209e434885f70eca1d22998cd2503e234fa64ec3610af607a430783590ae605cc34187290bbe32728c1d22b03d24f4c002800d1e36183c0df85850af6460c9538482a3074cc4307835906ce16044068749058e17dc35c91830a9a0732998c60f06ce160415c88190e924cc434153d3807a4f4a915d3cb192e4f2c91593d51a2945ce3079172a7ab190430781e903ee34fc6b49173902a45ca915cd251a2a07b464b48a3914648aa9e9c61b049606f29e8c115000947fe40191fea7974f2c9e7c00d006600129e6c3590ae61b6c36c861710894f2e9e481e90112046c00253c98b0a15ec9e3518182e646029e3c05f090904de305829f026d403e80781a4a78b0dac1ac8177018e032c01e824ea787093c9dc48ed8c1a00bc47681a4a77316142b981770196031401f8472a76f019c24253ab8b5a05fa32ac655207e14629a7d001077d1f3e3e78d54a5c3240c49552698b0a15ec9348484a37305d48dc5269800a03bc918c17303254806321830ea3d7104c9104edd8c7a3b728cdc1730329460e30786849387105c4e14a0d800a332c5068ce102163532506c05f141a325a8c0c3cf032545ce3948682a1eb05d40bb80390031436e4318844a1a303d408e509d8b5a4b8276ec60f06ce160434892a70bee) (ReplayFast.packedGroup 6 0x52fe10f8217297b018c8955265805e4992a5dd20f059152e601a82c89ffb1b9ca038ffd26bd4c6e0af931aa96f1ec46c253dba7b626faa5ac5a9230552ce35f85f6a96345bc47f54af844e2412a56c3b1202d4ca63629328920b0ec448254ab8f6e058c18454a980be39d2a50d30d2941497e92f930d03be4d8ca53c06924c552968c28512a94749740ef80690a2d52869b18486a93f0ed44359460a93b041c0cd5491850a248c80d8831292150e62e083b52871526e1438125058552661bc883aa0cf1f0c43049058dfa419a231c9050926118aa4bc6c910ee3592a3dc6e128f5525672f81091d1d4d263cb9348a927167c9375491850a406c1d58833279109561c382550585523e0d58250a91b19e421f548b8e0e42a2a44c77503660b22a43c6cb04a133f606786ed19f951c699f8377120251c2a42c22f284d5066a0c8512a87f06741625439a87e50e49f35483907e0b22a30c6f928c152062de91eea8ff1b1c858547d8d96093aa3dc0d123dd51e633f8824a2f70d741b2917aa8ef475ca3acffd02f93ae68eb8eb902f951be2df86fd28dd11ee93c856d0afa11eaa39c67b0e5951c649383c0a8df040c8f7546d8df6033a8dcc395237141d69af907527554c862b59320a8531c2ca14546b86ba0b0aa34c83304560dc2491c387036e1dd4162446387aa248c23154078b5a501aa33c6e10e5d46e64d989bf125f46e449754358f6250d2a32c6ab044608e2a31c1b70eea0b22a30c5bd10bd517e3a592eca88303fca2053df8356085a87fd3df21fd51761ce817ea477040491d545b82ea0a1c80b543181fa50c2a2cc7c306113a0674093631e41515e06b839d27b94c3e9b1930ea8ab06d488d54539fea121c07c8230a8a301a40f1544f8b42161aa26c781058d512e1b28274a7e3166c9f8544987be11daa23ce4b09e55116348824ea8870e1c1b282ab0499510607c8018a87f490c838806719d550f633f8f1aa877151c28b54398e7641c40348188a86f0ebca1ac5bd10b9299e589814d14cd50ce1b28357058950c607b8018a85f268c163542d85121d22451c8a3252d50ae16282c7008206f25d3c593174d50a61d99062a84f113434d5425850e0062a11d01728430a242fb541f8b360f7c9e784eca7c71f049f1541d845a0062a0dc1d101fa09daa0cc57d0905505e13a940d04f15056224844b04614ee62b98585277211e2a09c3b3105e1f043dd94119e3e0dc2051ca2b0462028c23c540f807a4502a06c06703c9502e1fc8440a8130a241b8540781ae05faa02c3e50efe188aa01c5ef0bd61f32a00c28905954ffe12a82caa7fb0dc411585f6a7d70e1c9f553fb80d241c29fcc1b704a14fde01f83f8a7eb005c0b653f380be33aa80fc227070e1cdc80f824ca7e30f7c23953ef813e08c29f6c1b504a14fae12793e9854a0dc29f3c5c1076a21829f2c7070bed4f8e3dd85f6a7af166c9eb53e1896a13b29efc7b113054f762d5817e936f0de44be89b7137e0d349edc8b107814f661d68370a7af0f7c90953d5829a16ac0be53d1870e06ac6ae82caa79f15f423953538d524d4a9e6c1b3043d4f2e1f08622a79317dc9df81dd060d09561b28254a7831a541b853bf8f561ed42fb53558dde1bd42fb453b850a14ea9a0c1ab043d4cc62db8488a6530e1c0db86f7844e093a378c6f10dee17da4e0c39f13811f8e20387e2a15b20ac856434b88160d2a65dc41119754c661bc9318a5eb16249a0526188224982843c60d210d263e208898ea173013c85c5183873e4ca26f8c4472305331e2d18df0997f17f4663460b8c1632fa95bc1f3256d4bb61c392f488fb10b423e52038826480a759c05b1d65489e03292269ca300bc72851a18a6246828ebc5ad23ad47461cd91d0a5a716c48f752bd8b6243526b2c3891ac935162de8d44a537165c9375237805e48da46ec64311b94a6602e92bc8eab16443aa5297805a4a6a934c061227d46de2df91b68f4318743d04e4b808a392a928c38526a948fe2199296a4570e847ff8ffb0b5a475c0be878d028e1452910c58b092a173a90bd08523ce09328fac9bf23b722c484951d7874221427edc1cf1fb547462d492d2a39716cc1d7885ca37316b47ff8ffb02fa0b5442851b78762040c0c4518b8b4a17328c1d23f08e945ee1438d58a2e721cc85a516981e6121a87fc89520ad43ee0b19298a1ab165c2ef50b3a16605f26edc17f1bb6044a82cc5a71056173c85689730dc23ffc89480d102fd4116223859f0da611e24ccc39b133140862e68eb7a15621426f8c51f204136661d58df09b230e544e04d858b820ed442e4d658ee2210a6b0c6f9019d35761b283550356093a6acc27504f202649764d51870e4b6c1624d4986f24b626a2c7050f5a216269fc067225534de36990b09a671bfc2fb4d2f916605fa695c69d0e6134961d986fb10b534163d691da99fb0ed42e080cf10ba1bcc8ed4ceb876a3ada236c46908da161a346c61701610d2e01185ff0c5601d485f88b7116a412c86e83dd0a461a32173c11723150b96173834b05c9330e0278cc2998b412c83f8cc48f43010c3d04ce1805e18341ee4cd58b36111c78b4cd38c7e20043434cd180c24242667cdd11d1207d473f493d82ea05dc49e4ccb8c2e4742663c6290faa196a65fc29f034d32ee02e9260993b0f7c22049b1a1f6072249dc76f1089))) (q (ReplayFast.packedGroup 6 0x19f439a4921842e4df410e42e187360c5c14081710b5a475c84e8921138e0344110891105c209cab18c69d0e962122b17c73d0f9158b61048732ac570e94b14c33b07a1589e366876d1081419e1d79066812b167c85888450d761b3404a562587460cbc1e856238b3e1b1c937556d8b3e1b1c223956cac431dbc420561f90ca3582b0ec863296d586e434838507a158660e78d9904ee56c61b295b0a6e30eac0e7832f2c3223a44e591d726be1e343709370ac330cbc1d085ad20be05f406881472c2b58546cc561790de2172a25c17b028e4ddc7ed8857289550d61d79434ac2b0d947ed53838dfa4e0a136c86b296d027e136809ea6fb00dc9be5613839e4a249bb81811b3158460ce94bf1039583e4379056ac03186cb00560d83b609cab05c2f904e558261458370ac0f093c0dfc03d0c2a06fab02c7630c0d580e7ff905eac0300dc0df55ff9ffe3fec75c836520e957f630a8250abf723844ab55a3871e0efa83ac3a120e94f561cc93d4a623089c726c3b12b4516ae0228e4c85c705342d582e3262205f2afcc6110f0557de1d283d0abeb004400a80888ee71dcc2fb51cf84a6093c3afc03d239d1d6e01e803b0585178e3af85e30eb557ce1bb8238a0d30ec483453e58e024f92af8c2692bdf09ac24355edab5e09daaf5c00d027d57a61c495851091579e86595b4abcb0b1c02082c4abc700d410a55e1a19646daaefc86920ad57762d683a102f94eae1c4877d0b3a212282fc3a127552c7e331843a96130fb409d905e95e356d401b82c28a5f2c7c584852f15e1576e37e91eeabb350242fb55d78b82040caeac4470e161222ae9c6150c220b22a52c5b72949572e08195caaba34764ae7ce8f1cbe042c7b755cd8dc2034413b55cb8dfa09daae4c53f0966571e1ef905ea66b057c99a55c58c2e1b5aae1c1b9059157064c08852ab63215cad855bf845a4d62adec1db266a019413b55bb889a3c5aadcc5b910c14b7e9af83a10b5a4b7aadbc1fb1bf156d6161958f037956ce0e9827690ab1e7c42a53c9850a1dd43b293c88f4b20cc3d255b184d60c1aad7c7030e1217daad6c125058d56ae259853f2b53166c1ef84ecab4f3feca92882b073205c47ff8ffb27560b640688919044209e2ad2c15f02b20062ad1c103236e568686d806904e50b661cd85ad23ae0b640be540990625022949c03b007a0b2286dc27904e6423632281e49ba30e243b890da9b9b166c846409f813e4a4a084cdcd1ba204240868e5aab3f167c85886bb261156760658e5eab374fcc04555998cfa1ccaa2cc3b502c65162acbc4bb0b0d56561e2959386ee0f02ac8c2c72b1e434c3c054ab875a52aa75cc5ad07423ffc7fd8eb8ab1f0b0c30f82c6ab1b1e3428d558b830a492aac4c5bf090e120c0c38deeab0f11342445555888e12243779554a6370eb498d53d9850a4f6265dc5fb19755616162861b2855560e10b821f00c6079aac0c79701ae4272aa0d54107a155fe2cf86c7109155f60d982c4aaf70e541e0557980ca059aabbc139288155d61118236aae721bca5b55718a824012ab7c05f011155b693784732ad700fc8a055698b760622ab3d133001a4502ab2c459246d558e1cf86e704c955862cd8472aabf1934390555d8eea1d949aa555b8b7e47baaacc3a928c1555e1d4887307a13a0633d8734863b071418e8e80aa9f07e47934df58752553a6f7c5830142113494e4de39bde378c0fc8df4aaab122437a85f72752554e30e8472aaa31bcc42d554f90e65182a7ac63d29e955363cc954b895e42ce2d590b2aa5b1bfca96553ba266003488d48a38e72228a981d53b1dea4c0c701553baa7607d40fd8ed8aa93057c0ac9110aa8f017c0318272855b0d94156824ea613361498480ceaa8b09e40588272aa87075c2fb5541874e0652a9fc82d070e4fac1278573057221229a4c397269152a647f94a9011154f67038f2b03da3bfaa86c387054a5432a9dcde503de37b2a9cc3f9254600fc1265537870e06d4a68553589ee00d4a99c015027d54c6322870caa5f16f442f885d0dfe4f8aa96c705273154ae1c3877b0d9e210aa94c6410d05549e2d683a1050a0c1ca8994778f1a051ca3b55258dc24d7aa91c79521395486320821eaa3f1b2c398551d89721ea43b2942caa374ccca13d4270bed546622394ecaa2f201c4455475874216b4a3a935e84fb040c13e4c9783c2325aa8ac40b1c2d544e1428304a7e701849f9551189321192a87c1c51bd954361228370a92b5254703550b93663fec8e8550980660222a83d4411ce954161a292d89c771b5488f4dd19ba238ec0878e84a50f15ac94355038e4e121aa80cc991a8607f46ab4dcd9ba237340858dfea9ff01840b354fd8cca17daa7dc099003153e63b585f6a9ef350c69381f1193153d631f8860a9e7433c8998252a9e31e5c84e54ef838a0c7479054ed8b6e120aa75c061295150662db9418a9d3191c03381e2a9cf017ca718088a9cb18fc3e454e3801e0412a70c64d0e3d537e370934ca9bb16f46a28d3310bd536e2d583a123a20534a3a4ffd873a3ff2a6cc39f2601535e15583709dd33cbc6fb81f71dd15356030816ca9a7244417254d180660932a67c78d10a9533603290cea99706dc6a854c980c2017c0c454c780c223fc008816ca98b018c0f254c39cba38040848e86a9833dd47b887111ee5) (q (ReplayFast.packedGroup 6 0x5b0e1c3825306be0dac9fe4f7587f2111c241857b27fa0d7ca8d42ad870e0ab23abcbad0b863dd421d96ff0ead3dd65d685c30cde1d5e0cd838110fe0f3c7ba8757032a04fc08182872b110666223819909052eb67968bad070e06d4b61843b007e010c12683650586170c39786c926fd5b0e5d681b5070e170c7968a050e52198c128824f00760d9411582c328424dfe1e7888e975b170c5d6843b07d2010c022819b070221fc9bf4bad8b863cb439486630cde5b0c5d4c10303292e165d48bad272e2e12b61ca05001e05cc2df84831fea17dc1449421111e0e041d38deea8430e249cc8848a2eb003c2df95891fea5082502c56b2d85280e44296e693f7280c502939713f52d265ae85a50b9a25cc7fd8b4916b253645a950b98b4a40827bac1bd22e918ce7b28e5d1eea3c9475f8e011e7e18cc08790b8a2eb56d48ba82c8a6ff0f3c9bf82c8ae4b4ed4b91c3a107322b62b90d2430a215c7e1ce8eda8ee70e1c3b9571da10a0b220bdc5a7116605eab8dc1b1008d5c663ad80ccae2f02fc00c5167850e459a5adc58d16b528462f58a10adf704e4b7d42418b4e09040bd571587260f02b89c03907e95c468378276ae1f0944127911f06ca1d6ab81d0852e055b8e15b96e2ae1b1d6c063570b8efe0b125d5c58d0b162eaab84c76b0c0d5c1e033930eae0b392cb81c4ef058213b294fc1390031003e007800d0209136e94f89e889a7136c26948d191a22d3c0568b46ae0315bc2be96fd09dd5bfe30c872eadfb04ecabb53fd870e4ff2b7dc76b09e15be628f9156976716342c48bb29e5b1be47968486adef0de45dd8527177d5bd60798196963f2c7c0f34e239f763f5c20c8e22a61f16f498791e1075e2182b78c7a105894b761c392dca3e747cc24156e9870e09140da8a26a7ef18641f853e98c324fda8c3c0f325513cb6b7480f30b8621cc0cb4f01877e2db61bb837916d93b8e832817c9db7169c120817c9c1314b45234de9ade2149c2968b0685630ac49f44de7905e0a148c34de39bd238246f381ef03f6378a704cde903fa07cc6f14de79bce07d476d4de99bd238240f581f71bc5382679681ed1c1137a67808ee303e237a24ffc49d091e27fab79ca790a622a0a9ffc387007e010c9ff56f1962e147c58656ef86ca0d5c1654f27adde3c8479381fd1bd95bbeb778e0303e637e2b77c1f503e23d02947c615251d5bb603280672a255bae21b86190db95ba643996e78b86066ab72c58d29315b8e84282b909e5289ea128370943f253c2e74a1b943e289c2988a1aadc31d6c94991750c2e184439756df8be617ac3c056dd94d614b453153db86f24f6ca4c56dba8124ccab6ccf651c02107c7a650279a920de481356d79e4a3de475f82dd14b53dce7b98e5d046a3bcab6acf711c0210647ac56d391d205fab68cfff124a564ab67c39d27695b3624b8c00ad97125c05688d0a5df0e5c9774c838b1a162c2c48c82ad932a642938a94a343468458b852515e9563e163873d28994c160c09441050e4c12a26d58f28995b1e4a7855aad8b27a418d89daad8715bc2415633893a125c57553f580264fd23b9c1ab29351d8e3b18772a133111c0609098aabf1244aaf4981872a260498056218b3a5882857cd450b7a58cc35d90aeac670254b19835310b95ac60b996b103115b060348512ad7f16743b38844ad7b07743848276a277438431e913aad77073c07a8272ad7340cc41e42a38e960a8a533ca6715a139462058e50ad6f183c81d47838c3e1e0aa71c05f29c6022ab5ac61b03815ace03481e6ad635a841b856afad4e55e2a44c33929115ab63078216ad571c5c7b756a185fa5a82b54c033223553763d394dcad4f005c00a8104ad4b1b3cb51c76d10855a86095912e85c70e64171569f93024742b4ec1f51e5541b6034906cad3707bc7124151873605426edc0d71bb5501e1cf9406ad3316ec8ca5697875657fab4ac19f1dfd5a4e77f92c9a5924d2c421564587465912b23c3852c8d5a461c2893aad1f0984795568d867a3d1a003c00711d548ae2db922aaceb0a2cb3a568b82c646dab44d6810f115a1e24c8f6ead0b0de441e56838972161ab40c7a92cff12e4288567d8f521ecc99944cd87aa1332051c699014559ee111837b113d59e62f5861b2b0559de28d8550aceb0ccc7ed42a382660a8ab23c3a32c8d59ce3ca8f8ca8ef0eac0e783a10b5a3f6ca3b83069073400c41c8901113e0a5411c5671a0761a44b1e4d37871634dab30c1ad2cc159be1c58761108959b680095a2acd70e2c1b856698c3a1e1aa7ec67129f9599e30d86d4accb1e6429187eca6134c2482656638892161a984c6bd26114b361cb92cc8e831d043c1566181860932b14c3a910de58a2b2fc74709760a42b2ec38b0da6473c81542a185020a82b2dc1cf075640e2b2cc3952b81595e25e8748a74b0a0418993a4acab20c41478370aca7005c00880c6a0eb3ffc7fd9074aca312d42784c9d8dc2213242ac67f0a9a32720aac3752c7105462d48854800f235c0aa800702a1593e1be9352ac9b0f547a5564b8d961cd2b24c3a7067e0f42b23c87b2c8b0cc41e8493b8b3a24eab21c87b2c5159060d680c304a158fe01980c6ac7b17ac386563b8dce3e22b01d603124958e61ca8321077d58de3638840ac6b24947fd930085c31e5c17056339a0a589e2cf9626a6fb) (ReplayFast.packedGroup 6 0x50241f49354943716fc21f878b0196227472e8109143523465a486ef0dea0324796911d11a12d26064848691a3170ca10888e8c67167ca1044818b4a0e5485e400b9bda37746e98dfb00aa002a089d0b7078503262e1819501921c94240811308fe5cac96d80f9070e2f52240c0c91e5a1c9439386fd0dea1bbc08996e710fe22141e793410bce120423f85c30792065479393410b8605cc07c81810c6623442ac928a91a3544c5d985c3087e514c28e85530972408428d4633870e23442d0863306ca0db42c3959104a20104094c129027d23461c3824f28aa094a089c8d12e56032439387251e5a170c5d293ab0b86223c1e48e7907024eac07c80ff03022d24a078bd3175603442f38f272a2627fcb79811313f5503e21f843b09c2137c1f39425058d234650185c3032a5b9cb9583810792032404f86ef0dea1c9c3928173030250244689453281e087c2e185590bce3c9c945d6f32515514e21d83e10bed2346064809f28125cac39388d1043e06cc9aa48d181a2179c79389d311a227fcb79811291a310fc28e88d0969311fc5a45417a54610ea982d3030562355c64c917583ea349a8b3c39521592f1e5e48bc7272e2f325a7c5790b06120a5a4c59b24de55841f69140906f0d9414294168193170c0648194863b004414381392b6903262e18ba50b7e49640c381812e5603fc08180c9063a3cb42df8bd316c6544c793872f0d3a459c28e80f902e603448ba89ff0ab625d44a590032dce0e0443f8bab13f6044c5a480a7018e1d6c94983690e96134c41b844308ca30525a4cb49027606d45a784df059145d60c381812e5603fc08180c9063a170c7968bd316c6544c793872f22ce14740b980d10a7e1f2c324819b070221fc5d589fb11a245d412396daa2eb2d241f38b4f827606d402348d191a2125c5a751678b7e0c74b9580c917a649648b34bd397a6087a8b3c31d0302061c07f81032e5603245b18f2722ce27fcb798f64a2cf11041f38b48863b060407f81030b7e5cac0648f2d0b861ca49d5888f07024c1418e957722ce514c3328b49027606c41618215050a079a8b3c3810b7e060407c817322ea120c319857d0b0609448b381b52d85514ea298f08aaef5bf4ae9545399a64e828bac0ff01f2040c0b986630cde56248ba9424a60b111c96dd56107da2d2218ec5c31e5a032439493ab111e0e0407c972b063a2f563198251036a2d22319c0c7036a4b6c3ad431d8b863cb406487292756223c1c080ff02065cac18e86650c66079c10a8bd383622d26abb93048c67040c0b99734863b032439493ab0b863cb44478bab070216fc0c0818701fe03e408181732e5603445b1831d2b12120ca0c94252e02468402296d516910c76a8987292756170c796888f0702101433194530c66136cb64831d14e229ec9b48a84863b5cbc24b8aa715960c745804633819618ca5e7cbd5179e4e5c5e9573b896e459ab84c2892e115cb630c8046a8a716fc0b984b322be514ca0487c8a7b305cc9ec56e1911e066636493aa8193280c2e180c924b60652064ce7901925b9c43f83cf079206642df810301f203fc0c083872dc25cf49a0889d16c65cb4b9d573d8e5209440db948f113a170c343973b0c7e4e848d056e1adc2031ab9dc5c30ab23972b9cc03f07ed5cceb998fb3081a3f12b9bc40b1c315cce20c84251f455b5679f8e0103ee3bcaabdc3792af5503e93c940f08ed5b3693c84768193280c06456cb8d3a1cda5dfc53116812cc65988b85970a25f45c48bc3259e2efa5ccc447140a11e25b1d36323c22352089c55b12f2233c4688113173201bc5b14b319662417c5b74b998ab625e4467811300de5b2c5cc49ff93fe5b344fe489da10a0fc444e861d05914a2e79f8ebf1e4e3c94b6a928b1eb10326b9585c32336066c0ca838110fe0f242df80c924b2060407f80f902065cdc33286712e66079c10a81b1284a5622b9bc0ff02061cbc10e8a1103ce5cd61429588ae670a14a898309040a414c16240c9ae56170c0cd838110fe065407f81030b7e066492c80c8ae5b3c9cb7940c981925cb4b798a1b2c663cf46ff972f03fa078c3208f66ae5f3cf46ff81f11e455cb62e185592e5e170c2ac972cae6319940f3572fa7ee39728cec617233a1b72b96c72f214e3972064d6e101915b663088615058939767b28f4d2db2380472e845b021e2862b95c3cf2dcd5c9e30983f6a24b010c1644c6f8f2e1e7c63742e9a24a0ba29ffcadf0a3e2b825d6c39527b52e96442819a8333280c0cc867d0b8610ec21f96e7066a087c951844729da154a3abc58b0b122e920ccc757291a19e440b880908762eb40cc4f75808a4ffa5d6c3870e5e266c30c9539254650ca0ccc7570cf210eca468809102e221472582c90086170c397861903311d5e5d687571eea10ec397899b1cf53dd67ba887f0eae2eb479687290cc619bc2e183cf07925c9c0ca4b87970e536c5dc572996824e5c59b5727870e2ecc2df810301f203fc0c084831fea50940f180190afa111c2fb951302620fe488f843905821474b7fd42d20431e345b9ca530b4a40841cf839b16e55b0e1c380ff074e44445134bf997f25b3c5e64f758eae0e1c5d68a051e5a170c44786c910921dec7ba843b033306641fc4f758b863cb444783870d92281442487690ef644c433182ad1eea5b0c04c9213018d))))) (q (q (q (ReplayFast.packedGroup 6 0x14a07843f1e4e028cb7e851d050a2fe25e3c06b0792032444283810d6e1c9c39285c3023a1bf4515843f087600fc7258bc7019a0f7cb804bc782ee113ca04848526aa16dca02855280d70f24064818b110a1adc37e87271e5a01ac06885e71e4e5bcc5ad8c8b178d47ce5e6973f150d01ae35b86fd0192047451583c903160e048f980b9017e1e2c2bc857b0b6e0dc45138285261a05ac03551f38d6e1bf4064811d0dea1c9cb9c81e3230d37be2db91f2970b0e541c8838f187928462df80f323dd234653e852b14f11ade064848701e64aa40648b4f11a21a7439b8729090e03a407780f50316221443f8381170a3cb408b83c914221adc46393ef2812289c9d4804307da0114b6f82c894232d3c21f869d0e6e03445d58a11043a4e3479385b72de6120c5e382851bdd4e3610e80d123423cfc9c69513178d2846508869d0e6e078c0f393cd050a4f0436e4b87970e2caa916c53124592efe5df8a42aba70904a2ed72916894816b6a8bf891a303242438a0511a2045c9374b31a36a0b0a468c72f07022e14598867d0cc619bc21c8e4b11a25bc2598c0c9090e045c064848701de03d40c58381170a00141e48b310b6e506424192051bdd2cc643f80c9169e0f241c0848701de001439780e901ea062c4428b851e5a4684ae9866528ba08540d88be9175617344ba900312e63fec7ff80d1144e4fbc2fa87c725122cc2818d0312e05517610281e7050a0dc416282c323625172ae9d1a1175603441c093b3271a544c3e597252dad4e36913812500220a1cada51879e4e28da79ac37f10752f3e00b813e970b170c0648487170a461cb7a8729279a1a7439b80e901de0e0443f8885169e3cd4a0785570b6e12cc66a8a11179d461e9c680c9230e121a9c6cb850d3a1cdc39480c9090e03a407785c3070221fc44295d297f32d6c5e3cbcd17f22f1c1d0938caba7574c79ac5590aa610eca7684471e69574e5a78a05063a503c2ab85b7096633547fa86dd253f00643bf813b25852e1679685c30e5e204c5c2888f275628142ac8553260e198c33785b70ed23fd42fb4b8581921cbc409848701d203bc2e18b850cca19f433885590aae16dc2598bcf940a3fd424185f7088e1dac96182cd253d2e160648487022e0e04064872f1026121c07780f50b862e6400283c9170a15642a986630cde5cd4a764b8581920e041e4887f01ea03bc9d9881301d203cc0688f2d0b860c74ba1831d1756147400c813b2ba62344343942b0a7e46c45f490950b9a5c944b98975179e3fec8018b84ae87198c31f8557212a16dc0b393a0ae83113c06655278dde1bd4a934bcd8b4a169c5e6573f978e1734855935eae7b0d4c1845527a73237728dcd1b912f9322e5ae9527165d31ce6458c770a3e31ca645c5250a56322ab9cc013001a0332b9bd5030d921cbab9ac8d11bdd5c766ff81ed1e455c3e309973897d316942d385a317d15c06936855281471bbc37a80a32812514c2ac56fd8ab210ec95196f1ade20b0a064c0c91cf15b3e2709560ad9318741fc56c381ae5b3a051c4470dfa166cab080a307d62d22aecc28506123c14163545d86be4a2446a945580d244faa13c0d728b94fa62db8512a3bb4774161519daaba3772892c013001a03127adcee30b9d3cd630c92a307f246748924ba5807e0fd25a4d40926a9280e595853115f127f623893e891a30d941449426913b07ec0f68f348193032479685c311a22d2439289fd1eb622740cc8a03174a16fc44783a71cea155c3c584852bb2113cb644a03902e5b0a44ecf5b13fa2d2446887250e4e16fc0648f2d0b86280c3c59185113a515440487fd2db650b49aa54558b8615627adc9fd16921c9c39288d11e5a170c7ad81990a9a223c1e7843b09be13846ee4f5b96921c9c46885c31e5a03244fe8a030e4a16fc3c5843b254657626eec3871aa20b1c0db8ddc94071c9437786f5079e205c5ea49fd94062d24393945501921bf437a88d1268239747938f5b2de627f2a2acb490e4a1bbc37a80c91e5a170c1e78bd49eb751545a44f4f9e9e10347ad4f3f9ee238040fe8f3eadb71dd4b6d56e19eea0fcab6dc1b70c45546e2fb822b2a355b260da93a2ad870f3cb708558abb30e1cb874e11ae663842abbc4890ade1134a104e119c225cdc71649fbab4a39d2468c0c91e5a170c468957713f62d245d2872527561bbc37e85bf02e6223c1c083a7079e39d42ab878b090a113c9d1823102765024aec877f26a957662be856f258556467018dfb081637f2961d71d09e927ee50180c90b7e2344abb92c31e5a170c4478381079e2d2439386fd0dea1bbc3c5911d230a12145d580cb2e06160c227821f046239749ec8f272de6530c4fd52c3a7561df42ce86c70e4a12242be92c32b1155de46880c90b8655daac4c57d0ade13c2abbc5bf02e6066c1c083a7090e1c9c37e86f50dde121421d844f07ca08c4aec54558e4e10fa468c0c9234a2342983c3891091234650188d0943f287c4e54eb79d6e173a96dd30712e54a2e2d2932e9d0f113c24249fd9eca3dc47008e87085604344fe502186ba0d4c1624e5da61a078c1d6815f1ce9377614493549ba716941ca837721792f564478bd3a23a508250dc5a516592346b9585bf02e603242e18b490e4e1bf437788d107020e9c73a8a1b0ab2154c242843b02c2056c22782310032) (q (ReplayFast.packedGroup 6 0x169450f932ea8bb10246fe544d8b4e173c85591d69fcb15f42b784ec9f5b16bc97945758b2a13b42ba85de94433f647f284c51f592876a268a1d091e2882a26c49d092e31c2810c38120420f4275bc5a51d6d503e2cd84ec9433126c2508a18a8170054af55405818209429e0c38510854e2e4408844a00b165429e9004a5f3580c1e1518b8b4a0de41ca85cf12e625d44bf8ffb200622c4997883b077e1e343a5831110411f661bc918b217225d44bf9003116252643ec83bea2f70a24ad7917aa50b0de435593172b25481638e91f3915e25e27a7c6c71e9d46761908d50a30f1b1c4328840a15f218c8575137a3363352831c38510fe51fa82cd6c7125940c643d96909ee342ac2ad4f4f90ee5882780c7050b7a120a6eec6bb122d354608992e28ef31b343bc8848999f0e849804c8b90d2431a639c5a30a4e17325fcc54503292fbe03393b297ab0e7c85c4bd39e9e109420c8f48978f22c41e14ba7865e584a5ccc3b120c50d2e028834a970b0e2cb524b758fe644da5b1c58d174d182e015860a969303ecadf4a2b851e595a4fdc7032909237e1b587370d3a0d6412948a983ea22a212bd18f04ad19761d09058891b16dc242438d8b5a4e2a0c1c38725f10326032865c8127017446f406b8b1a1232005c0c90b862d240058b63017a02dc0358117032e0eb44fd406b8192170c5a48b63022e002c2e18b4900d63cb40c184870e4e10fc796806b06222d24064800b0b862d8c0cb94af0306121c370872701821c9437a86ef17aa21dc19c8bab261a0e3451581b72dc64d54049951d170a31cc52983790b4a5702515d303146d0e365ba8c8b16b9060e40b888f2e6e1b245e9409b87ce5cec00c409395b614ac56f400b81922e6407991a500d6026c40a88170ffe0cb419c880b10ee03245cc85bf01e6170c5a48b631e5a4a1439786e1261a28ac5f7835d06a60e340c1800b059600ec5e3400b97f20c4414982b71c9600f4279844111a2333c52985a510a62734458800b242615b428a8f0127fd002e06680931766169442990ad0016273421488b107862e325f7c173062235449818b5d14ee16945f78b6d2b8135465fc82b71c9613cc220930511a12fe65fc8c8b9ee238040fa8f2497f32d6c5fc409b81922e6407985bf0b862d245b1806b1e5a223c898838919160eb49ec8e7501360bccae582311456561a645c5c316923cb444780c9173203cc2df806b0682322c39387290cca55da645c0c9173203cc8d28b490b863cb444780c9173203cc3978bd38dea1bbc5e94b998b86065c5a4c3cf00d5028e0ba965480d72d2439280c900d6170c5cc887f03322d8c05e80a3002a04fca9340a3973221dc0358b490e4e4d0437a86fd03c63c9c05180c900d62d2439386fd26821bd40f18f27173206642e1887f16c603043ab86e11e5a2fe25ccc06b01922d2439393410dea1bf42e18b99191603bc8c34c8b819201ac5cc85c316c603045d58f2d111e2d2439393410dea1bf439281e31e4e322c28e86fd26821bd40f18f27016e02f40609327233a509409c892328162342645cf2d0dfa1b845fccb75150d2e6603580c916921c9c9a087250dde1bd437e86e11e5a170c442818b1732030405e8bab17f203bc1e48d511e4e028c64591f29aa3005439393410dea1bf4392838728a24c3488e918511aa3774a52843f2bb23c1409f97031aa1377614286ef0dea0e1cb7e8ddd0bee06dc3bf8d509bbb1dac3de8ddd0aae46ec21d4bf983164d040f18f2701461b849a081e31e4e03045d580b7017a0e1c1e49327284a47cc84a9513240a05743e34b9983164d041c3811d04a2094c06880ef0bce0f240da81b71e4e028c1b2838717f217dc9029110969303240358b490b8621fcb9b811716c52d260648b490b862d8c08b848696c75bd408e4b49819201ac2438b490e522d8c08b948e96c703242438117110a03240358b490e522e641c3825306ca0f24128848701de03d49d980e901a2062c7968b631692198c0648a05175601ac0da83870e521adc24380e901de03d4068818b110a3cb400c951b097a4814818851d08725bec1fc5205a12a544c39e95aca06312f4b7f84bd058204c40a395d296c728145d581b527660e1c35b86870be618fc1838b630a3a4684818851720d651325b1d72528b92d260648487022e0324035872f0d3a1cdc362899b268203a407780f501a20f245a48b63019201ac79383c90e5e1a7439b899b268222147968019284a062c1c38b4f144e5ba4a19949b0586544c3d08bf908765bca5b1c38700322d8c5a796e929352d26064806b2682062c44283871e5a170c0da824d06ca50cc161813b00865bf482996df0882078c79392892de6481235bc611299501ae035887f0192170cb7a806b0d6e1bbc37a872517a501ae35b872700d608749e68b49013e032407985c3032e1cec06480ef0dde0e041d18117000a5024881538da3ea25f25a4c6b7019204740358727043e06c49e685c316922f1a5bad2db072a0e7c5ba4b498dfa28ac1c083c9271a03343c5857b16914e360bb8b4880d7170c03580c92dea1adc2e1806b0dfa1bd43939187832e39748c34bef872a0e7c5f752db8b4a4b6c2e64bc7832e16fc3c597410909028e28e843f2de501ae064818b110a0e0435b86fd0e4e1c9479685c3079201ac5e380d101de03a404f81170bce) (ReplayFast.packedGroup 6 0x24c34486870c7a26849e981bf134e1cc454784f1058e17749bf4a8f8bc2137c4e1cd4b1386329c2078caa9387104c20b8da2934f22dc011840501261a244d093d30b0615c423949a18046160c2b889a11c9611d2049c8b70bc2008c2b8857f134e16ac8ac8092934f0d6c2b883690afe1ddc2788819058d26861b6835b0d96094a45bc8b70bc2316465748b78bc21f768778ca70832362a2f0c5e100be1e0e2bc8583090917862028023232102a605485e11b1e101c6d145e1883610246c540a99afa36042078d8280f32bdc57586b3151d008e0118d4a805b16348c54023805a326403c82051aae01e40f48833106218ac20c80230c4259548818647015230e44d385e10fce1f746da89c31b891786b5285e088071c546af40a980f208046a140238f06351c6b185ff004601440f48831105a187c20190bf116e1f4c8258781098202a2453c831105e191c18187d08f071064315805100f208040f48783114e35b23c1c1e900f2080420c862b00a20d2c8d185fd0c5645248b689a70fa61c3c4d0407980f2349a0a1c40b252d01e60168079193103566538427195501e661d80791a9610640279196815317fc21291d280f330ec03c842b1a9d01e60f480791876319c316804f03960b3c6618831105e351c01185ff0f06358c054865b197e1f4c6b387c918d2352a054c5ff0046262c4c6904b117a3b748e9929700e611442608ced00820adc0a1811f113603540548ce305ce33323c1c5ff106220b415c861f0f121e0c26087d307ba40fcaf54c67987601e40f4847d98ce59540278d4b18d2358c8cc847c98d317f465f8d670c86357c9308d4e88fb1884418882d05721e2427584df19da11f46a94c67809e262486e92411a95319645a88bd21ba263488485e109f21f4c3e54c5f879e44c262ccd930826369a61dc079041e355a4a4c4f923c901e6016821d1876350c03c835b0af20d8c1b4857f129219a4332863f0cd60c1c6328c590a2223e41e88c6698b30d6c1b1882f18d20f446358c6f18be31643ca8dca98df20bc18d8c6d18de372a635c82f18b631f463a879f1b95319e6338af498d320b4417888b111a063c0b54c6795920c6c56d4c659a96105c2098db111f2368a621c41f1b1530f67879108987700b464c4c39883201448ea49c38c4220c441684df0f0220246e549a19ae623e46bd499388be0f6a201c425231901e601681e90af215fc10e86152aee264c31286690cca18f428d8079196e35e469e8d111b36270c6da88f91b9501e602c836306d20c146a18d4b06da0d8c13a882f00f233ec69c82d50a0a268463586e718c901e603c88fb128a100c67f49a1987630e43ca8c3c932700b410e89498c2a549a47cc82d105e177444548f79a5234046b789931af11e8e3cf8d791a7a0b446884093812632ac6c7840d1b05024e0498c9f082e35f2049c4090846328a016c1e90406083401696df19e6024cb7484051a6249e469884e12c2e0da41b18305105e1e8c3e584f91a4e350c676916519fd1e8e3fe8d6a85a7138c3c0409399e65b7c0168405041a080c10881e918ce34c42bc857f0a3649e48c784c109c2024c6bc8d3d1a2233dc47b8dc481270d6c1b482c72c2e0d8c18282d31a5234046b78cef1aee04843ea809285a7585c1698cfb1a5a33a469d82d50a0a0a7462142d38fba0b4c3d18d0f19ca341c2fe829d0e7226848e647a38fba39dc47c89490f4614146cb88f719e11e8e169882d22ca31a462187a30e9a33d2633c5790afe146cb0b836906c60c1420296f52de2363c93c8d6f1a5a341c6cd8d9f05a214048b28c6719e213ac4104d9f8fb61f9c6bc4cf3adbe00b4106820303d25ba42028d9f1a6249e428784e119e5367e1b183691b3e0c1c66896e919e634c66988411083a35f2698cd8b08163602679d617080a49e48c784c11a9610446d696e31ae25b5c6988cf31b560b4c3ee873903960a744d04d9f9b3e5ba2b7ad6f5081610546c156f59b1e10846be56e9add25bc620a84111b455ba66c784271b15367e20296e92de2155c2ee8d9eade31ff46cf56e98822353ab71c5fd1b55489602f9224adbf08446ab402d805a080c95b56d79a6201746c556d5823226bab2bc7dd0fb635ca95bcd2721ba442c6a5402d841a080c10881e9105a24cc4c48d571a4e350c31689a71ac6187cb2b8d67256e354c8c787f71a8e414c2ff84c107ba138c0168ceca56f18b44d38d6310664adc3f38d470bc2464c32196a59abe5a4638a8d4eacaf18b44d38d630fba196c2ff8d47231e354c8f88d4aacab20cc41886210bed588630184c508b20f5ab0bc62b0c5a34b29c5c3852715584e44283372bed582e24a86a900d5580e31e8645043157ae316865a8807016c2828402abb318f439386848cbf197c27a49b18c5a26c2ae9c3652c151f661ca858d0fb109961c883c106920992ae5c6e7215956fe25080d72b7d57061bf86ab00d556fe2d3858d1a5d4cee1c485992675568e18d95a2ab5b0ea4b0b5089888e42224b4c2032a111d7e15c875e9143228427f85e50a6e1d744ce8968ab0f018491455778c7e549e41888330bed3ba677481f103d637aaa65d4cb0ff63d8aa65c7fb10023dec20787fb1edd5266167900d2399442631c9108a90b521430988010ff63d547bd841b1edd06a601781a8a90b19cc521536d872a16a49b6957a943f))) (q (ReplayFast.packedGroup 6 0x34b6142832907460c12694c33903560b22688c39f25b5341e10381e499f70e5485c4cf592ea400c3aa4cf3892e173a674c33707a1336685585c899af16642d988670bbd332624c8e66997f40cc6a442ef85de3d6265dc5af0a2532ae7ae8eef046a3962646c3a521d932162cc8c7b8b5e177a63cc3af2c3131c6b6389bc98df5ccc20b842d08463e92635c5b90b0d319620484151c25317e2de95ac9887169c1cc8f5a884b1094a8a4c3b870658a261cc39d2b7d30761c09612983717747d84bd3872a0efa4e1c73d24860c0c3e687d10fe6415a177cf790a0a3afa175c2ef05d5269e348869504f126862f585f10db101ce025810d085601ca4c9c6010cb11d765e995908ca70dfc355858d1079192630289928c6f3d9c0fc8f3c8bf7101c31b9564894f1a44b1e86d488fb11f460e8c8d0ca231ea23ec47d18361934602447d8c9e194c63c43dd805e0f720f9c5992715007600e8d4e81231f7c3f38dad0c7e369a011c7b30a2100762538023008a160c2bc801d012210c423e4091894e59540488643169d024eb2b8d9f1b6902465a780910c92129cb2a80930c8a07cc6a940918eba00742538621004615c42bf80910bf51f8e19690968ebb129c31088331062310c3ae47d59a96359c27e8d528ebb2d3c2538621003a43a46a984a70c42595432186490046024c3ae87e319da26840f9475d894e0074b2a86430c92008c2d5829301261f543ae47e3803a192404984c91ac61f5604881f39a96350c69381f31acd1d766b185fd0fc2352c6938d6700ba1ce48e091130eb9192600e84a70c9210cc6ab4649894e007401180450b0615e423ed3c7011900766a58833094e20c43108c43003904162ee89c2803b326461c847d0e1e041425396550c4a008c2d580931ab64f4c6558ccd08a2007432487d521ed1926693870f105a20bc31e8d5f23d653dc6b59215102a170c445447d820a129cb2a802308fa19246ad8d5727a618f466692031abd192662f8cae88fb11f464c864b094e59543248105004616ac049882f00a21f543f189a7187201cc00e8c3a98730414011810f1875269e45a949918c91f8e08280231a6a34e49e991eb199111f664c8d270046129c2d5864b0faa0144b2a86430126359c860847d1a8504160828c990046129c725869d06da0d6c12984a7004601142c185790fc61212499c49719091d7e28987ca83e707cc8f841058d3a0414253965518be129c310883126aa1cba082c10500da1a7425396551266269c62f875e934f1c4c6ab863d1abd24ce082806d0d3a192c38b875f887e129c31080930046160c2b8857f210a49e460384792a021d7c4d0922e8bf726842784105894e59545a78645020a10bc31280230b56024c49987170bf61f5432c92b7131124ce2538105085e355a3eac06d06da0dbc1b193052a0104161ad84a724f2137c01185ab06d2160c34e90852d9e0b1c082965501260d8c4d38b4f0c7a1914321830f24ae24cc2a58c6b0faa359a4d3cb4f094e008c2c1869d210a392c2b8847901820414b2a87830e1225aa499c4a706b649e426f80230b560da42c1869d210a5b3c1638e4b0ae211e406081050aae0cdc0cd41058d3a129cb2a80231c9601142c185790ae224cc23c80c10176041493c96cf09be150480289a70c8630e24d3c4a71266008c72585830ae21a7423c80bb020a49e41ad84df0b560da4b6782c7200a1504060806d2caa0db41b7836318e218fc4d38c6e98e3129c0228579187331c49d041058046129c72589330b0615c434e847901760304b2a80450af215fc61c8105169d31be6ab8d4b1a4e357c9828cba820b190c28d93a300ca1c240824c39894e24cc2a1842f0046392c2c185710d3a11e405d80c12caa01142bc857f187231bc321851b18e34e8c0ca4c6f8af20d8c324850f0312065261cc4a72caa1884011883306da20c42bc83630afe440c32382790a3601a4847815d03bd24ce84288b78a7e4a8a3f1c05f1c79129e2538d4a8cab58843f0904b131639f2253cd4f106620c45a784a70c2a18f42fb45ff822a5422253cd470046129c22c845b0bfe36f49e98cd68bff2d3c6a384a708b630e2253cd57116e17fc6558b4f1a8e024c01187830bce195428c8933126e437448f8c6f00da1f8c88584a70e2e34d2637cd5b08761c5c63845ff9aae2d3c2ff8c398b0615e424286558046179c6668d271872008c0fa8c9900be31ba2ffcb4f1a8e30e432a87350e1e042c04980231062356c6ab8ce30c0a264c2ff85e712661f4c69390dd03ea07cc8848c991a8613e4048924521e119565a787251ad517fe31585ff0ca91f8e01181071932017c721410b80ae042c3f14cab906620b4b334c9f873e163485c4c6f822a390a634c0572481319e2f3848498bf18f45a74c399872351a62cc727169d310e8818b4e987330e46a749938052264a61ccc3908b2116c0118c3b999a4f4c6ad4c39916e008c53d4a8f9a4e07cc6a149c3902e317a4d3c831105e191c17a87c89343010492347d59b7e1f546e345e19b0e3e0c22f8cd8812710142f08093210a26844d38413081a36024d3cca7080e327a4d0c5e1080a024c8428ca3188635f2049c405012649e445bc0230b0615c445b40938046160c2b88093116f11d49e984728127024c45b85e12392270a049c8b70c2a1014011835b0ae220b441783690afe) (q (ReplayFast.packedGroup 6 0x1a2216ac66518b10b4e00e8d431a2e0a6c6b1429f900e57e214ec01d053e3464690829d19cd0a7e875829b053e33ba112c01d1a2e333411a8d5a8153355c054820b011e04643c140a99ad6015416a82d306c620bc1b48225060e1e343fd95bf02c62d3c74987830c2603440548b39213a2be216bc727090508961b685830af20d8c416882f05ae0894445872704ea5b54244422585ae08940308833106215e4416882f0afe100c030808d01160644a7e888c85af08940308833106215e42bf82d708070044288816c85af018416d808c85a70b5c00e858306b615c41b4857f1026177447c82d30ab21ca41628479247e13d401a878485ab35ac02a82d70b0615e41b1857106d215fc16a88131e12177447c82d30ab21ca423c923f09ea100c18282250a35100e031820b24510b566b585790afe0b543fd85132b7d0b5602a836306d20c2416a86410416531216ac0550f06017c08c808f011607a401a8039003a0da41b1830901522e0c47b82d51c9e344a16ac40305a20b5469e44039a1633947858d0285b719a491142d78b0615e4019811b278e022a12ec01d1a460a6467b42258ff65392082c051082e2802039c01d1a2d015600e8c8f00aa180468b4055880635ac7fb960d020a30f464791750a32349c02782cf003a0154039898b1312263483f90dd117a0f3c11292831a45089600e882f0ffe1f2c27c91091a3a008483e40738c5a5a9432c4055991e3fdcb068c3d080645d428c8d2700aa00744178073131657ac3cb822480e709746478ff71a4e18b483f8073127109766b58ff72c1a041461e8c8f080645d428c8d2705ae0b6c3168311104e20b441787390f221e7432d8c7d18fe30344c4880b067640346498dc318da330c12e8379077b26d41de40739ad63fdcb068105187a323c20191750a32349c02a801d105e01cc112c219181901ce316801d104e1e5c32d8989131a403445e8cc30dd208946d48d1f192200840d390a100e60dec45445199ad658347fb81051abe100c6478c3d003a14647fb8d268a33013c68b8627039640344c496911325100e64c8055991e30f46b5960d1fee041428c801d1a4e353c68b8d5f19c6100c30081ef04c201544d845198232017c00e8d271a9e345c316840303de264c045898b007200cc8258d470a323332647d60d1aad30f6b06961a8fab59ec49341059aae353c08284271b4504166ab801d1a2e349c0f78d4f1062323c6a58cff187a13e492281050fa933fe6ab8d4f191e33fc418882f059e40d46b387db1b4704146a94cff95ea323e6ab801d1a2e180469381ef0c5a1b843e9880b0ffe196c6b18d671316262483f900d0c1646246768cff191e00d4ac383390f09323e4c688bd131240344c5907f1aae007468b86011a4e07bc6478827105a326410c80211986302c03990a1034e088c1bf88a881ab0354215842d1b453fde6b58b4f020a15fc6a987830bce1cec6a5820705e64fa464c8ff719fd586e6ab96199a9e10446a55617803a0db41ad824d23ce3c3ab06cd6b102a20b44178b4f0e4e583262ccc590d1158361e7888cab9700e418655bf906220bc31f87c6984b30bc3cb8c2485a70074418835b105a0da430882d32bf15396418882f29c956e601a90d8ab2312cc29e84eca003424c8009406aaef128485e507784a6093c04c9076aacb0eac11382852036516c0bb88df0eb60064b76960caa9f0ea4adc551586ca0d5c16154f78d1218fca428684a9331b6c30c8474a8d7067c11d516b81725c5a7ecca7715060c845394fb5a7fe2b8a736c61b0161399649e80049cc700448b5445f9cda117c73284591cc5117e22e845f1f5139b67ec8e6d08b63ed29e9c32507854ebe250855aa71703c41d89060a5970ec4965537f8b6621629b2c5c123a94ce643d8d3685d30a0417451c187464702982c32921294ade2d29182a4c3128492bc39f2b95491e1d4961aa42b3a3cb478f88a40b0e9481c5203910a3dba8f8c67b0e6533ce2d28cf2a3d7336496751d590d242d28e9c87b1ac9470619488d49e6b1d3c79a51a3879e3bd470181f71e8145f61e7821e9f3345f47cc81eb2a9d466644286791045465e1c29642a323255c29392e6a31b03d413b518b8cf21cca8b6c0f5090d3da611a8f68a2cb033408e5159915620f2787c36d1e1d444eb8e8ef0a06740cc4be4f999e4207bc7a04f91841e0f42169c2d305853e3e7cc8f8f08163e424aac38112a9442e2d2884ca1e30e6c85650ef833e3922876d6b926bd430608b8004a17f0e4cac950b78daa1bda38fc64b0e3d425e1c883c0a07f21a47b75015818241ea7aec69d1eb748142ad4f0f803a093a76ec3a125b53afe1c493389cef00741b6835b049d39661bc93529c7b03c40cd4e1386260dd4b3693d499d30e046744e0f85323c6222ac45512a5376e4319434943b168cb054a19943a125450c4dcb8832383a6e3c813100236126bec3b31af9371685b83be9b7f3cb4a304dbd876a09ea6dac9731b633ffc9ea4dad873a376a6d5c70d090d367ea3583d09b1f0e2c36488429b17067c7754d878c961fc26c1c87f0d924d926c0d03326bd35f637d82789af71b2437b4d7790fe25ea6b9d015275d34d61ca8d3492ab0ca44aa4d6d837a0b22698c3811a6134ee3b88389058d34e637c87309a6b0dd4b1a963885c70a0418b879905c534c61428329058d) (ReplayFast.packedGroup 6 0x1b84a3a48998c22414a413c53710b9202e2d184028fbb12ec0ad85148f9f1efc3dc85f68f63169ca1347a386f24c5c1e0479d8b4a162445587548b97147c25785cb24a6133a3afc2270ebd1e4611390610ebf09cc8178e6d04991ba62d9887507522172278c4f1113213b232dc5b910b109262d9859910ba14dc42f404f8e0a34ca010c02103da013c80781ca848b091412483708cb318fc3a285f68caf16f48614629908a15ac682885c8c4f46148af46018822128c87c92408bfb026401d90068bc30e2cb378b85209a157e35e85f68a6f190c2af904c8a331ec48e544c58c7a3c4a244c3792e29100e2c485cc87e7220c8f843dd8b5e499a1b1c5a71dc6172a174c5bd089a1bfc24442db8f9a379c3e342d3807e27f41fc861d10910976107928e81530e046cf40558c5217f432b400184ba0004054864b00aa007410b805501520004201429f8b1a16948ac409380764922000c0a90c96015400e8001043e024c14f94510c8a2d3a14fc0a90c96015400e8001043e024c2c1857906c60da49db804880032d3c03191f9003a0db41ad8d6b105e20cc04995310e4a093c370825d000214742b8882d24de089460f8c27185a30bc2c9839f25b61774614429d82320604a71425dac3202a2049c0a904ba1f746b5805501520004049864b003a097410f95010a3a20cc418835b105a20bc1b48c09181630342ee8c050b1a16949cb85cd17fe25d40ee90030bee255c5fd970b0ab109766b580a90002024cb0c806311f2147400e836d06b60d8c416882f0bba47e48988559049a097408c818b04f21b843928225185230b46178bd10b1a3b7212ec36d06b6007412680631066160c4188571105e15fc907808f0116074c0e780390bee1f2423a84f50c2e08946158c250bc2309a06fc19501bb060428d4093812600046b588090ffa0154054864b003a0db42bc83630ae215fc0e8821f01ba09e42ee8119241e022c01c819509ea0604b3b40dd839e1cec3c140d580720fca000c00101aa07a4049c5830af2319c5a74049a3c20c240ef40019aa60b6c16980d50152192c02a801d1066160c41885790ae215fc04980011a3618ac12e829f0526037c32385f7232617e414e91490086262486e80dd080233e4024805724860c0c0928cdf286241aa06fc57f0b0600742bc85711a360974418882d0a2231d4410861d0f12130406f8536853f03546a980010afe160c00e85790ae2346c12e80550152024c16d82d30c960d6c1b4829f0f1a144463a8c491662208214fc0d51aa600042bf8583003a15e42b88d1b04ba02a402a809305a620cc4188d230c8e17dc2fc91a684bb007427c84fd09fe348c4538cf88003015405480d501260b6c169801d106620c41ad8579105e0da42bf8601000218748da85f705861894323865b0a22262c83f825d17f6314c62481a703ae00ac620879f19ed0976054860100aa035404982d3106220cc16d80010c3a17dc8da86471aa6097414f84fd234d0a7e6b7829919e1097612e8d78800302a4300805501aa024c6a982db05a6070c325801d106620c41ad8579105e0da42bf82c5000218642fb86250c8e196c2888821131231d46048c7d189e43742d481d7053e037462d84fd07360ba2000c01d06d20d6c02a82c50152180406a80931aa60b4c32583dd1aea36546e0862b22920a6c4c58989189e41fc86e8821034e03740008d0d080213e445343dd803a0da41ad8055058a02a430080d50126354c16d82d307ba0a7c14e862b2292010c4c490dd01ba13143c28d00898b0a6c3c28d0e87bb00741b4835b00aa0b1405480d501260b4c3258c4f10421e341ee8f0f18410f7641782d318a620b46288d6b0d5631344418885189631142d283952b2a4cba16dcd5305a6035405480551ad601cc6a382db1a85024e4188579105e15fc3e990e301250b6e3f381f9257e0b6c1ee834b1a950f7630088310af220b42bf8ca3196a421c8a482931316412c83f83dd246e1f3c26087890dbe185c3f98cb10a2232dc35984fd18ed0b6e0fc92bf0c0220c42bc882f0afe0b6c6cb84c5131625446cd87f321c5131695f8d97005e20c4416904b20fe0f7491b87cf034e1304228823305261e2430b80791b290b6e0fc8f0b0fce180431591491316262486e80dd05b633b42628d0885b718048a4898b20fe1f3c119904b246e11444c490dd131e31a416d8cc1197a1316092803519890b6e8bc8cdd24ca336a169d6e90151035605482d301aa0b6a201ca8f14f10b6e02a80a9151e192c00e91bd05a702a432580551ad600741ad836306d22a3c10b82db060a586420184c5058a0b4c5fd44c58af220bc2bf87f30ebd100e4178c0d06c60da41828bff0af215fc28a87a318050b6e00e864b042e2a3c1ad83692b0e0b0cae582db053a5bd45fd42dbab0e15fc2b895cb09de00741b4835b05860db4418882d0f12185c127830d00660b561128b46853f365c14d8d6e8153355c02a8d6b106620c441680a908060a7c16a881311f253f400e8d431a2e0b4c64c8d4f03ee2fec2098d4a85ab20b44188d6b00aa100c14f85710afe0b54262883110660b6caec8b4e85ab35ac02a857f105a20c4201829f0ae20b54262c61309da354c6b18d4f05a6351c64c84c50852311a16ac01d106620c416a4403803a20cc418835b06d20b14b6c880705ab17dc32082d5042a)))) (q (q (ReplayFast.packedGroup 6 0x942617c0d10b6e576a49dc863127530b697190ab199d30ae432947e9853253c971427b875221bc13d4c278f1a317a612cdc50b990926433824898470304a434c21905a59aa60fc3ab2d75301608b824c9807402c9b04bfb871635ea4e0c5a513812f461ba9576979f002c5254b6b8a86145a402c51f1db51fde40287f70591078619581e096d321c46b04b658b664dd25aec88321a92d4e1bc83211ae6255a5a7d04918e52d2e2938eda931305344c44b47a0be57349af4b398b3e461a598c52d0805138e29e84e2951f16342e6426184c23c8a533c5a510a528064028d84936b10e410984369363000466a49938b4e24f61bf960a91431b8490a483789a211ba3c0c54924391c4e42987130b9d1a6e77d8f2903da381232dceeb1bf207b4790452f8b6214ba2bdc313078515e60bc81928adf21b46de452f9106177a275c3330cfe2082271c59518f511f62ca854b0bbd11ce1a9830488bf1ad422f885f0ad615dc82683570d35117e1a9835f209a15bc34d42d5a7c6427a160c7bf0cb50aae0d6821484e31bec43041e1839e4252048c0ad16dd00560f088df002a0e94a2d822707020d9c3ad8d5907a2024416382c303564aec49e95472aca325c3858b750dc215ec2c0817316ba2cbc5a5947529b6051c28d8b5283c300541d28227202e09c422f83a507020244138824b0592089ca04861703c2551408181171cf107861388091074a0e041e882c103c2092ca4141e1874a0e041e882c1110221ec1558271002a406c80b82272812516c7fc8d5d055a4eac42481b7007a078481583f90ada15ac6ac82d52242062c08d8117264e09cc034843b0a3611f4297855914ce3b3a160c271074a005480b82270582117e7fc81b7007a45ea16ad11b131e436a160c271074a089c1c09409002a0244a2d83d104960b2430b82c10176030c23886bf144e3564a119547016218f4b01843b1f32292c5a685dd06d10b06048827104960b2430b82ab074a005480b901b044e0e04a04945b07a20ee436a85f10d22269c41b8d5901a254dc01f9341100e48f43c08a4b0bb621d49cf896d147e294c84e94db0f2e2ee2155c3a507020f444448a4a84e3005480d83a5202e089c1c09025049a06d4138942501f6436a138c381044e09341d291710c365024ad7912900ce48120f0d52921c24812048c227002a0e041d280912886237c1b84091802a0e94a2d822707020f4401d8d5901223fe40db81ab05560dc40b98271018207843938d7f21c1078611380911ff20e041d2801505560dc449e857304e2161423991bb2a8e06ac16081b700760a4c21f83f703c236246528ca9084e32b20f0c4c1074a089caa38737169a3c9c79f81e100d232cc64a8c9b19421f9430188a084e30e9411380911ff20e0400a82ab06e20b9c4c84091807600541d2945b044e35641c0869d0d221cdca04809108e218641738b308123005434e87372036092c1d28381044e0f4404885eb0da2183c173827304e20b54a62843d044a29e41b4cc6f1c2251746328e0c85ab02443078271074a4d0408d82270da20b9c13981d1007610dc0454271844e0e941c080910da20b9c139860f0d9e17ac00a869d0e6e406c01d945b1ab20f44392824b0dc2177409f82712682074408d920f2c7e06542a6809d1116170426a42718bba1474a62843b044a1d746038c01180a12547ad4225a34608940fc95b6844b37940fe8eea81230e9400a869d0e6e405c01d917a802b0e941c083d106d220b4418836d003a000416282c3002a0244787824d0c2e08943c089fd1012201c2bc8992844b0e041b4801d05860e941b68091049a1d6c1628f0f0c2e0004419883109c613ac09c8d590bee18f421b4091802a0e041b4801d05860b14419836d0b0620c441683a507a209c444385dd1112571416a8781027613ac09c9561167208945b489ef16d62d942fb849908be02446b842d590660da41c0801d058a20b41d283d104e22224ae282c30b0615c430e877f08e626c41128a3884e300541c08369003a0b0c162883306da160c4188571074a09c404980cb04f209cc881868d2aa509c600a83690702007416282c3106620b441783a507a209c444595172b8a1dd43bb822505aa15e600e88331062085c0e985f685ab2d1ca9a950084e30e041b4801d05860b14418882d074a0f444428271006a04ec3c096d90c2e540410f82d484e30e941c083d1110a00541b4801d05860b144188579105a26d409c8125032a1e040c496d90c2e089450082710e5d280610b8f99168d26d61d2801506da26d40ca8b4f286209e24dac38106d2007416182c50efe04fa00ac38106d2007416182c5074a0f440008833106220b44178191136a00543bb813b09d604e44458a01151e2d3c39786630bed2d3e41886f09673024c6ac8b31a20609ca547c83306da160c2b8882d0dba1c946ac8474940300741b68f0f049a1c946ac4015874a0e041e88191136a0da400e82c510660db4418882d0f02584c40387f3002a3c3c611824c802b0da400e82c3058a20cc1b6882d2b8a28e4112875b2386046c049813f11aa087c00a90da936b0da400e82c50b0615e4416882f0eea4cf444549b1ae321d6c5e74993aa6a11024c7c013001a031a4c4c5232a9925469a7817c91ef16541ef90510a9215f427748ab84065312454c22f1bb9229ea528487028e) (q (ReplayFast.packedGroup 6 0xbac39946af811e378a350c5ad072635cc2c983790f464f6c1e086af0d4224947fd934f265d1bae39c86eaa89319ec40e54438b225a1284dc8312135509e053869d191d4c1698283f6a83f1bf46b85281a50205a27edc32f2c4a0d547ed540da5364c7c83d42eb8d3a1cdc30783831942089c89492050d720824320940d0bee20c417553d18706488a9e3c6a92a21420694d93c720f54026354849921021c741a4834520114f2e1c393d1035604ec88f53c98b2e153c6fc53c7801e4c7a9dbc3af275f21c4a304f238c1e3c8a9d2c86d20ad4e7e2a7921ca71f1b2ca2452ef85024bba16dd40905b54dd61be960aa6e72214674534fa6be1ce431786ea9dc73b8c41d533d839e31e4068944aa63b4704a2a8c9a9a0318fc39941c18cf64cec0e78333042e248467e8d010d82070298bc5bd25b14c264318b8525b14c1600884bea5cf126ca7052d9a9ba217296bc3950ba6460a957c54b16b904ae09592aea5a30d0c1854d6f8b1a0a7c6b792da8e271c4c8494b31a5b2412459852bf872242f2659c12b191a32cc957c06902d94a3e19b8014a507363c364952b0ed24d5463b86630e55499618d83c2a4a735142f05249a2b61be43d38d45266631dc336872a951f24944b989b3077e2a3c3f296e4a48321d482b42d9874220ac0b88fff1ff60b6448c50218ee221ec810523d86f24b441e295a2a46f41d4492522b8e2655ea914c8e3138a475caee878d028e4702911c8852c8914be2a5852ea3e30de48404d679ace43ea8eac1b7279546f63e191c0a377184c027509f8a3a427a8d3c6ff18a1468e1c296bea31719bc39a51898b3a1d9c4204dd18eee34c242ccdd11aca0e243b8856d0ad61b0435a86291a0a0d743a488590de64e6a8c3c7b30f5217da8bdc22d2b4945e6259922aa2eb0e54aca9182a2e35794ad25159897250b28a4c6ed08bd26ae22686bd135544c625985c10a3544861f583ed009e401c8f751098fae20ea875c92521c73fec84350c389765102855c5bb27460622850c4b324da111cae385fd2191427e9c79330a10f214c42886e10f1a37ba7f2cfe508e941f6b40843707c24d52807c7c30a35314e37982c081d703d462940e581d603925a7c58d169e255a803d0072111402e4a793aea00f12dca204c4d8b3a31327fbc5c1104d3da62de88269e5f204440b88449e5b219c82b4f29910234da791d4f50d013c8666a8c5301de4302789c50123ad3c3e2d881030f153c2e43c8d369e130ecc1244f0787ce4e7a774d3e92832529425c84bb0e4e10dc9aa83e928813b8e3a5883d0d3a507a2e8c5d10bed3b3e1d08e6d914e39760688e4f82fe4274474878d139654946f74855810e2152708c7af22bd38362b6921c9bf316cc43685de9bbb0ebc1244dc58b764bca6e1c381220d37060d78671043d36a6a1881889b475ceca8343bd872a20ac1118377077926164c28fd896772cec59a4c7b8a8a31ea6cfc2270de251cc8e74d9b835652fa6cbc3ab26e5365618d8317156d1836560831315c900be017860c993b0e8c7ed9377039e0d943c68c9d04e936261ca83790fb216341df87df0fca4b5c9454cf38b1633ca6bfc3cf0029209e1d483850b3e209a6bdccdf061935e62d5877724f11c4e496894f124a3fec1ca85a50b1a1c4c68c4d7581e209da6b9c6a91a8535c62d8925899c318fc3fd86809687080c5a1460d99c218347834301860221126b7c69d28cd359e079819a9ac73d9c77881ef1e45357e2cf96369abb1ebc9f34d5b9e5a35826abc8b12af5354e11195629a9f1fec3134d4b9dd23cbc78181ed1c15351e3598d438b261e8a4cbc6ab132d34f61dc96e69a6716542a485de9a4f1be4a404d238ea24f6a68bcffb1ffe16b468b817c9a431284ae04d1f8b1a4b9c3aa4d1d870e379a68dc1472b1934662c687a29a2f4c748eb4d1387623082687c1af0ded010602084f29a1b12cc2a085b7004514be2ca852e9a1703d40c9409590f60e1404a4d09a61a497442c4d038e661a4439a4c7b910631ea680c879202533fe07e80f700325694b3a4cfd8cf633e610e8037042d0bfe17f82f906e1332e41f8cca99ef0a2c9b34cf1824204da677c7ab051a0c22676c4b52111339e2b693a7223a26bc2894ce5903e532c4124ce38c22183c4204cdf802200340b64b43806e3c7259dcb430eaa2cea66ec175264e237a66dc251199b16ac23b46378c6e3bc2662d5a5236d1e461d5822704e6076c416838b0f224c9c0ba96088f230e2c41683ab044e237c84d879099870c846124cc19ed2396a61ec6d3187a40aa65ec3af2b6132461968c90996f220c8c54245803a09124c4c399131132d60b994ac9387191c4e14425883a1092659c35d2ba525a6031896898fb179c63e47818b2a1e0222fc86508bd32c639196b687bb14f41ee47dd8b761f72650c3832bed09c61d9827099370e8c9824c958b2a5642649c03b0f0931a62088c688ef3167c3bc41a98c1a06a228cc86d0a3132461d593c8991f0e44a384c7fa7ee5b8263ec6451cb931de9aa951a98eb0dd49d24c6f8c1e59e2636c01d2a19319e1bf946498cb0cb4a4846b78c1e1ada158c01d0561317e1c5930898b70ebca974c5990d633f2629c99119a931462dc87cf10b9313e2dc8c4d870a0ea44134c4b851a1d22624c49d0942301a623c4b3188314fc9f4482790d2209c8ea4c3da55e) (ReplayFast.packedGroup 6 0x94412694b306ca54428aecee1064e5b9c2e1936310f64574a534515aac6461c28a54a7832a0f24ab4515d86760e0c03095b9011606b4b208217049a1b449219515032a16eca5584b32d113b8619396e70b863b841c194a70ff619d4334915d0bee52cc115964104a602ecb7493a30a2d457625c819503024572a53d4a703293b8619396e7110a09ec2e18ee10cd24d8c2db83832bf247bab4cc10926c7030c9b14ee1864e5b9c19d85c3043e06b47709363817649360ca83c921553b860008a0d032a33549b14327adce21ec44283831dc219d41938211249a5aa4962d2c504a149367708327247e08443348675100e5b9c44285c310f60cec0008383233606541e485bb21f606240b095b9011613cc16480330b425b7c128924d0b0d56360d594332049560e0ca81812d310c9e2e196e710f60cec4428ee1100e19d433495830ff628640f487d3032a1f74a20801b035a085477896b3059e3db41938f3cab0700041c18109233606541e4898f0b7643ec0c481e7042a06ac0d690850f0a5b7c06384f3013a513a770d6e70b863b82895d12b0a2d3b860ca833b074e3b84259950f03025632a87c5bb03120584a55821d042e06b404554ab8b765c82770c38306763b840c094a700be022c01981ad2ac60934ac183652955529e0c0917d035a55da770c3a70b760cec43d888521f606240b09363011600cc0d682512b0631bc7705363874e16ec0c4833b10f64d048be821d035e490cb44530d94de1ec45594ab98b6e151c33c87330e6a5a0437a933283bf4d8c98681df24ba529a037d6fb157201bc554950f156a2b5c56c879d15992aa65548a9f15661e745584ab995722be457b879d15d95bee5398a7d150e2a14468879cadeb2aa42958aa4ade31a5c38656ed94b2495c53456e9a266019428b56e594e21ec452a56e384a6186c12655f9a35a1c34a5995f8acbf15fcb2f83708b07160ca7656e18a361ff428956df8972597cb6bd4690bed5b3e8c3912f28d15b1604580610a2d5aee0ae911105fd5a26b448820ad73495c54356b7acbe1442b59c8130ff61904b5985169823128424b8c10ad4b0df45cb56a3892a495ab3ac487223a0ba4382952d284245642af4d3b8ee259d469d5691886e00e421f568f8e661cc43309332acf34e1c91d5677858e59d6af290caa79f15b49e7566f8b6e59b69aa9258acd71dd43368824accf00cc88f5657a4fa584ab2ac0c32b2d31fe31f843e8c3b0fc430e8c7eaa4b1dfca9256438e0a013ca5993f8938312844e0522d8e9e4f6a5cdd22d173614b45d0552f8a825a642a087b32a5d58f63e18516ac7321dc69b447b88f609426dec86b1b7953961c5856d09722114a72904cac6f18543404d13844e344ab1ac8631b7958c62f985eb0f661e2440d56299ede3a3c0868e06ac4319c4397561b807a446a83ec54720f91cb63648b851b1e1d8463b93550cc21cb283ec5b70cf241f4a8c5619897231da66dc0c32c82336ab09c5b71dd24e8c07c8e86a8f73ffc7fd905f28f64d7a4d5c38b0b3a12cc2db87b90f7e215c2af89ab2c1b1d9c4245597a882546a9c3c1752b2d14568d58515270e12e4a595609888e120c6f8804eaa37546c05d80189f2f559421b4255a66617dc0db82549e673ccc1688f96abf308ac12955eb83ee23b28ddd4ed087246ec21f55db86ca41da507ca0f13d1574eb6289dc9a5f169c69755cb88423d2a807c5b9201d571e250849715fd183630695c692671284499460d8c1a572aae6c16502ba0062ae5cad506422ad2adbc5e72b6d571e3068ac6ab7f1c949f3492f872a25cc497897e9aaf355c4e651ab8ada46aaad8c6e125b5430ead889e29b2b430c28d460d9b2a1832adbc285061d52ce36894b2aa37546c00c55b18a5a27a2acac7c52b231ef42fb558d8a823712ac3c10f1cbd535e3b8902aa7fb0a143e293fca70b0ac412647ff8fe61ffc1634dcb803a535a212d385084a372c7d05577a88255ae25d93e8aaa746b4aa9870c808f06b402355658cce19cc2fb55638f66145a6d4c3b11b5155569598820aaa70a44a34554d99aa12ac000552f89661d8c8c3952587d6503aa8dd1111ce1545e50c8f6eaa1b4614a86551189721d22a86d3e90a3614743c68cfaaa0312e48af54e58d9e1e1aa70c6c9205d5376595852d1621534e1458c20a99714fc84354c58a8e421a516d30d24ba553a511ca23092a28b2a56c97b28cd524619a9540a90f170ca3352f7aa2a4bdc164548383564094128883f28654a764fd8766824f005c093929ca90355ac9094e698ef61da49cd93551cc3198c3994e418eda1d8440693550e55132e7348e61099639026cfc3df0a9210e26a2cf6f093f127c521412b825609ca3d3c87707161b246c78b850ec2367a353c44721a6555222fc6f928c2456c6a2845f06a61e9c682939b2d4508ee5c28d0483471a9c0d1823aa8e7193c97d96310fd5494e4319252847b02b4356823ca8e3040caa2455f8d9e157aa33cde90aa63dea9acc22926b1519633d886b1a8a456c37c87a726661cb296cd4d3138d47562de92d910ba5214368877523a94a362f7928ca4931d1c25f514d90e24922890c82f0b8233b489049a5a29a26926dfc3b31b7d51762c685cf209225f23f8c64f06461fc2459c37f16611ec62d388b30f6151564418e80a8971f2c303534f818a5032175c6fd0e62))) (q (ReplayFast.packedGroup 6 0x170c2ac96e7018e19f49ac9416818f170c5d480232952526c68685c32dce008cb9593bb2336526c0ca850b0a1a23e42ac8383018e21a41555417a82e45f2155d11d090e0b4cb78863d0875031e44580c728720aaa807c5b7223a121c8c2851b201e1f14b7854a98b6e121c8c291af0a35526e9dd80230b861564b73810926b302149ac924ca77749b42e18ba929361fe4b9594a500464eec0198061011619f431394bf254610da9ddd3bb2c662e6c7b2549b8212526c04287f90b86528eb098194a9375b9c3fc887f190621cc01196331eca5374b7a839f215a1b8424353bb887210fc01f867707f11fe62db8487090a24d422687f8a56b1ef4625529398de1a4436a88690e19497e10e9637042948d610e82150c2a3a4a5becb7d1741095e12b84f4a357444483b510f8432580c0f34d0d8b6e49b4554c485089e58fa3fcc643221d1ea6106966704a1031e2d080c7223248d2333caa90f622f5453745e1ad5e4fa20dfc5b92d8241c2011d6e70706170c0df8023044e58acb228e4d032901be821961b049d008e0df96e70706170caa080230a8e06fc0378d371022363ca8b406fadce170c0df83832a82008c2a396e70676023c19b83310a82147413d925f00dd008eb7381bf07064a4c2e18195037e199c39696e707061ea4b22833704f60e9c0b980230bc234340c091aa8f531ea43fc4d0d8b6e0624943815b2aa5008e2db9563030246140114667837e5b9c1c1866725251d8eb0382528ccf1d8c40185b7037e5b9c1c19645066e203c33386610cda31dcb5b95108ec706fc33392b51a1a1cd4681967d0ec6206a95ad6e7037e199c2e18195066e0e0cb2285c302e60e9cb1885b70e6a1b2c362967d26661684b6f89351062161a333c1bf2dce0e0c33392938b86550293ec6731049490e7b28f4b084637fa906cf652b963d9a904cf2b1f0207bc77f50b78c2e4b12333d6e7037e170c85b819506760cdc1c19645074e199a85bc1bf216e3dba895c831296639da333c99f1006199a4cfc437087e00e4a5447f98f661fe44cf4673886e3a1c21f46678ce6199c8af85812dbd3a1e01c96c897f352cc9f8499f8abe210a23dd27d11fd06feb7385c3037e11ec5fc899f1a9f5a2c988499f874a089c2a383831a9e551c04591f9035a267a6a7cbf9102645f40d687fd8b76040c743924c88f706fc5fc8d4f2dce16ec0df8813102e1ff42a385410a3a22142e1912b11a24824047920d018611ec92d4f5d818609440da8cda88f716ec3708c7d0a363c9c23d8c491eba2a02904d6e7037e205c2e1912b11a2353c2dd8813110a09ec904920da88212ecb705209ac821e2435f953124b544ae6a78f97888e16ec2424e3b80ce017c10e409d8b7606240b0808b215602740844d4f837e151cb738885143221ec2a085c30b76204c40b87fd04f60e0c71d80ff11a2146c2be84bb29da510489e84a707e23e5c0478c7d1a9d3e5e83b8789045654c271dd6e7037e15042a3888514320e9c409881704f61234226844f090e54c4855913d07e21e240478d4f9e4e33be2128b4c8f1306b410b41bf8b8606fc0ca4783844e0e0c97f9042864f00748be41bf837e040cb7381bf074a16ec87d8383044e05cc947965f22be1e0cb5841bf9cf25b9c0df85bb0f120c9c1c180ff2d0233bc2ff8e430112093401c822b1f2d33be21f81810ff650ea3c4c5c3032a0c9c3c496e7070649b42db887b110a09ec1d3818902c2476472192c5227a121a3c4c789037d0fa601f83e925891e266a7843e83c7078c10e4327837e170c19388d10f121edca1d47898b865b9c43d878900fe234433f833b2256085c73281af03560e0c9f4956307925b7a3c4c33b11a219fc9a0821d043e019c0d7912b0f6e0e8c2758cef2b061e22193c1bf0cfe5b9c19d887b110a0e0c2e18ba9064e01fc0429209297a080c0f3912b104217cc2f585f11c76546ca4d81252b921e22904d6e7037e170c193808500fe2ea433f833b042e00740d581af1cca06541c185bb074e06240ad96cf22224ad44104ba9a1f60652193c67f0676087410f81e38b6e49b421e92a309664bcc921915e837f5b9c0df83270002170c5d48227070632348cd8195294e0bfc72641bf864e023c0df85c32e56078c4689208a16f128424e8af291a306040ca41e3ae5642dc19381bf00025b9c4428c490b86466c0ca818119aa03fcab188d103c63b24799920d14e942de193808f037e5b9c43d888504f6170c50c972b032a060485b9209a5264824a5152939e4e1fec28b50b797562d5cb5c8a70837f0c9cb7385c3011e5a640df451596b65b920dfc3270b865b9c442808f04f621ec0ca90fb2946529c1e78a190a2a201c0df86b72bb2121a0dfc109037e324c88996fb1a1a4eec27945158b865b9c4428327011e09ec43d81950b7604244c794a723360f241e78001070614547708371216e4a4c855915d813a121285bc2ad094e121a770c36504525c3228ad0fb29463c9c0ad85bb19265bec686851506e25ac4aaa45158456444401f876309e50c9eb7385c3064e2ea464682271b320cec1d2928f000221ec442838323360654a5383710b765ac40ad8291256617bc2fa882104164294b4c90b6864f0c9c770915d00be538c04585bb018600e4b2086bf0da2060428a515d9dc20c9cb73838322ba201c3fd8669042252ac06196c4a957) (q (ReplayFast.packedGroup 6 0xf242db8007169a1214212803f0139031e2db81fd000e008c34496e7079e0f2406385c31116065408480010046170c0b98e7521f6077c79396f31eca156c2ac850b12e616747fd9417007e10946048c0d259e2ffa063c5b7018e07f63c58a18818f001c01186892dce0f3c7b38f3d018e078e0fe8dfe818f5b9c00388690a2a2d6c08480a700461a24b7383c90b6e170c9b196f30ab625d4242894b0886027401f8425180e302c9e38c00804b2fd43d88bc8803b06b4a6840078b8606542e180c7000e0344b7383c92e56008c2dd8181003a078c12180852dce21fc43985bb0706541c77484bb051633dc28e853f0a360c14099814117661e343de87c50386080c9768c772666093c3a5962104421b8401285a5272a2132012cbb31782099c2b085cd12e6241c5da8bc316f600945984267976a2f0c5bd84cf12b6257c48389b92a0a099a121c05f011606b401982510d8a090a0f1d6e7003a21fc43980c7030216ec2e1800700be0f24b95802305f6078a3c4c53f0b410bee04285bb2a0e3ba425d851d0a7e146c3c68bb316e5078e04581ad0066094439494bf2741007606381812dce170c8cd800700be0f24b958023070600740f1808b03c616eca8384bb051633dc9f4851b28b251a418288f90a7e0bec44595310282496c770948283c706b4019824d04a20d94a2c83051116075c36790a4803b001c2e180232dce5cac06385bb0302007404283c92a0e12ec9f4851b0a3a14fc21a878d235e496ca5f8ff5035e1f3c0f142ff8942125c4998c61272e32220f1c75716e5007602f808b035a00cc1288c6f003a52f49d0401d8f1233849d040078b8606542e196e700465cac0638007003a06040f1853f1dd1078e2e180072336000466a80c703025b9c2dd972b0b86008c003801d1b82078c121d3a10f7a1f1463b41e3818e5b9cb9585c30046001c00e887f175621ccb1981810b764e843c68a530b4a173c4b98ffb10a20e6c51f401d803a06548cd84b3030231044d8401d832a12cc0c08c41030216ec8cd83c90706000400e82ff048630dc0f1424380021f0c121888a85ff06041e4838322fa08740d681af03ae446c852909b04a60bec2af81e3a262222a00ec1e32741001e06396e72e56008c2e180070706466c00e86cb1cee59045bc82ff032a2f8c33e8e3b268246ac0a08cf697c715641c1801d0d9639dc8cd8b7905fe59046e08b1e96f300745bc85590cfa266c39d821c96f326bc00e86cb2c8237048cd83c907062f8c58fc0ff2b2e2f3cb3787dd0282137200ec195163e343400e4b1f803a15640ca81632c7a222c3698257ac8255da00ec195003a26bc5bc401d8ab2095a003c007018e5b9c1e4972b0706170c8cd8beb1b8219f471d917d043a007458f82ff03ae429484d837126660a2c83b4b1fadce001c5f5867d22fa4a8cb95821d018e38ec58f4beb8b86001c06396e72e56008c5f581951a1b466c0b185bb079203fc6869507097633dc9f4851b028223e43de93410d6e4ff2686c1630b760f241c18011035a45f410a866b0cee429483b909b0abe02c4833888a97d7170c0ca96e72e56001c06389af00462de62dd8b790792541c07f84bb1a1a146c0d581af1a7e46bc0a0821d26ce3fd432c40078002031cb9596e70046170c8cd8559000e2fac0ca8dc107060bfc75e9576a26f1ca433290a504a53af60d6917d27d21994b0c42ff80ca060486794f305fe1ca410e4bebadce001c01185c30ab2466c06383c92e560e0c4d7949b2aee2f8e6e08bcf27d25b7cb2f86651c76433a003c0230b861564063972b2dce13e450c8257059e234475e8007032a446cb1e888b2906050467b9440800f07a4119801b035a003c8be82151de205e432086810bf2001c0d24257935e145c0f1cd3f043a18fc92f40c7adce170c0f18257018e01fc042951b002e4932063c257018e170c000913696ef12cc2778c930115095e12b90fb1cf1095eb7385c3294e031c2e196e72e56078c12b8be30a7e018486c91f9035a46941284b7196e22dda5f1cbe3010a528a5f1c3c917c6022c009924c97c712cc0d68033032a0944394950e84af078c06380230b862f8c3fc85b72336167441684b30b0e14fc2598beb089a06b40198039006a095c1285119a42246d442444ef807200d42774be383c6031cb73972b0046170c5f14c9380c24bca5f1c3830792222c2dc8be30ff214fc5f54be380662f8a5f5d0d929512f8e00681ad20e20944b5692c483c75b9c2e180c703c64d8c506954c83c7170c5d481e2848716743de87c50abe497c42482fb04561d9a0f1c0c72dce5cac121853f17c619f40f14be38a7e1fe23a0cbe326d62faa121d6e70b86529cb7381092e564eeca4d91191b820fd406380230b8604246e08001179e4474649887f09660f241c184f50e82540c1b8824322f9526e00681ad22fa5cc410a53bb818e5b9c1e4972b0046170ca54919b09664d64445859d2775505e2dd809d0b0d4eee2db8487246a1a5ca9853598b724fec10e92b5a9ea497a5bcc00d035a34325b8cb7912ae2dc2852c3650456564418441e383c645f26cdc4b9256934368be82150cd6079a063d26d018d30de18583090c8242941b2828d0abe093a5bed00316f9199e641878d1b36199c24b8b01160a14369cb8bd5186d031e9dd80230b861564063867d2dce505c68693bb0046) (ReplayFast.packedGroup 6 0x65402c81792882006c0d288eb11ae3aa47668121029d18de23d96e70706001cb12873b05da16dc01185c3043206bc28586370e6a4d541e389af048a1d149d046378b8646b42c1c5b7206a26bc9d0456b9cee0e0c9f583d08a2b0ea4628450d84565112285c3a9234d11ee23d80072c5216dc55444e58746426a267c43b087e14fca9c43638b864e8428881470a3a0d8a23dc0072b9d0fa600383c9ab8e3dba182d04d108616749c942fb8b72215c28d406f844e0e0c03742ed8e6e283400ec69d2789001eb738007044e0e0c2e181951a9e46dc00e816102b65984acb41db83b6323200ec0072dce0f3c00a85c323360bb42db83a5044e008c1c194af1a9e040cb4591b71732222cb2f815b0dc220b461096b1256600748af851d0a7e1d5c17f85b7070644742428849089e1a7485581ad010a45f4325855b12f222bc38c8a4c803b001c8db815b2d165b9c1e78015074a089c2e1919b00460bb4a57888b18420a442f783831732353c74987fd035a00748be42ed800e089c2e190690329090e416824285570bb4b6b42678f86326a121c59d1e2d08964178c6a83c7183cafe41118ad646ca04ec4f71c860b22033c5b920cd012621f84390c264382012c99104cd001e03380072dce0e0c2e18025044a027402f95091c8601241b6824c813b5b9c0f1887f10e600941e480670b6e001c9368487230a540c3708725013a044428e853f1cea146c641878d0486125c1558c3f2d862f9a155d2db17aa0e845ec42438ab625cc7fd910b2619078e11280252dce019c00380230b860aac121888b105a012602f83c9079e0e0c8cd85ff03c6390c1478435049a3e641b280488557170cb738023000e019c01282250556125c250926d15fd0aae1e782ab0486222c416805f079e390c0f184350c6d090e121882f00be0f3c72181e3086a3e62155c9910ff210d431b8e4300c2099e80794a8844b001c51b41e380be0f248cd828f0bfe390ca0c851711ba0942088d1d91ca623fa04ec47b29490096b7383c9079e019c00380230b860274012811104ce21fc5e781e3092e0894393866f0cc631dca8c94ed0b0a15f42c185b72dce0a3c62394190a36320c5828b010a3a1e343de850c851f06042674225879e10ec2d5822483c75cbc0f185e72a31099e0888025013a5b9c1e78067000e008c2e1888b051e571c0f1d72f17de10ec21f88b70c6d0446012809d2dce0f241e780670b6e001c01185c310e621a412181e32e5e3c9c29f94f5085e1a0c30786110c2a1a6c08895192426215c468856d0a35044624b84a1190e24cc3a78c80804b0274b7380670b6e001c01185c30222099c43f8bcf004a125c15586cb2a3239dc37787270dea10eca2985ab097209448cd846e855730545fe8bf3182e304c9b5837d0b4a0e7c4d98b311ff6532c60740258b862f3c43f80250302311c774851d150a2a1c53e879d14e5099e088809d00ce001c01185c311160a3c6088266851f20b42db8447208a167c061938728820652133c0231cf2060414782ab04ce10e2155c42f0c264384a0c428f887e099e28e82fa82235b9c0038873022212845404111800e5b9c4348b5b02225b920fec4b908d9078e2db843f087253d48f64111adce21a4439809d01a20f2403385b7000e008c1c18181188e04440f1951907c6215c6ca4111887210ec28e94f50d06156c307861512f2094446780a70221078e95183e91cf6447a04ed6e7079e019c2db800700460e0c2e1926d223a121c8c28109013a07f439390e1254e18f495d81e30d6e185442488570a365144b97869b0942125c4998c870ea2315204ec0670b6e121422796e7021249b41e4800700460e0c2e1809d03c621fc5e79503087610fc01f851d0a7e42ac0128497182a305c5fe879d181d078e8c2899124da16dc44587f90a7e0aaa04ec067090e1b842db8485089e5b9c084926d0792001c43988690ff2304428e855b0a2a25e485588af150200fc38f843a80cf16dcb738007011e0004011828f10fe1a240338a191892111c36990452056167c90980c3202213948c08c9680cf001c04e82672dce0a3c43f81e3079e023c2db80672e5e008c18244cf801e0e0c4d794cd00ca370ca79913325fd099eb73828f03c6001c04e808f004621fc2db85c3079e06041338305ade60bee2ad89731ff62a0453892b7150d0a3e17d85c3000e0274047802303c6222c73c85c3179e00040b981812c661b2c66d8cd5288205042ac8b1f19ee4d9c147868b0fb90bee2e196e7000e0274047802303c6222c5e785b7079e0bec012972f00cf179c033914a85f70f3c2db85c3030228dc133d72f29d24e820f1d6e7000e023c4348007013a090c01196e710e61a240f18c49079e3c9a0f1c007013a090c01196e7079e078cb9785148487179cb8341e3879e21cc0c080ff03c65cbc2f3930e83c7170cb7982432c7a077c0f142438d1216dc2ac913110ae3fd43e78b57225a186467741e3ac7a3b247998a74818f17bc345409d800e023c04e4025979a2d6c01285cf12ea400c063936b17ee1ec45e540c797da1ec45e2409d8b86031c5e796e710fe21cc0038023013a12740f1950303fb0f3c7938ba903bd078e4ff8b5b17e2302c6068e47073e2df42d286e12199027606396e7079e3cf404e81e32a063d9a04ec0c72a065b9c063887f000e2d6cb7281092dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291451c8a3f149e29342c5837704461c6435692bf124e24ac2b285671202252c44f88af2be61184140955f0e42193c017411381e61d4487d963502e616741218c5f135624d428e96750ab61834089475181e643ecb1a872d947e293c52392650a5a4162392c8770e591c7e3598d188c6f18dc52847198722564a35bc3890ef6210a34dc6ad0e391a2e3568d908ccf0c6c96783c50c2918de6de8d5d0c47293437091f08c2b0ddc4d445fda64e094a2fdc0f32c26540cb4845e18b4a47aa2d0c60d2d19160e18d8aa08a2b54743ba85f68a27079c37a848689bb151c33c96572919133e10b8e550439129e2c29560803b1cdc00e88de88f75c849f443e9806e0fa204ed4c901390fa601a95152a6d0f26115960c878f16e48638d0885ff07ec77f42f187065912176c03907f10ade0ef85b720ce1914a2882fa8557162cb51428f8dce3442123c8332b75053e2dc821d04f64ad2090c9910241050e8429217049d04862db8487223a4614b7840df946212545124007800e273a02cce7727d5001e2e18195000e52bc0a740238cee0482007c6ed0a29001e0a18007001e5b9c2e1802301be539c02c40df870616ec04780df00be55bc46884472a3217fc72183e308ea09442b686d10a36142c32190552bf1037e1d385bb2ba20622011ce790286001c00780232dce170c0a786cb1cee0e0c1d383d10b7605cc123951f0dea335439a818118fa0aac147866f2c9259bc06f84b904a211bc7b78f2b1ec63e147aa85fb1dfd0aae2ac86870a26184c9e7425789423dba123c5bb031252540ad81612ca9089628e92da82870164b738007001e008c2e18143032a54642db83832c4a34dc1d39491135e311c0a086df044a142c123851b206a46b426e86cb2c825102123c1732a3212ecb6f94410c7a02141f1843a844b0f8436881af0cee188a0a1c0592dce003c00380230b86053ca8f819511a216dc0a193a10c8644aa0a7c0071ede12845264143888e16dc8cd8dcd0ab20e0cb1289af029e142c368825680b339e400796e7000e16dc1d3818902b60584a8d80c32b9d003e73c82ab08f606041f480072dce0e0c2dd82ed001e4d6c011822502862554123805f23f6390c27b825100b21cca123c2ab08f65b9c0038023001e0bb41f48181044a050c1d3838305da1ccc3988f6f0cc64ccca0482472b0e381a0a1c383074e0f44b2487330e622fbc307866302860bfc99942ab800e0fa40079599044b001cb198f6e80b3198c21a933300b259fa0d2c1e30d01050e3de87c50555037e0da82a5056e4d9ca2040598f9258bca0040218d2218f4391870c801f0bb423d847f000e008cb7383830b8601642f38021011e017c2ff80891c86003c01a80390a1a094412683a7254e0d944688437188e147406f8143061e1ef43e293330e19050e1c180df0eae16dc2e196490596050c37a86c92666168486940dfa18e142cb2486170595008602c82ed08f6001c01196e70706170c01080df044a0694aa0422588fe16dc11286f5051e1cd436482f0851f0e8c2f392a70cde39dc9aa828f0f7a0bfe146830e85e310fc29f82f0844b0e8c2f38383227644f4267836506da08ac14792010e190696b738023000e016401080df067e0694941805900425b9c011800708f611fc17680df034a1bd42db85c3135e311c17892a70cde39dc112935485e31cd49998831044b12e4a2741a5800e008c024851d0a7e1d5c0a1c2ff1edd037e1d494610791008600396e70706170caa0847b00b2179c17685b7000e008cb7385c302861bd406f82cf034a4ccc01041a5874620c43de828f2741008611987350d0e17e430a80212a7a27fa010cef11c563cdc7e186390041037e011847b00b2179c06f82ed0b6e11fc0a186f50b86001c0d29333106212e42c396330e460cfcb7383c7029e26bc63692f309b2444c67741a5867e1bd42db87350d0e45dc2f781e30c2a4b7481a85fd2741050e23d805901be0bb42db80232dce170c8d68583028620b42538e7682870f1c1c1828f27421f14178822b0e19037e00396e707525184a8b405985da11ec23f85b7000e008cb7383830b86589402c805f0286089406f86f50cfa1cd43649333106212e42c386372d4e059c2f081a5188e146c28e820d0ccd18de2db878919cd069686791330499037e1c19541070658948d6903508fe16dc19a81a5094e090ca7280de844b0e0cb12847f0b6e0ea442e850b07a25b5462381a50c3226d428482250d9e16820d2c3830f51050e23d805900be5b9c1c180072c4a07a401182330b86538c04583a7035a00e41e88213028655640a784c12c663bc47d88fe31ca23f0a0a1c5c3004616dc23d80072dce0e0c02c94e3074e23449d0864307a2084c02f808b035a14340198251007200d400d81e9046628643868ef10a1617e430b81a511e6420c7548fb11fc63fa40a18fc280b35b9c1c180070b860164aa0414f935e160c2ac84b927d1016623d96e70706001cb12873b00b2048431e820f0cee142c286867d0e19048621f843b116e086202cc47b2dce0e0c003962503d216dc01185c30c6e083c02c87230ce24d5412884b905ce26bc9d093e92c66447c39e85591de2006c2608ea91d9a33c47f440598c6e083c31e96e708f60e0c00396250e7607a4011823309f2170c50c86811de217e40f1860f05ce093c4d7836526ce) (ReplayFast.packedGroup 6 0x8c06e8a52860b032c08442438b8615647b242418b16495c526417b873a0d8a048c0910f5e05ec017809110f6151c011812101a209047b7849513621592120cb27092a3dba0bdc02f0046062c529895101bb162c526925714750246011802f070a024443f817b01ba090428e85c504860abe28e94dd1d9e5b72121c59d096641348af86b50a6e39840a24241805e162c011809101ba090412185a50b9a25cc123861f0b4a17344b982471ff621fc2db838525b6421c370848729da28147fa87332b321cc49f785850cc62fbc21a939b0bf613946ef833f1a962cba121cab30b1621fc396424190fe16dc1c28d831b1e1b24941856d140a44743a583050e6a1b84068864b0cfa19bc8e78c7706be1cf41e8851b0622051c1208a6f0b4a4b6c2e6839f12ee4b1c5ee40dd82f6125c011802f0316001c06e851d0486430a06ec18b092e16dc2c582af13e20e7c5ea92db0f1a1b8406e42af892e27b20bdc091005e037e43f8f6e812305ec4a880910b1616942e78973048e26140bd8007005e037c28e8243078d091e7fd8fff0b6e0e34aee91d70afa346a06fca3b0b1602441cf8bd5215a1e3437085b701bb121ca76857d01b90246011817b0122125c06f42438966457c623859d070a20b40b983a702b6058c1218247089e08c49d1837107ce15cc89782af09d902460bd8007004602440658e5a82f7008c017818b02f6279c24a89a90a3a26ac09049e78b4a062c2c585cf12e61ea4b7649ab81a226ac4d8c39f07422f6a4d5c51d0ac926a624a85a50316162c2e689730f5229a24c2c58b2dd905ee017802302f614fc2c58daf130a1474a6e81210b3a12cc123811922be31fc8d149859566062c396c38514de0e7439693b501a244720bdc02302f614fe24a8b2682f700bc0c580230b162614623853f028e1fe4068817b14dd26160118ab3004600bc0c5858b29ba29bc1ce802492b74e64a164091812227e230fc39f14b115ce2ce8f06804700bc2e1827b0b7221a462680230ab237d45cd81131fbd008e0178df512b6125424b89e710d2313c88e850b01d203bc2dc8869216a09ec64583a910ba190c3dc873b0c3e027c6278573070a491c08c8117130a008c19f4985905a1adc1588a27054e5cb230fc8690abe54ac92393c1067e0464308861f0431256e81f802e92a3125424b89e6878f291c2968a4e856f0adc1e3494d80864462499c44717f124764998a22920f14fc85045cb8b46172a3a8c5410ea1003e439800e91ff1b14b10450b8a164d3215ec2bd1b950bae44482ea8477218c11d48f982e64482475c3372041235e2de93089017147c40548cf8772261245bc3a31b8522664188cec85f30be4836485986ea5a92428c38b29c11e9ea4b87a688bf219422f47f5800e29223e4c86310b117fe02f85fe8f8b1fd444c41e187560782314c8630c51172e2c485ca8cab0e4c4a84137805604da313c4270ca9130e1c8839317b100be0178a4481132c8c6b08b2a805f02240178225891e290a089c495091e2bca044c113005e290411280890c4e1ebc2a387510f8a1f242d384c3298a229c4e587fd81a25b4a261c5a702e2162c5968ab3162220a41bc90931a324f6c8ab892708a6130c48e47c98f8a29645378a6d0b4a53148ed89cc8f5f151c33c84370ea25a441fc861910ee1cd2313c7c50a8e125409080d10acb29a459385a71c9d08962a38495092e0bb42b296350f5e089407986268acb125424b812101e6001c5048a070aca037c38c85a521d5048624381210c86189a3e2c391072a0e4c5ef456587220e545054225800e28bc5048623140d044e954858b005e125c2478a410f8a044c2b28a530b4a1f24079822521f62bd457b923d15911f2600389eb13aa188c4eb4225872a16dc0798487090a5434370844f27464b6c041851d087200fc08e4113805e123c52187c50b1600bc24b8a410f9228ec2d28395044a001c4ea811306ee058c85d8c47218508962d2839501e643ec88e84870dc21bbc37a822510a617ec4e6860d178d1f26b0f8a528f8b00bc3dec495149919ce2c6867289d721948a484ea8ce70de461244eb871217ec9cc856d10861b049cd87cf285913762d389c511c625d48eb935f2bba417c2e6878d0dc2051c068909e811316dc2a396810f5e3844a1d89350c4e12ec25994ed2376019437f94ff2aca19ccb4884eb003203a404442ed8a8e19e4a46875109ba10dc17687b18c321cd23d4c3a10f5115962b296e68e5b4ed476d80d1028e1cb23d4c5b71ffe3fec0bf817d01a2051c24391850dc2533c28d47898cce4b6a2fdc38927322112112c39f044a17ea012cedb276a051c06880248ea312cc2db867922be5a0421b83e5230e4d547fa472d8b6e121c8c285370a351c7e2c58a448ccf1b8431bc0d1090d188e1c8871e88c325fc4588718805f4aa4b738623005e2eac5208a5106f21182020c0bd00820942311ca451482199c01786370c45010684280408c47170c2b288950c46033a333c02f14a1158ea2e897d0d66158c4a645658df245a2240c287017a04fa017c02f1475044e4f489db0cce2752017d6e7005e29040898a53148a16942c585cf24ae25fc52688b10e4a1c6451c44618902294a089c0f321f600bc5208a53149e291451f87970b16287a017ca3b2dce290408980f321f60e44b0f963502e61cb426082430886)) (q (ReplayFast.packedGroup 6 0x5baa157c5a50b1625f44d990031ff61374a628a5e8487062c1cf858b048605ee2d2837f12fa1acc4d9829f1ff6147484341658016125c0bd8a3b02ca091e3de800a82cb00bc011800b02ca00bc005848f1472221455c8a4282cb123c2c58165048e0a766fa8b2c848f062c121c24714da2bdc2d2884b0485091e1238a6c82cb0594133cdf514a505960b2818b04ce14b451a848f14864e24523426796821694425848f1742090e9c482ae82cb062c2c585a50b9a25d480189731ff60594967936b048e2cdc59a824312a9091e2d285cd12e63ffc1cf92db0dc218dc82f41658f522d02005c02302ca091c00580ad04be2ac2130c6e108ca110c998425f8b16158a005c00b139d091e0b2800b000e2a220b2c023001605944e741df800e28e20dfca990a5a2a4a0bdc00713a905960038a3926d22942005c00b005e00960c58a34801728ec2c585a70b9e25cc7ff800b073a34bc0be80d1028e00942a394a4804b00942c585a70b9e25cc7ff839d1a5e03440be815d828e077a012c15d0b160e740128f6e82bb00bc0ae81bf02f5057601781bf0b1605740b2851d0b4a0e7c2e790e312e50576017824702b905960b28f6e82bb05747b74247805e008c005818b0b4a156c4b98ffb073e3dbc0df82432996156c4ba9003167509066fa8ab283bf1474a5241bf837e21cc7b741bf94a6169c2c585cf0f5225ca005c00b147505ee0c58a58801705ec017800b04f60904529417b805e480c00540df8d8a4fe206eca6d12fa295a005c00b1edd011e3708d2a8017011c2c5802f10e6002c50185a50b9e25cc06e818b177d03765018b9b0a3a45e2005c0dd005e011c43980df001605ec0c58bde82f7162c0c58bd70bc22f72005c02f0046011c06e800b02b905960c58873168905764398a528017037c2c5839f25b61b840ae800b27020464289817a82bb05740c58a6c82bb162c1cf92db0dc22f543c6855b12ea400c4be818b079a0f3c2e2857314ae1d2c14f8d6f27021a740ae88ff0cca31dc0f38a2b2a22576c0bd415d89b2077c0bd81192e5d037e51d887314a6162c1ce87891a5d0376017804710e6162c0c580df0a3a037450185a5073e3adc2e7878d12e62efc7ff95dd028e145a06fc1bf005e062c02388730046037c0ae8165168a090e2c5839f25b61b8493d800a82cb156c4ba9003031621cc2c58a6d12fa295c3a0818b0ae60e0c5ea839f25b61e343709381079e35bc394876327664a220aec02f008e21cc529855b029f091c4b940df837e156c4ba9003005e062c1d1804710e6008c2c5832f0486097c536897d0b8a1d2c52b83830e8200045ea839f25b61e340a7816502ba337499380df05f25aeca889469010206b4a7e821e81bf4a24129872901be0a7410e414f86120c2c1b2828b051a075c0ea814e84bf062c4398b4507460cbc2c58bd5073e4b6c3c686e1193623540ea815d0b6e002c040811922fd090e017804710e6294c01783cd0046011c0df858b2e3e051c121839d1a5e156c4b98171065e3fec4a78975074620ac9af8eb91a2e1b8412f827f05160a340eb81d506a2098447f9333264e44dc3974261a00629444be837d16bd090e19783a30b860e04142951300162d0c16182c524163d920dfc02f0316011c439802f079e2acc599855b12ea400c4b9802f0746008c2c58eb9050a2dc20a7d3330bf9011e7b780230b1600bc2e1888b008e14745cd814f0d125bcc1218a2d04c2051c0c581be84c316e48ca885708fd090e25985b90f8614420a7c0470046053a0dfc1bf0a62297c6218ac8837f29ac6218ad4829f170c28e8b9b005e03740a785c31116215c2dc851d24ce2e6a0a7c4b311160ea403381bf079e053c08c817b9ed6037e1308e84808f00bc0c58363008e090c011802f079e170c44584b301be28b451d85c31116215c34484b30b7205ec6b1972f006e0c3417d417b8966162c0bd8b2e81bf170c44588570dc20ea406f8a3b056e0f3c2c5830b25120c1c0a3816502ba0d54b8f8267165e4c9c126972f2c02094a06fc3a901bd0d8e2e18023111600bc0238067145a1a242ad89752006162c22784d9067e0d8a26cca8314e6255c542444f8b86008c4458243005e0f3c1d485b910c212cc9c08f650a1e3fd450284832e761f3c227929e89ab1dfc09d95c288ff0f3c1b1cf991e4e00dc9c0808c808f00bc0c5802f048612cc2ad89752006170c011888b0b7200042c5836314763d9427286e110ae05ec1338a6d0b8a1d2c1e7838309660bec1d485b90aca11fc077829d022e43040a793590b0e1354b5d84d9008d15961d484b305f61c142dc911d090a113c2b2929326b245bc08d878504a2421427a45c5907615ce1be8b348acb05940ae9327071a0062272c3a90b72019c9c09071090e0f3c08c814e871b020408e4363805e090c25985c30046222c1d485b900020e0419a8f6506c61bfc17d838d00f604640408991090a113c00c8a270ee608c2269c1ab264e523c85b958c871b0d8c1d48335070216e40a7935905f201a40ae838d08fe03a4860801909a60b321c6c485023a113c993971886c70ea419a85b900ce4e04838927b029d099e2ad8979115e2cfc34d8a5682271aa43568a9a81bf099c19488d50e0a5142048c87f070a1dc46b2949719d20cdc1ae958480470244112802281bb2a942988aae804700bc06f80910226) (q (ReplayFast.packedGroup 6 0x6c1a081e913f3381c87b8f62876f0e2c2cc8845209a06344fc83b70d3a1cdc50182a9184207fc4f84a0387161664475904c8b072a8c2c18aae93f31684113838b0b32413435e88450c2e25ec9cc953913f127fe79d8f3d08b6395a4fcc9f911d73d544758f4693f3089c1a082b9204a074c08b811b2c0609da475c10704663dbc248845b1cbe045c08d824b1d1e381c77f804b2bd50926244859924a616644338c5f03260e2c82688450c2e09241af8f09265a16cc51d85a112f623aca9c8d0913e2045ca96921493e3397c7aa845b1edd23ae1c5859910ce413435e824906be21149cc90250356045c08d960326fe191c90a4489949629142448a4d14a223ac36d81910d52032c4f38cc9139d279e4e780ad147123ae4758a449297063c53048eb949a416c4758a510322252c51d89959ffa273a4a5ca531476273c23380d70dc24022475d05b044e0e9452888eb20ea26ccb27894b1afe28f24a5ca51074a089c47590751366593c4ca86a9032232844e78a3d09320cdc19a8a4f25f628da475c70b10ea294a385d05714a51486290954a891329444a58a4109122c7457e88eb137e22c48498aad21fe1c2c5684489891229124d5c321153d12264a58a41135629341bc93530912270e0c68a34891326fc4588488936328fc52793d510da4de452449ab948a29341bc9353137e22c484989b1138626ac51d49c3939e26dc51c49ab8a3226ac4e1942913a1270e113837926a626fc458882f25d60f0c370965b119e0e1c9ec8a3493631aa42c987a3071e28fa4d5c3931ae526a643693789297294c526894b14a126160c68a6c9297290452286a90b260e543d14921963223b659694db15ad23ae58e8b211cb22b8a17ec2fd28251b066c286c10f99235e2c6968485ab21948a485fb0bd60b5235bc7bb27c64e6c35b4699905e0e249ec886926ca0ca46c286990f824f8c9cc86b70c3650ca16ac6f305a91a569d5877d0d2a0b1412290728f7b16743be95e887330e643cc90b2812302440ca478981e244e23a2c04b11d91bb61d388d6855f033c37986ed1b0a1b246c7878923121cf415787868d83033c376946d1b0a0ed40b9882f0e7a1d146c7837104624fbc3de468d81e64a1a199c67b06661ccc39a8d030d824efc40e87610d1a248235ac3890ee2359419682850d821ad4ac293bf289102468188771066e23ac04892a30cf620949d885508a770d5c1e842bd870e05cc1d6832d050a4c8caf282c528d2248c15e93bf0a7523fe47489cb02a12356195951290c3125495f42718b8209c437d80f11aea0c0c675477387161dca3ecc3b5025633aa3b9c28528d21dca16dc9c3285d027e16d809f04621ef69fa8cea836b0e0c0da832923d11ede1c181b506524a423d9c86912a91ebe1d4933d2bed18a61c388630ee235945c286bd0c511e264328d8f22923614067864327311e1641783b328b6089c1c38d7d2616039c66e93271b1a289a3b9c285075e0cac3b941b5835620bc1c393d904520ebc142817328d206dc0da93e32b4a4f9cadb8cea8ee74bb49cc87c103ae4252130c285075a05cc6108229070e51a4130476386ca0d5c163475190ee25ea29dd5490a751d069ec832d0d2a41cca19472f8666073c67e8cff1b3245ecb0a472da382326c7318069227e56d2362d1d30ee256122e2cc210acb040c65991b688cb44a4902806f03ba157a130c32d0ee2248caf293bf2b4a235212fc379072a16943ec8d89151e249c7fd900322124a2a0efc58d2509053e43d8ebe801729140a7800b08ca077c9d3895083bf053c00586c514a6077c005814f08ca5a2c12f89cf015a040c2c58cf312ea293451f894b0d5a098487841df88ca077a12fc00b029e11940ef89cf015a097c08180070b86032c0cd95cf10fe286c2b2446588ca1254526800b274e053a232c14f00160ec4078956902c2056c0a3818b21f6162c39684650b16290451c85c50b9e169452945c592fe22c42e2839514a51cb699590610e5a1b8457490f1158d1cb61139061264e436c13986e1204a070c8b38ac518ea2b62385c38f1ae51b163858103090d18de0b186368d3706c410f4637865e32722fec0870239053e51a8e790bfa053a30fca39217e29022fec46500151716ac98a40829f39e4529814f0b4e162c00585cd0a3a03d44534573892e51722b2d45d14a1158e19a95f68a270eac88344e589ee2bc226cc0ed03a209da023c0472cb111fe19691c488cb1c2c8b6444f81ea4e0a221c4950d5a4bea1b1c0f52271083e1c295f7074a089c6c78bfb0d920d8c8e7820f0e690f36a2d953f0d3a1b3c39b901f28124c9c076954486c71b24a9f435190fe2552184c32900290bee8f985c885f314ac68f42b78b4a336442642af8c221cd214ed3550e61090e0408218805f151c017875105da090a123c7712a3a474c19b8091273619ec3d9881c8487151c33c948d24fa0ceca5894e7294909068268e69108905ee2508c710ca500be3db802e82cb2eac81887568017002c5224023907a1a74862400b8046002c24b89ce805f0cc48cc4023848e00bc1218241048600bc0b28023031629641d0817b1561090e01781650046090c6fa829d0316162c4be89b3137a3ffc4a78b4502bb169c1ce817f02fa1734068815c848700bc0b282330016123c011839f0316090c44282af1746151c33c90c51a06) (ReplayFast.packedGroup 6 0x2922025c08d10f2012c0a181a593ce56720a1c8790b3206349cf8a430922294c51a8a3b0b5a1a2a046ca3900961664356808d10ce28ec647921d028606344f341438a3a219c3568a3b149e28d438c892b125222bc456955f14861e042a18a471492262451f91cb1bba1e341c492f1147902361bb86ad14a628ec64792d713ce16b44e1404b94822914046804b10f2032c4f389cf093239aa04dc313147d02360c6804b0fa628d430f89251ffe023452985191361023630f89251ff63ffc82f866726bd012e7968a450096294c1ca8a4f0af228d48db808d2b2628e2046c147072a24944938ffb121e24049808a4902c628e44e78a3f06ee08f43cb831b069d012e0c68a350726294c30f89251ff6293c98085ad0f522922024c39306a60dcc1ab92370781006e5268a410912050c025809b0912006c5228867011a28ec0d28a530dce012452789cf09323dac51b913b0c9e3d9a024c049031a29aa024c049139a22c49e98a3680931b9c1c89301109e1e34024818d14c901262a187f9126a046402494ec834b28ec5298c03149e0c9451b401b8096026c244838b0b322114826801b0e961a7453d8b01154e0c949e9864f125624a445788ad0e361fac37086e70f1a4dfc582404b949a1224025814390f2006c522404b948a026c2448249003629041c58599011a012c51d8a4f14a60e443738995139e126451a81431392273448488af11621c741328155212e0f0c34e80d1147a0d24188831b1092098c51f81c3075a43ec950909482871b9ca5a9349109e292451f878d02c62daa025c08d010e294c4e181430622012c2d683950dce4d8496b89c906920dd44848263147a070c9924143980628ea025c04b0b06050c142932504564bb40eb939882870c440258583050a060a04dca4d148a089c24482490036023443c85990bae177404d819302e60ec40f1820d04de09f4113838b0cd606940a1883f07ce092a137c20d044e064c1d8826f04fb54a4870827c84df089c0b983b118420e2c33581a50d7a157c32c80a321361d1c21c8511010a53546d441a5844e1bdc817803d040a06920f1c193076210dc0f1899e84971af43678227071620b42af9423096a028c88a41e3844e0ec41c5828d02860f9c21f81e3107e2e6438486bd076205cc416855f284612d427891b683c7089c817824f12d2069688d82728137006c2ee85d7044e1224124808d10f20e2c2cc818d0136069410681e32a720edc335916d044e0e2c169883f0abe12d407a8c1f023a092c1378273042a0d743a48a532466229c51a426f844e074413780a3264d0edea9490e123190b4e113838b109240bc127876709ae045c102869706c209ca106c38b0d9e184442441e3871610e40d2c1190236021c81781e32a524a9c13b409b8912026c21b4143871654e416996e28137089c1c5882d2d2210fc08c811b010e01f487a8791205e093497e85a121b620fc951835d058e41ac99b809a811b21e42ee808d0352290c7b28143149e19342948f671492429c3098ce107b9050e7a584091ead02362ee808d148612440a185eb034a02f408d83f5248506962f584910bba175c43c838b0b320694842894d07ea0fc41288039107e56248ef84830c8a580c88991271505069624881a50c7a49ec92141a5892248320a1ca430bba21e41c58599034a046c921814323ce0f2495641a5876e06941068a42876f0e2c842894d04a220fc2af965127ed08361b48119041a08ac6d5420d8716094c35e8daa811b023452185dd04190a361c5861c841b0e2c113814310f2064c1d8820d0be617ac146898f1d6a0da4320863d20710a3611383b1071651c4817420d876200741c58227028608344c78eb50c4a0da2106c22718420e2c416902f2dc61af42af9423051a183419e89fe811b177443c83b701ea0fe4046811b041a290a312c6890d0218763678d0e841b0e2c11381430922490a046c0f50f220e2c1138143105a40bc12688df2dc604746658681168600dc139835d041a168497e808d2a660b1a106c0f5023a089c812820d0c1a290c2488f8e8b430d0c2898340876f0e2c11381430b3203d41db83f98e12121a1dbc38b076e4a7442443b7907e4f842af41ad93ba27a44f68d3513b106a6248849913bd00ae11383ab29a5006e00d84890b324e7c015401b8912092400d40719fb2233c8a9832315c900ae52184911edd006e00d8f6f0932273a00dc3b7035a00ac03881a9068607a41c58599108a16847b78491020e0e2c82686bd108a185c38696bf1f123a1c1fc8a3b0dca006c4fc41a98716166482686bd0b3221143d08f471d3e012c0d485a1a726137c90e41a98e1a5afc7c492a30dce451477f407180560e2c2cc904d11d60d0c0f4810704663d547b789f10922045c08d824b1d1e381c3a28efe80972a8c4d58aae8057041c1c58599209a1af44228233052625ec9cc86250b420aec15c8e9f1dfe00ac025861d1d0e1014703921d085e27e40fd8f808097041c7aa81a911e622f47b789f10922045c08d8e8f1c0e012c03845a18c2e23aca9c87a1254654520d6c38b0b32413434e8737108a185c41682270756406c3c883011842039c07681170abe1e1c14584e3049a077400c922704ea06b429b92d0876f1684083838b0b32413435e88450c2e25ec9cc8625076e1874a9c87a11d0e4a8c1fc84052a2a)))) (q (q (ReplayFast.packedGroup 6 0x14843708cb7148509060c88240849328fc3cf8a488483099c82d92e914a2090451d89cf149e560451f42418b2622244aa8a3b139e293c51e95fb280d083e52280411496006c0c880cb13ce222472f41c195321e5454a41a5955e1e545554049949e1e54524404796521e5458c4041803601240238040828728dc18f8a3c8247048c18c88f4824729d418f8ab4808f52bc1b18192808329145208a4b003601240208a3b008e050c0918579139e28d40d285932af62eb449289270e963fec80188830a5e291c51b8755147a0af4a508a3f038a474479b8a4909260bb452141238af2011c09188831ac2294a0a1c143008e0e544418e810d3a350c0d24143808e51945294123a29a29ba023c047024628ec52781a525d2050c2c989cf212624947fd83950f461a745d6874b1a4648b49808a490b5e28d451e8a4702e614f464a84e3096640147ba81392c2651040008a4309ce43ec24983411f35050e0a186a11561050e0a18379200247d44f489d327a63524192892513c626040e0414393d62ca454280d7064a4be2091c047072a06942c98a4f27b61e8c691922d0e961a7451e93cb148d011e0c98b6914a50106525801b0092048c10781431386010451d888325d2011c1258a8506322b5a020ca3b11064ba402383110492092c1428923070e220c9748a8504ca4314120854b0eee01041fa857484830a743d5824084cb0a1449183870d724efc13296050481099614289230d724efc441968f01621c8c18592891e4e208ca9b854f06190906142824084930924125c59323ea5a1434e87310dc2355c9af4249950a0c7c561404791064ba452885ad0b260de48fa80472d0909063b2942d264608deaf28128841f048c44194550cf60fcc34e86e102860e5410782370b260de4b4289b3137226fc7fd895f1162214c42783bf0ac216a43c683111046207428e85450a96153c3a58b07099a2bba11bd2e91309083e1f986e128aa1a740d285931b025a120a1c123229a294a091d2e90246050c4e18a51149e0de451d8a3723ea0c949e98d491302249452381c1949214f48bc414393864ba40e085930726050c52941c195622cb45948a8510e24ebc8ad83af24ba0d04a778ad68247048c4e192e914a2293c2c985ad247a2d4c1bc8a3b147a28fc8fa832b050a517c41d412382460694107818d14b20e440e08236841f06940918393041e08de2c98f6f0f46397c34e8459017a4df439a8f550ce20fd2107c393034a048c0e0c5931ede11743d141a5a5d22942091c87114a50126525801b024629145208a39034a01244e789b714a1069643e804903490556249964c809329145208049147105169fb90a70e6901261078395046e083c0c68599028a31ec51a824114924cec51e94db147e070451b819f00925a4a0a2c20f149e063451a859904820e542d68155028a0344b68905e82ab09041bb8a3d02aa34d419089291492596445685af09c61b842ef8a470e6614743a98d8684830e5443e82379a8e2942107cb6514a505161c48845209a1dec3b486f127361ccc32082768247292c00d8123148a28ec520814503534e3451c41459472273c0d48a510b32279c0a2921d041e4e7c29782370d3a39044204237a67e290c2318a46841f279c0658a53149e1c64735892509263fec52194d90a8629220d4c87d14a105165b48192824729140918a3b14724e34520414390e21e8c34e8d388247292c0c68a4b0036048c528845f148a28d451d933b147a29042cc8c7b2676220c0a283330285051651c822306ea0e740b88a53149228dc41585ad033e0c7c1dd852f124e24b452389010b1e12bcaf9823708ae15a2091ca4b0036041c38781a916062b745488aa71602130c530887d06ee088c0b88145160a20ac38c89251ffe3fec16c89192bba417ca6c812301b6054c7b788db123e12a20a2c87d0b322c0456e9149276e2b2c18d83bb124a3ffc9ea8afb0df2456c8a882c1028906a60d48a510b3221f451e8a3b14820e24826869d12f628e46478241014e4fdc4f841a9841e294451a81a9049229041908a4e849321f41248a3b14820e741ba8a53077616b44928fff20be0344b2c8f470dc258b4450424994760a4c1a18171148228e45298a37077a18540cf827f124a3c0c75c83532591083e1078a51229216644388a3d0bf61bcc680937e841f4edc51a81a985260cf43068171148228e451d8a3f1a8206a2106c87f041d078e1bb91b883530e4418982810faa1852046d3d50dce23fa036c12b1841006e00d8a4a80970a14165401b8912006c5268a45011a22044238599273e294c928804b003a06440469031139e211c9fb8a3b0352008482d84990b5a36b40368425148506a681886e7148e290c1ea8f50811b0644025801d108e02345538b0513c23ff44a5408d8322012c00e81f324a2185c34e8881108e0e142cc808d0dc246b429b818f14a65a1c4f489d126be51d44e48147115e06a43c08b6b0f0e470486b41a9aabe277a046c84714a6012c00e819111025a1cb1d89d6803b07cc928861711020e142cc882d03220e941138ca1003a308418082a90abe56bc902846503a60a4400896530f05012e5228191019606444f388811cbd006e244801b149a29045228a39011a21e42cc804b03c6279c065939f0352396a0f1c5192676063466b8545028728f451f8a351c26) (q (ReplayFast.packedGroup 6 0x14be2cd8dcd09661dfc1f59415054e13d2273c5c309cd027e32183b502e6027a289d3f31c8513ae5738adf151a3cd457244d78a4e2b92247c799142911862938512855b04c41568425831629021eacb590e9e2d421d3c5a516610ab60988a5314820e9c2d289cf07aa002c5228a490b16125c1568a4f29b208ec66c42ada3a61a744e082ad14990f562d2859f20c6053c5268a4f13824adc250869d13964eac4a79347148d0e9e52083d514a629441d3842526e6293222cc51f148d10962c69261139d0f560b98a530b4a0f5400580071472293c528837f057a2cc452343d5949e2944024823b193d0ef63ca879f14250d4e4fa89f70ca627ba18dc1730b7e055450842d590fe519a15eccd500020ae64838c46856f055492c42ad874e4dca130c51f162109564328d850b3e0d4c59c84250d8e1cf43c38ce30e6904c60988a3c84570e242974131826228ea0d4d73b027204b491741558dea111c44c935527520facab041319a7a04c40d48155076a05cc115800b04aa291411d8a4d1492162c24a85a30b9225fc4588261147235449e9831b146e1dcc51f4261892a098212ac22b035205543e983b90b86225406786e1148a293412a8a5084c31184971423b8a4e2922115c19902a906a66ad81558fa60ee42e181550352224c4bd83bd001637a452987570092293452286e7092a0ada0d4ca530352055411d80f3045508ee00587d31bd21d5c3e9804917a908ae4bd91a5275506a60aa8389035105560aa8a4d14a21c4c52941558fa60ee42e1888f072208ac11d8bab001629145288a5314920de498085a502aa149c4e289cb146e400c4a788d70b921a7424787350cfa290a11dc0c10d96547c23b948f0e6a18f48fb845884570e44115800b148a29445298a3904762922115cb6d07220f0449280f32ab63fec3708536826334f4098822b04c2135c52742618456293c1308389076a20bc0b987712c6a218cb0e893b1086033c6c2959f2872486434886d907aa186c30c93f519be08c48658a2729121fdc9f984410eba4c0c53c42618f920b52115cd5b033208aa12ac49523e108ae0058a5106f229145248a1d149906662e080f30f150626417859b06e5060e0ac973a826334f40c48a5302620af452785a529ae09840058a4504922934524858b092a1b9c6c882b70d3a147c9d58a4682630af4a4b8b2b0332525c27586c907120e44098800b162e37a45ea879f04a62b52098c6c903060664a4b83890182167c8158c2325ca407406f948f264230f43b482ad057211e41af822b07ee09542be81310cc637a42b042fb85f61c7218cc3772ae90af652982bd077a16945228a39149a125434542bd949e0c0426688770ee2002c6b28a39147e292434e83770446474418c82af138a28dc18889010cf6584411c41a98b3e55fc0b980f30b7e1a9a0c4c1a914a50396072811d29aa06220d4c1a91a7a294438983bd0016097c5248a4d01e64db412482bd2aba121a2b0d5b11335157e2c6851d0a3e14945238ee31485156628f92da835334f42ac8a45035229422acc0f32ab628e437083910e3224947fd853794ce294a297c77d12f655fc44945218aa637a47b245138f2a42e2288c5c312f6154c6f48fde806700cc8a044eb8b122ec2273c55917363dea12fcbab149e097c528431986320aba26bc3b50c51133643b84c38b3e3afa254c0c10d963334611423384663e149a5969489331bec39944939f025a747034491a1322264a59448986fa20a441c448187d6484a041ce251c46105470b407d810601f400c4229824a4412098c173184204c411493a2826304c40728188830702f49f6407b871606ac19a948325ee02f40c1828700f5060e19a948303564bb40c187690ef608ac2fb811b2a424c92239d025067234a424092ec80f701ec09f41d986be08ac628407ba7561df4a4192ed264e0a2403d855f03b24c92122c38b0efa4eac162869d0e6e0912232c1d308c703d4af64253875a03cc1ea815f02b24c9c1288253023a00dc888445f8182411222cc0f302390b56432816f0712033c16a86f30d81115e37e918c86a7167c43b86c710821d84a3f83532c4e452468295510bed10963638865229230ac8c483530de6216c31f872a87f3039c9ce43f386aa11ca1f8cf2b24ba3e321f3c5b7270e45aa199c87706650f560798e7487930ca414296d90d0654a431f8c9a87873d046ef8eea877f0cdc1d18285077d08fe39b8385105a144c14283292d7a0884117823f273250fa1dfc385232e1b121dec0f31e190eee513859f0efa04ec1f6865e876f03c478643af87da11d21b9c5bf02e6111c07991850b0d0d764859146869f16f407a95d4869322a42fb40af918202ba192c6cd0c650c86111871925c257ca186c36505125512180c8770d690b564328c5309d505be8a4886505aa05bc3e086b685a70de496b42c181de0062157c3952d3d0aa641f9584853b23849ea429187262d8c942428d8f9e456213ec229266d09be51a8267829a28fa132c79f15a9092e1bf8a38834b1b9c0d2424186fa28f211dd0332601083e1ca8cbf26010556192898082a31e5c56740418dce43b2017d149055e08ec6c2401b8036292c020820f05d629140c78a351112064412093d11bea294c2978a3b139e291ca0388e913960544017814502aa290a0a8ca3f07422924124814d02a2) (ReplayFast.packedGroup 6 0xa3a099caf929b62b2203dc14f10f640c40b2807b05e20efa03dc4e71016147c4b9861f1ff629a4a5a8a6e80270fa40078a3b01120a1c1d18285065204cc009895510fe01ec16a83af02fb25cc75c8a52827f0b541d7407b94d629b412b8a6e8027170c009888b12a9004e1948285070213e42e1807b0efa4eac69882c50c364c7409f80130db226842fa87c6827f0ca414283a3048901ee27c81c5146a0e742d18de90b06034403d812792e6202c523407b905a0ca414283a3070213e47ff817d028e34b48e08647207a486c3e38d31058a57942fa940b039a04fc94391e1024e01ec42241c58b8e294c4e78ffd149904ce1f48df5050e0fa400785a309f228ec04487b3046228d416a81c5026607562e68c7302ae4884580413382660e7419483810b4625cc4bc8fff115e05f40a38d2d2e7629445278a4d148a582c354849504964bec51b81d509a5071600783e9050e1ecc16a81c520ca0eba16ac58d14a1071651d800f011228d41ce93dd01a216f43c54133873a0ca4142838109f237a45d98edb276a051c0688d2d2382563c099940b038a47843a582c503660ba49f14231846225cc7ff8a3528ae273a118c5a309f20b5426d823085ab17342ad858d0c290a1e1f4800f147602241cc82d5050e0e74476858d147e536c0a68b4b16550a1e5358a5b14da29bc1cb828685ab023427c85c31aee0b52273c4e714c502360468a348c3f0e742d185cd1db625cc0a68ffb15a652d456c4615964a12844f544db82ae128426d45c794d229ac4e88a6f0942149c7b894b487330fa400780890c2a003c0448a35147e4f540a68fff12e608c41d7855d0b1a171c1cc8b288c2b13e40b585c310d218542a98de904de3b42245cbab046231cc48e43af98e6293a118c5a325c6173c2c68b288407166c22380ef01d245ac1d7801883ff20bc2de848a80270ca4142859b070220b49d5877d0ef257a434e86bb1a620b140ff8d2d227e004c1188737116d07fe1d1838103aa080c0eb85f71cca50240ca81ff27de047230ac86912f508ae2c48a46826304c4a4b83010f9205be56394db15d104c62e18ae502de2b7c098822b15d22b742c5846082df16244c48461158e05bc57441df961e2c2c0ef8a92811b294c526808d147d14be56594db1609139e56694db16211376060938e801f003c52444a7a00613721a9d00306a506fe33680df8d861cd2007c5930bf6002c1f481bf14760e74007836f01be14742e883372a3a2214b3593550b41037e0059063176616dc2d385cd12e651ec529400f80160e0441783a904f621cc2dc91732aae037c00786c323161cd430984e7094e14ba0dfca3b037e185230ec49b148506fe1ce800b037e14742d3926d01a205fc47489cb210e294a30ac6150b1a002c0df836f0b06034472386e11a22294a30ac00b037e0dbc1ce85a70c2a17440a78b25165a4d844e587fd24d9174628e800b0b4e1744a6e4615801618542c1c39d0b4e05fc9da88e90b12272c5da9361175d06fe005839d0b4e09ec2c1861d0a3a49b4a8c80d10dc205fc4738909228e06fc06096430f72540230ec00b0b6e209c2c18bb3276a1856068926c8bf7022473c45d19cba49b22e4c9170bed168639887330cc24ea22c9c08914690ab652b8a6d14c60ab45374583905e3c820ecc223134a194a06fc3870fea4b9406080df03b115861c48c2a8a5b16345dd4513977a45d45b340418d560dfc020423b84762ee21b7c2bd06de3c82288c589175d1336613954a895b0de42c696f8848f30ac1154091899a091c048442587520fc64378ce880fb01f408e43e981124aa21eac59b07be12ccad593912a4a1dac9d485d0874f26b43f742d1870658920a7c59f029d02260448a3a855b0dfc1d342878b1a118212bc5270f2a327a0f7c21d00c2133a0dbc21719f25ad2044c089147906d60da8b92826321944bd40898262109404441b5972e2d845c78b910ca641244054089939e02243fa96e7000e0ab41da8173036e1a64ab98d1d036a1edc099874b038a04ecaa48da2838b168c6f48bb30b9a25d44ae8a4f2046291a0dbd4391ab6001c0db81c503de571c52888690a2107be2e0882714a107166ad81b70fea168c2c681c52b8e173c4bc88af149e293452286a925f61c8451b864b066a4f7a0e2c82f0b8205cc12b9089095a356c2e181b70b1a1fd42d18007076a293c51f823b18e61e640e28973079e2584a778507146e051c0d581ee84af1fd42d1858d0b8606dc0038de90b9a25dc456897312c2154c5278a3f148e1e643a79665198e0b4479241b78b820ed419b95ad10de30ec98b8775290a06dc04e8de3146d07be10a83e91b4507160e283810b8205cc0678d8529221c14a0187cd21c21cf444c85531e723fbc7f683d503ea07bc71785131e3107162e083b5066e195cad6886f187647543d6931729ee52cc49194632db60a1c47c91048113273cb7382ad011221a46ad856114a2092c0e2800b2b8e29242d18a4d2b82582c54841c582e6293c0e282bd1492149c2c141c5949e38242c7409f83665c2a044c2ad2dce356c2b083810b8220bc0b980cf1b0a1bfc2c98329066a027c0058cd5104e273c6c2878d1096095c0e280890a5a163a0e2cc1918c607141f84593855a5b9c1c083b507a1163e5288583947205ec526456187020ed419b886f07a114de28e95a92341))) (q (ReplayFast.packedGroup 6 0x244448414f99be432c0de82ca81fb3d347bb88a31ef100de02c8293001e170c01b832d050a05cc1d8819b07021e946488d312bca578207bc51f0a4a2bb201bc03700b20a4c00785c303364a3c0a7809d88b2163c4e740378526003c0818059013a00dc3fd87f30526003c52485c30336053c19b83810fea0ec4ab4816102b603dc07e94bb22f903f6149800f076201640d980fd230d00de149800f020601642e18293001e29240cd814f066e0e04a8e87f5076255a40b0815b006e03dc0f788210cd219d412241ef829e0cdc403819d099e074c4fd851481ef436c17480f706ca06743ad84771af208a4161403794920a4c00783b12ad2056c0b080590b86066c19b83811012204c07b81ef03a60d4c045803729710d4e5248293001e0ec402c85c303360cdca8e93cd048b17dc07ec9a713f503de86d82e906ca579204ec0590b860a4c0078a4903360cdc1c083b102e6151c04e867f06a603dc07e8245010a50c4a1287dd0f4a1fccabe918686a749b4524422fa0f2504204eca4900b2151c2e18293001e066c19b83810b761fd41d8822f0fe61fec04e8103076255a40b0815b05d20f8c21e422f8206151c3ee951d076255a40b090db05d20d9411783e309ca559421e426589f21f2c0c2826484bf294c12f8a4084cb170c2a98de91fe106168918265165505b60c2816c85d3507486d42db9d9214147dd405980b20ace14993a7001d0a1e154942080b30a4c007810300b1095e223828680b30a4c0078059236d05b6195961480b30a4c007816d20ae05b41f4897b0526003c12b80590b8608c40cd82db05d23dec2d184f90a4e135cb7b82b285d3095c27c8293001e01640c287cb2e120ec409593f519be05cc2e18557010e459411383872716405ca348273220615fc2b881d10efe0f9484884f485b70fa4149800f00b2170c0b682310336166c6b58372837319ac33b85f6830b073c6cc815f0656056411681b10031016602c8293001e170c71e8293001e46dc149800f076206140dc835506ae0fa4139827920de01a432290db25621c0c29086070bee1354662915d16910ace5948b232c162c020dcc05906a605b4174818505b60a141f48293001e0ec4b5e84db05660bcc13b8273045a569409d85210c0e0b2c0dc84628a431dfc3b595ae89b705cc1d882850f4a35ac1b8822d2b4a122eaf284d529f10fa60b6825709f2521a16dc25709f20a4c00783b1068204ac16d83e9044e56821f4c25709f24fd466f8293001e0ec4b8c831d01c90b6e1d8812b02e6170c2a98de905b636ec80b435385d20a4c1db800e85d30164b7342db86820b12048c82d01210a1e0b9958a80b30a4c007810302da0a4c007818b12aa095c1438059091625d498884f9019646dca63949506a50166149800f076205b41c083d102e60b6c11380590da25024aa242db82da0a4c007818b12aa095c8db84f9298e4fd466f80c5292a273a143c16d04ae13e42e194ac82db0ba414385c3075e095c27c8293001e0b6c44a88931c7a0e241d8817319d6109465a87a506e20fa4193832b09b64404165816d29aa502c034941b043248649d544db86560fa40d982010db209dc98392330e0e4f942b6895a864f0e2434a967685b70a4c0078103050e0a4c00782e9066a062c1df838104ae13e41938ceb084a260c16d937a877f2544ae389e0864f170c19a8381076246dc1df812b064e170c29042e98526003c0818293001e0ba467584d3930641bc9bd442586ca0a143ec42e98b86224c1e785c31116224c149800f002a0ba43de8365050a3932174c293001e062c17443e98ef61da49cc93e52b650a1e149800f0b860a1caeb8892836306c4af19514850f0a4c00791b70302062c14343af905e20b444542878526003c8db8287066a0a4c007838104ae13e41d885c3077e04ac1d795d7064f027c1d8817311161f2c416877d06e20b1c303813919a23c7c0b6832703a648d4a0d43bf866a0e041428ba7039e366413b822d1e0a45c21d7c25709f20a4c0078287066a00541c083b119be4fd486580c50256575c163919f0b86524c445432783a619ac10e4287879e0c9c1c08293001e0ec42e18015050e33ac44587bd27561de418642878526003c00a8327070205cc2e18287050a1ef44458de7197a5c449f3428784ae13e4149800f002a0e04193831d02da01a400a83b10b8609cc1b287bd050d0e6600a838107620b12193c3cf0526003c174d1b704ae0a4c007801509f237a42e1855307020ec4162828507924cd4af384e50eb63cfca6189d2858b337caf3812b86ca04aa122c33507020c9c1224257839a095c5244287abae222a12bc293001e040c7cb424581fa03dc1d88173043e087413481b1144d08c61c08562839b002c52441c581e20ec40b98227070e4e2c06094090ebd06764d395c482231e2c2bb811108ea046c4d3843b0c1e1b5a048c59f06e501ee1168e70802712cc584400f87d2003c2d180890b86004c19b842500f62214048895505aa067440585cd09ce14742928777104a19e40998a5e833b25cc7ff8a3502cb4f5451f408d8bde17ac3e8407b811228ec00783e90026109419b84f900f602341d1828505aa05946e88a35263a1ed43d5817d14a229342d185cd0a4a0a141c083370eee0b140ce922114a648a44808c67148a290c4998a3882cb0b545268a5308b2) (q (ReplayFast.packedGroup 6 0x19e14283cf074a0e04052813900ce46f40b6870109165732052c22d01ce112c05c80a48257016405e80370526003c2e1819707020e941e7815b069e04aa040c3f909b245ac00c83ed02760204b8d412b875e222c3e5877902565c240d987bc82730ebc44593ab0efa1a7439b812b2bca0b1c1b88139045a0064076926c82574eac34e87370ef20d9418680e701da045c1dd40bd80b20a4c007834f02b6016401b8293001e170c449888b07020e941e7859f01ea02f40d596bd183e073c0f088d5243606c48659322817b03d4095859f0f9602f40d985f30bea066a0d9c4632b5e074c1a440bd817a121c13595af132250220d5c285070257a43b4819d0f8e07746968e632bcd067614283810e59066e9cc828912b608dc163416d8e0e1efcaa7415b80b20a4c007814f81ea49b2095c5eb0bda0c92089ce210a0a38e205ec27704e61c243818365050d02762db84472cf101662e18195006f016404e8293001e00dc1d88173070e089ca048c65022603c49c5875f017a02dc0958227076209cc3bb814f25da0744a12414f82e63194988412b86723932089d28f2dcd0276159809c81cb293424a8a44813b053c149800f00b2027400580f101ca1094675905720d2260c9bd835713461ffa072c14f0526003c02c809d006e002c0788777076246dc2df8113065a0ce47268cdf27ea0334072811d027235ecb77854d288d044e149800f236e00dc04e814f001601640c580f10eee0ec40b985c30226056c0b6812b0336224467294791485066e416819c82b71ddc1d8815b1122209440f82c320de09ca0adc82d02b5044e149800f236e053c02c809d031600dc00580f10eee0ec40b985c30a9a00040cd816d0256044c0cec389064e0dc20cdc03700b215340008293001e46dc0a7809d0316002c07885c302b6044e44886db149a291408984951fcd056e3bb83b1071225ec9d582a90e8204aa0a7c293001e016404e80370b3605cc2df889906e60ba42bf80010a9a549207ec8171401027604e80fd077e1b6c0658a45149a279c0898e6681fb0a4c00780e182063c3204ec03700b2170c818819a806f0a4c007809d0f1200da046c1ab153900de149800f013a01641d88173006e089c1c38c652716502472695af0eea11ca01bc293001e02740788037001601641d885c3011a4b2c1398645236e062c38180e1067205b49fa8cdf019a432ca4495af0eca0b24455811c81c341a48db83b104e63934958906f050a32440d983891122207440f85512aca4614625408d8526003c04e80f1006e002c02c83b102e60d941ab836d236e023419c816d1a76337c86594892a2a0b1c0de876508c9023604e818b0526003c8db822d06ae0d940788107006e002c02c817904b2170c269815b03660cb466f814f019a432c2fc85eb011a5bbc95892a31e364d5c07e8891103615442028f6f1f163a3c07088c91196412c4a0819d252e3edc6348fa6833b3ab46348ea481fb0a4c00791b7001601641968cdf219603c408387d302f2096441a8d65102e0474a6a8d7b023e10140ce81df03de03f473f8e891d163a0c316862683df038446488cd133a26343ac85e50e723e0c73e8f7e83bf3a3407088c911a603f474e921f1ea5067674280e11192412c4ce8f6d0bc61d642658a210e7219247d7415b8526003c04e80f1236e134c0c58357006e002c02c83b10b861dc40ce8891058a20440ad8f7a83572c14a2e8b2c813b0164149800f013a3074b73409d80b2077c19c803700160a4c00783b102e6040c8db809d044e0e1c63281ab204a4fd409591dc813b170c0cd803703be002c02c8293001e08c443d809d1491077e159805903be0cdcb7341df8526003c081803700160164149800f0b86077c0b991b703de3194ad280cb169107be8db83990335077e01b800b00b20a4c00785c3076205cc8db8cdf18ca0a140ce95e50702066a0cec771033a27ec64840378526003ca378036838b104c7e241bd8eca0afc117407b8ada4c5201bc293001e00dc82b8293001e170c1d88059006e01ec1db832d03dd06d67f98fcf0a0a3b4a03dc293001e170c02c807b066e0edc0cd41619f020bfc703415b82b6292203dc0370526003c2e181bd046201ec0e2819a82b7170c7da82610a3e0e540ef407b8526003c01b81bd046201642e1819b00f619fc334815b0aa206d440f87d102c2085c10295e10591085e14480f1076209cc1ab91b721960b1a0b0c293001e03c40b041b580b219d41498353001d058605f838c82b7016433a8293001e5474174407b837a0a4c00785c3006e08c40cd80f100b2130c5d983b102e6091403d815b104a207428e878d036a33ec529415b848a130c3ba8765033a056c0e98f1f0fa217dc4118551010e074441985fd043e02e415f8a2682b7087410b811b010e5b3203dc0f1076255a40b0815b215645ac03d424581021a6a0dec293001e170c0de81c5002a066a0dec059006e0a4c007824507ca06f48db42c386ca0d5c16141bd837a0fa466f90cb05950fa607883b102c2056c8b5807b2156436c1b283572bc906f6412881d0a1e023466f81bc87cb0a4c007824500b21dd41a9c76505d356bc50842cb9e360b22161d6d928550916149800f076200dc2e181ef83360e041e841bda19635b201bc293001e575c01b41b3abca579a07ec0fd1d2d00de01b818b0b86) (ReplayFast.packedGroup 6 0x1cdc23640798ab61734250851080cf13442364037926a1914a7640158b12202c25792548027004c149800f006e170c00a8309032d016658b81511635011e0a694db0a7e310a00ac08100260a4c0078059070e089c94783a5002a011c97293290f0a002c0e687cb030a0f3c1328dc92e1215ac1588c052a89011e00980590526003c995801300b20a4c0078067251e00dc2e1888b008e002c0b587cb039a06141378ed680cf00541d28387044e20b41e64047870e089c1d28015032a030446f93848027004c149800f1b7e294c00980b9008e019c3a880a5039a0374292851d006e28d40b8832d050a0a4c00783ab1756002c5f4882b1d7205f44d985cf14a2092c41e80790cf21f8c3c6916123ae13ec4e5856908a6291206ec0b90026011c0338751175603ac52940a58026011c03387510526003c60e80b9001600dc076851d01ca149406e892101ce02940998127153a2b6414e897c824f004c33c8293001e00b4a6d849706c6276a06ec0dd14de542c52d40e58016299457d8b1b1632039457040ed8172004c02380670ea22eac005803717d203ac2e68a6f163636d456c406780ce03b4088c527149d03b605c81cc80cf02e4005803717d2019c5d585cd12e625d47fd900301ba293c0e680bd999e294a023c0130526003c6df80b900261d5c00580370526003c0238c1d017a29bc5748b1b01da2c441c984ad1db62cb40a6830115b1039654a81e3159d02f601b80b900161d5c02380eb017a0a4c00780e507560a141968eb9024e0732072c00b01ca2922075c0b9001600dc5f485cd12e63fec149800f039a28d4a6d83a11db6475c0a3878d08fe28fa023c0b9001637a4149800f04b200dc009870f008e019e05c800b006e004c38f8067039a28d41a880eb0726293c2308a5281db098458d40e58a3e139a05eca630a3e299205cc0130172170c01b8293001e30740cb409782e217344b98fff07424b6c85c905f2bba1a3c317879b0a0617a44a98097123502e652780b90a4e292400980b90a6202f428e83d5148502f60098293001e36fc05c80372dba37a405e94dc8173170c01b819700260a4c00780b90262169c2e180e502220e04aab8873062234943c680ed0c960b5452783a70b9903b643984988173170c01b81970262170c00980e5022202e407689210b1a04e45c340ed8b86044409d8b291656163407640b985aa0ca4149800f0b4e173405c89728277170c08882d5027328fc9cb8a52826300dc51a41118712418c12340e580261c3c01b8293001e096407281391b7e011e5d9811117d2173409889750742400c96d90b90c5e011c0e0837f053e20ec35186030dd504e60098293001e36fc0728bb3006e0a4c00781110b4e17344ba9003026204e42758bb30b4e17344b983a116da309449783112d2e28fa09cc0e5006e04442d38131176603b2098cb2b165a2a744598b1081db0a4c076800e82230ab453540ed8b4e17344b98ffb1ffe0e9483a8b4704d609a472340eb806e2974570813107422ba2072c01320c6020205ec3a10ba102361b7852c8027293401b80e50222004c07580bd0b4602342e1824b2c162a441488adc81d702f42d18bab164a29b454d8ae716060ddc1c98495217902365308a6d127a295a009ca4d006e04440728293001e004c075800b17d228d4076808d092a2c12095c4e72e462012088c0370b86065c5268293001e00dc00980eb02b628d452980ed81da092c51c8293001e0e9432986ab1366400c14f8fff1ff648a4aee91d70a02569c56740ed81ca2942075c3a507e1039e005852f15f50396149800f006e004c9548389066e0e9443d83d0814b05bc5704081806e4aa2009c0370b86065c0408013175600dc05e809f12ea03942d1900301ba25cc7fd8a4d149e333c0468fff27aa039c36d800b0526003c1c083290f5e06741e480a510ae44b2073cacb151625f456b40dd81ba298205ec00b14ca2bec58a8a9513262c6204fc5a300160752040c03725520a4c00783a500260e24005803701020a14194924717d2016438f80bd0b9a37a407a93ab0f7a269c04f86d8817b25cc51a80b9ad2e294a040c081006e004c0058293001e25ec6f4905700cf1c7c0058be900ce1732040c013001600dc4348be90e3e019c2e6815724422bec2978a6080cf25cc7ff8ffb146a07340c293d523ae2e2a009c067006e0a4c00785c30102166c0cb823101721a2405e851d23425bcc00984b32e0a058478e9208817b019c2e180b9017a155c7bd40bd8526003c02c80810172000407540b980b2020401b8293001e019c2e18197074a25ec255811707be166c08840a587560e0419483d08103056ca43806780b202f42e183af006e0a4c0078197074a0f3c095828500ce029444580b90efa1ef428e853703c206a425a92450101029614283cf074a0e0405281cf03c2235463c809f05fa032607690c0814b0a141d28381014a0c740ce88570f761f04ade916b000a006426a94108173170c149800f00b202f401b81970256019c14283cf074a0e044458be927561df43bc87bd0d3a4c8c16681cf03c223540649269043a09dc3c68ce1028e17f437080a7017251dc073855d177a2dbc28390b312c60d14480823e81cf173476d8975068a240411f8b6e81732fa459e80b90aba141c5a08b4512ca271c4b840b98b9a25cc7fd884d1689))))) (q (q (q (ReplayFast.packedGroup 6 0x666a378194831355b4353417da24a3ad20b2c48f1465057e18a92ee81bf19c406f4159823200220a8c59f105a588c22381b107cd04fe1b98196826728ec1cb800f0b262af40a6851f099904ae1aa973c816f00340f34091816e004c09580b70112004c0488ac300da2afc017834f24562b12095c18b156d02de07880b7005e062407bc161148d03c60c58a41016e00bc1db837d00da168c04b8a52816f02dc075c199005d039e06086d3071640ba05bc18b00da168c017809115ce2c94596885925ae0edc5584091812200ba04bca4d25ae28ea036c0bd00da37d407580f114a600bc009806d20c62d3c5278885016e0df42288a39012e04e44d980e681e328d40c5806c81d700bc036906314a102f60098a3c80db004c0368a3c816f1b2c74084a8812f163441485a3012d01b62e18197005e51bc017806d016e21ac0df8c58816f00bc03681d110b213e40ac81ef005e074416a80b7027d01b60368013005e03c405e80eb15ce058418d8ade81d7004c03680f1017a0dd451d839105aa168c51c8719124e03ac85d40bd805e13e42e186c70b3e3d3c43b80bd0282210439a8e810aa203dc6ef880f1d56383c7cf40f1802600bc27c84a92c7219ec16a885913361b840788aa315d20e7c96d852527fe137456d40f194760e4452982d525b6299c4e280eba006039e017855f14a102f63638877218901b6520804794a634d4527402f8016292452280470026027c01785a700da2b0c55f82412c1501b60238023013e01b401785a7017a21bc07385a7164a4884a1a89731b622b5a05ec02f0b4e011c05e9375169e2c8a05ec09f14a1011e0118df500d9008e0e68013013e06a4036802f0b4e008c05e83a501d62aec5628abf008e0e842309221156a2b044b983312bfd03ae011809f005e29142d38a5101cf4dd452640bd80fa008e1b18013013e06a401780bd158a0e842308023158102f604f802f017a294c011c06d110a004c04f81a9005e169c07580e716060e8c9e8922306620904548835502a23ae457589b3004503ae036809f005e03ac1d193d124460cc41aa8eb9136629444be8a3881d700bca6d8a3e817b06a40058159073a02f42308a4e817b2cb45a78b2a813f002c52480f1005e027c5268a450b4e04ac910409f813e376c05e409f80162924075871f01e200bc04f812b92e63ffc0b240eb8016292452280f100da02f438f809f12f222bc43483852c4a293424a8a4f146e537c81440bd80da00bc00580bd2062591c0d98a4902f203aa05ec06d025603c401785a7001602f40e98b1b162a2c5c2c583a1244212544b989790cba3adc7ff8ffb115e2a543cb8b4708862b3c0e78a7e817b02f4017412b80fa03c60368df500da21fc017800b14921c7c1c28179017a591407840bd8e3e293c63989731ff602f2078d03101d7099c09540a582c22c2a036d2ab005f28d40c585c3032e004c01780a5147a29040058a4900da168c1ba871f148a28e4526849526ea467485e8dd314a2293c1c78a532c3a28fa036d38b0dc203c41d881730e3e002c5228a49149a168c9ba849514a2459c0368ceb14a50296017859314820dd438f800b148a292451d8a4d0b46218203eca451476294c1558a4c805f004c0178a3d01e201f437d827119d635d45208147038631d451f407da95e03c41d8807d1482115c73a81c3028e31d40098a4504be28e45298a51147e1cbc359839502864c6203ed4af148203c41d8801308ae1bf44828e7503861a341ab814718ea115c51c8a3f089e0bcc51b9345026500be2c9802f00fa290451d8a451472188c528407d805e587c51d8a4100fa0dd438f8013001629145248a3914a605f407580a5149e28fc0cf8333146d01f638f8a391ba6294a017c00b005e01f4a4f8159149221640af81ef95ce2d3c572415f8e3e05f4527415995562ac45a78aae816f25fc458817d0af6293c1368a3e80fb00bc00582171492290405b80f314a607bc0768a3f075a39d40af8159264e01f210bc00b149228ec520871f0b46173c4bf88b110b2425a017c01300160e2c364872504a60cf43068a490e4a002c017838b0d92094c3e581851e8908165289191149d01b6113879100d907be1128a4483c716f4060859b213202e46f886bf040634148f78705009e12441b3960482fb0e440be41e1816e0b02072c79f01c9005628f801483bf41f417640b38b7e02ca0eac3bf0035074e0058afa83a3158412a41c18bde0a32017c865005d06f62f9895a8173166c05c41b38eae006a0d8c0ef24d900ae0ba802a835705cc68941a99756006a007c293001d02de05b827c834716f4b0440b58b2248b2059c173200d000e05a80030165054e6608ef081a71b846ac40ab85360a642e540539ff63ffc250944d1dba1784aee905f199e1e3c3c986e300a6034c0a988d9113624e405581a2833b1ab424a82fa826b1d4c258813525e9066e1d093b50a0242720abc37b033e055a0adc5a502b505f62d18527198505be191947282db129c3aa416199ea202a0adc3951849055e18a82a082a320ac29280968277112c23a40e381c6503a09ccfff1ff63c4caee4133863e362a052c0a508ba0c82098d5bf1b09049e7658fdd09fe3f02076d1d1078a15ea075c313055d039696c91d081bb0dfc4cb40b982ea12dc0ff4097853e1ac404b40a58e324b8418c40818d3a) (q (ReplayFast.packedGroup 6 0x273c018859d0006293c52684a10ab625cc4bc89771ff622bc456807714925a2c73c407789420e140018c2d12e2022451a86e1146e073c081827680a70254520403d80a60652015c02b006200f4523405382e60eac113838320860dc406180bb051650c40ed8018807b1e74528402b805600c42d2803d00a61fd405983751492026c5e99659125a273c370894f00ee01e2059c22b005600c401e80530fea167c057c5a50b9a25d44868003147e290451c9397070a293c43d962b108a28dc3a5815680a7014c0768a3e80a7169402980ab92e602967fd91d1147d014e4058b8f13e6418c03c403d845600f4018802b139e5b9c83187f5148e28e45248a4d00a6591c52740538b4a17344bb88ad12ea257448089731ff6000c3a9813500a61fc451a8637146d02561ca8375000633ec0ad92db0f1a0c440a186e11b2d00f6b73822b005613e401e838520c600c42cf882d0006170c4e780a510f602541988195108a1ed40ee82570615029652385a50b9a25dc4568975120225cc7fd84f9149a293c0248a39094211844b887530fda1fa41bd834d0e2202ac11c403d800600542e18227267240ac9c9965d1b32486c19788d126ed00ae015800b149203dc528402b8eae00c42d285cd12fe22c4015839506ea0f02015c0310eae16942e689731ff607348e88a3f0eae00c42d285cd039a02944b98ffb0016170c0158a41070a21fc91196250aa628dc9648f19033e28e2015c0030756089c015820d10a21e9c5fd8b95007a034c4b840a58eae00c42d285cd12e63fec8e88a3f1482591c3ab80310b4a17344ba8901149a02945278a45147211841bd834d047a273a052c00b1cf2000c2b281aa813f2434ae482a32b55025e005858d00060e846178d2e81131e540b7407d924a24b409c96c68083166c0aa800f23dd008e2d2839517a1000e0018a3a801f484c9eb83ed001d000e03e8023011240c416a800302e6025c020809f110a16fc018839f14a20294522889902aa1682052c5a5092e15cc75b8a3927a20922044c09f00fa025c0018023006216940448a47014a292400581df20c6290c528849d05f102962c484f902c2147c5288bd52c8e092204fc07d012e008c018809f20620b549308a4c80fb025c0118031073e000c044817300fa02940208a49149e06c423090630e3d02960838a47149e162470484610f3a4b6c3fa8a4914a21b8403b800a80fb000c0188097013e05cc00a8a4d149e01f495b84a1057a272c6148a48813f29341159260812f008c001818b139d008e2e1949d00620e7c2d28003011205cc00a809f06fa008c4e780f114221b8453389c520061d5405280970636291a052cae1057a2b7a04fc0310b4a000c04480150b86008c04f837525ae273c0788a110dc2596418980af162a359c569409f811200544ee80f101e649b45704023802a008c4e7400f800202ca001ca35147600c404f8e79001e00bc001806d017a029406cc36f149102f60078a3c814b163405e40038b1a00bc51e80a500062934524925705721872001c02f08a2041c0018a4c814b163405280bd948e05b452440a5805e114408380030149027e73c809f005e01b4057ca5102a2292204fc0311cf200bc04f80af017a0dbc5dd40bd8b4e39e4007882d005e3c84017845f088e00545db8b7f0a262d9c95b86e717220dec4e289c9206224044578bb925ce2e7406d90c8815f536c27c809f10560e740b8800f005e005451e8a4d14a228fc95b86e708be27144e489cd28ea28e4b3d89091162051c111827f1aa6098c38c80d10386290481883a3061e40f4243409f813e00bc5268a5114924adc22f926d139228e406889091aa5027e1ce8a4d148e1b9c2c4855880ef55b47234041857a002a018c01514a5000e2c6816106fa20ac1ce85a702e2460c373804124ae0a3c4e289c713963feca3a90ed0936140427f84fb2006052c0a4819b0d4a1a7c38b856910760364222891b0e9a22fc46288a5126e17a400183d70c76096c0e3889f00ee0a5c14a8030802b027c07580152dcd027e9548015802a027c1a7802e813f02f400a95df002a583c73c801503622924aeb800a802b02bc09985fb002a02bc0ae85c1189a3fdc3ab93650dc237d413d86ed148a29345248a471472168c28f819c802b02bc0ae85c1189a3fdc3ab809f26ca1b844348df50b86002c0ea8a45149a293c5248a470aa637a42d184af0ea600546db8db908aa3d6a0aec0af1cf204ce7b4802e81bb111c44c8f011265036e9eb80a7268502be06e818b015e001c52480dd0112170416a80db139e1284099886f296e30ecad6878d1476168c2e78973121e28dc0af8a3e8267128416a8a490b46081404440dd9476294400780af01ba21bc13d82f11cf22924017800f02ba2ad40f1813282bb00bc0b081e3148d037616a80dd0fea00bc06088df147a293c9b589b3137a3ffc4a78a35005e169c2e6817f02ba37a20bfc82f19aa292206ec1a9147902be51d80af031628e4057808914a2036c009824110520b5432982231366273c2508d2101ba159c2d186e1259a2924aa787c3147d036e6fa8a4c815f37d451a8a3b002628f40098a51048228e4414839d0b4e05c41118a4d1872582c355865303b212244d989bb11c62464481817f050608e406c80db0342225c05741b194a206a65a78a4e815b28dc52280ad21dd) (ReplayFast.packedGroup 6 0x10c41787cf0bee508c09881c10e7e06f4946402382960bcc03480e50b72010c0f2820103d20ecc0a88293105e428c8b7906b02ce005c0ba811f025a516c066873b04d2217c8548a2707120ad40c98197010610fc083811716ca176c5798587011a1b6c236869308a21f3c2fc8083004602547788e9511863d2a04ac1431c7e069c04a88ee811b44b4a60814301da023409f40cd905e0ecca2d8175002e065c4178193023a005406641518b720bcc1d4833527f6010c958414b81ca052c2dc82f307524fec4178069079e0f2c9b7885d0e7609acb5096b106e245bc9d6414b81ca0bcc19e814b0ade004a0a5c5b900d2059c096847b1352065a072c14b2146054421f80e52146054421f814b05e6051c0ad801302d6335c0e18a49031e2e0c5d083110f320b945c6891112524064ad1415d86f219520add0a302a210fc0a582f302d600b49d2943882af37e42cb801a81cb0bcc0e1814706222bbc56480e515f10546179820729aa05acafa814f831a004a0a5d0a305e6101404182071af5052643e8c8481ef16b432a40f18f963e32076ce990e2e3a6a041c08301e203b407b8e18828748e477a413f9efa1c547c3413daa2228ac0b440158b2e111c00a41398322004a09bc1e90d5d04d60098d71003504ce361966c822316c42a28030820b041479881ed1e2104160fd81f51dbd03de07884111c5903ce778889d2d3637ca078c08301da109c2078e1a81db10ac21481c481d721b498b40838106388c21684171f79039e209807c80970e1c02540e38246455455b40db90ea431a06ccf852d563e02023c543008d034e2cb9481253503262cb9212817b0e7406b835d28ad02e60ba80c92476003405740b38e6e124c5408d4d0e2e3552057c0051cca02b61b583590e6e1a749e140aba0c6006a052c38328f9027e05c82031a4d026e30987b0812f030423b92792809025648f807c812310cc873408d899204da001c0030c010226001810480fb000c2524079800614d203bc0030a7101d6001853280db000c589406b80062d52029c0030945011e2d68e6c80871efca45403d8c1e49fa018c59910f2177a00dc003003500be3659640805b000c5cf402b81824a6a012c3df27e220fc27640239efa3ddc7a98e0506963d7a00ac5b10b0d004e0018a4a8017101403a4007877a0592001c013147a001c012800b002a2944017851d0006008c521852501b1008e1be858d005e21547718a371376240c9eb84ab0d3a029c060946b1471000e0178003029e011a005c00b006216940158025000e29441be89cf00461fd4524802d20fa00042c685a50a3a290c295849d148e173c04b859b096625d451a900302e616ec41d8dcd0e961124278952e805b28e46908a4c80470df40018023149a157c4d9813928de28d2011c37d0b1a169469084a1004601ac51c85cf148225cc01e80a4801700c40158025000e14740058a490a4a002c52485a5139e29445228a430ae6125c6799375147225cc5268ffb0cf247440168a3f27a22902015c007149e04440e68a49078e14c40214025800600941d28385005600bc073805310f6465c9648a372d2a28e2029c02b000e00561e38111002900ae0018025070a00ac43d962b2062001c22c81cd21621fd434e8a37046628e2023c459149100ae003802b02221fd40e68a3906f6044411d8031078e28fc5278281259e0c5c29889c5013e290a015c02b004a0e1441680070a3a0f1c2ce81cd0ef208ec2598e7902e6058c2dd8587232a1124aca40438572290a015c111000d0096b73802f0b3e20b42e1813e802b036401740078056001c0128007002a00ac01880430b4a014c1cd8a51008e2902029c5a517122e041ca8047813619ca021c02f0b3e20b41b98a3480570054018802b0742169c0018a3f05aa29442e692db276a0df44b9892f0dc2034416c8a4104424b52015c00700620054017859f0006039c51f8a3906f600ac52080af074a16241708a472062293a015d4db1492000c01780e714720dec2d3892f0086100c5234015800e00ac0128003000e00ac00a80310b4a00bc023805306625a5c4b985cd011a2eca029c031002a01e2023c0030b4a06c4198969712e60b542e6402b802a00c416a8052802b001c01780310056291c00a80d880870dbc0174015800600bc0738a390b3e01b40488a4d146a0054520838520624dc45279345146e193c191819f2d2a0f3c1e14015812228d41d0806d149a000c01780e71472005402395930ede249403e8ffb093603d49af8a430dc20f7c2a680e2805700c42d28007005e000c2c48403012a25dc52088ad20c6591c5268a4f0ea61fc451b93710049001e01885a50056001c528858d06fa17344ba900310761d2c03b8a49039a12cc2cd80790a8255c4a078043027a05d415e40798b4a29442c6807880ef001c03b803114a216342d280ab0b9901deb73807701120df4018829f007a16944e780030b8628e42b9817b148a0664526403d8d3a000c2e193d1007a29143548a4c811301dc2c680310b4a01e62e689752006255c5274077800e294201ece770079001e015803100ee5b9c818859d139e001c1dc80af147e293c38f92cf20c6272c8058a4c800f000c1d285c3000e089c8cd85c5032901deb7383850056167400189cf00ee418c106887f019628e4b129345015901de01596e72062))) (q (ReplayFast.packedGroup 6 0x16e0048de503c63bcc02e805b0012379477880731a2a043c0868e491ce600fc04c8065003204b403bc01b00eb0054009405b801237947778ef100b6078c779801b01124ef42288efd116a22e445d900d123e411c0f380e700ee2524739405b803600246f281e31de6016c02ec1b11de1016e0f480351dea184c0048de503c63bcc1ef8eef00b63b640f88eeb00ba3bf440182f723fe0cfc08f90531df62c3426482291d2101760048de503c60224779405b9dde00246f281e31de641bc0f64035801237940f18ef302fe192c21f402380a23bba004c20100123bbc2198ef50c5605640f18ef300463bac3f381c6804700d4758820100123bbc2198ef50c56056477881e31de6008c00d8ed908a201740f281cb03ea3bfc4a18efb208e01dc3ed8efd05ee2dd201ac20100123bbc2198ef50c5600e40ac8ef103c63bcc02d8eb303ea3bfc4a18efb208e01dc03c87db09823bf449896c91dee1144014c7170005002603a8eef03c6080421b800903c63bcc31a86310c723bf477c8ed9041649dc77587e51df64aec77f400983c6080421b8eef00ea1f4c7768ef11de60024724802908b600d47588eb3127e251c82588fd039a07543028ef7254e231c00d40359dda3bc4724845b005208040f18ef300c2029c49f904b039a073c30484c71df63a4400d8035024a13a409d80188013078c1008eef1dda056477980a71286411c0048eb100f2130426391c31d21002677780a7128e23f44a190471dda056410081e31de607541028e9123f6077c2ff8009002616bc6494205898e01e20efc11b2a6907560f18201086e07a44da820b1dd6478c76c407582b208040f18ef31dde01d40e3c0a703aa250a053c159038e080203ac1e3040201d472484371dde18e476c820b23b2077ca52800880eb3bb410680a71ce6017c0f18ef3040205640148ef108b601d42638e9109ee07a47778437136a082c7758ed900ba18e40e5894711fa473494c8987059e09644d78eb080eb081403a40a79de2116c05381590402481c103420d82b23bc410081070232046c7398e4908b6081e777805700fa07120ead04700ed056627c815903a9081682081ce83fb1f4c0fe41d59dde08040f18ef309fa13fc77e8eb1040a07a4103830303ce3b6447d805d0c720752103c1e31de613fc75884f923ca0022102c1e31de613fc75884f9001257d4913420183c63bcc77781991de1056e31c815a83fb13e40f18ef303fa3bd477f87db0fc21f9c77e8efb1dd6493c76c8f05003611447788eef00ba07920fec01303c63bcc0fe8efd09fa3bba0fec1e31de607f475884ff1ddd07f631f81e31de606ac00d84f900e634540fe8efb0fca3bac17b87cd0e8600520fec63f09f2078c39e91b10c2217dc2d98cd708921f1493593f083eb18ac3f081f483cf0b3c18181e683f7383465d41f580ee285c0e541ef80ee259c86e81c483db022477e41e7a39a3b620f2d239000501f687c807c83c7004c2ee8efe83bf18c431c8ef90bce3b620c2ce311fc206747e54059830a01620eece63224a4a020edd567210107662a790d48293150c0a441d5928a07220e9c6131d25074648f805282a7054c7b98199195501f6202807c80f3101403c4077880a01da0e7c40507b1073620283da80eb101403a41cb880a10020e4c40507fd071e20283fa838b10141fe4053880a014a0e1c423148507063288a42837f108452141bd883e290a0d9c41d148506c62148a42835714a452141a98832290a0d3c4171485068620a8a42833b104c521419b8822290a0ccc40f1485065e2068a42832b102c521418b8812290a0c4c407148505fe2168a4282f710ac5214171884e290a0b7c64d1485003e2cd800e81bb16f406e41338b6e04ca073c10d01cd00ce08a8032807b1c8c01e411f823e004a048c6130121048e99d801281c7048c0718a7682db106c5214095812a004a0b4cf3d1e861c5c7a0416785de13fc27e8ec082cb07240e58259059e16c48d785de82c73aec17785011ec105861138383074a0dc20afc1750029057625e95ae82b70174879415786d2110452141518ec6289a0a5c63d090d051e0068011031a05a20a1c61921d1001e00389e4827f1b0c9d495272d0504c60fe93a8823f0e2443e947e810710fc0418a42822311b490840f781360fda076c43b0eba290a072c4d1279d03360b18dc4812b15140ab408da5d21b1c9dc887d1abe16642d881888087034c8a7403787da4e8a016c01b005a21dc363872b0cc219b401688771abe51fc3b083570b9100b643b802d1abe006a016c7610eda4d52011c043214610fc02190a3010600dc179806903ce00b4046814703860bcc072802300d200dc0f28af9005a0254564831114be5774472891105ca1e5c57a409593320c440888339067602545f28c5718ba16b40ae40958622025416f891311d2577452f4095868e0a045f080f718890236787801a806f0394323803680870bcc0348207211a039493b8dee8047039417980690b7202340218d07004502362dc8069287211ec09681668047428c21f90a301ca020c179814b00d216e402181e50046053c04681810402004c4c195f1076616e413c8ff910ae177c2cb830513bd02360728023030205cc0a582f300d216e402181e504020ecc417808d2bde0a9a046c3b3134e023430b96ef20d102360b983b30b72) (q (ReplayFast.packedGroup 6 0xfcba0400b80163d347b281bd1c0101ce2cd801a80db3d547b181971c0d01661da8059149a018e9d7801280b3004c528806d0036575c42580ad0e1e018c00b8a4f00e60164520407382e620bc00a870f0b820ed42a480e502de3c8c2ee8f8080db212c0568a4f02e6006caeb884b015a1c3c0318017031a292403681ab139e127c7b2406d9482006c223884b015a293c02c80dd27e2432451d94271471016602c83911475018eaeb801300c64af43fc81810a2e215c09a40638026111c24685dd0189016605a8a46802f004c00d85970b620164443847d273e0644039818f00c6006c02c88870b6211f42cb939f032201cc00880430d3a01b4a0f8a4d251a000425f801506b2009c6d7962b093e274a008c01700224d3a02cc0fb00e601645278a39031e292451a8191139e28ec06b80bd2a461b842338a5280e7006c0c78191011202ca02cc01b283e03ec0c7924114a6064405b80f101c6034452780731fb60162039c01b0202010c526801b00e64a949ae410194aa2a0ca918a7e81f721d4529801b0092416c84e80d1229d03c600d80130b2e063c0c880f1105a07cc4408f2903ba16c422392bd20f6137c07d924a81e3004c0c8818f0036165c22380fd12d6489c078812d01a607740af949910661b5a07ec0e3002503c600d80f100e644aa078c01b0b6203ec00a812d01e103ee2d8817501e3489c3c540ebad964ee2073c73d2cd1033e0818d0a818b16cc417859702e6111c2c380cf1b0a142432187430f9a06342d9859718b603e407f81a301ce15241f0935124260044a5980c481cf0ed42aa91f911f2039479180ec816702dc2d9882f0036165c0c983a908ce1ba41c18643016643542a4854301ce111c2c380eb0e8652ca075c5b3105e165c2c38eaf26a21d0c1f0812f2dad039e00d85b321aa161439b869d1d5e10bc06c8a4c816702dc0c984670dd2190c42585b30036165c059869d0d7e1b44223873721c902de00d80e7016e4af43c085430326006c039912b1ad2058400a812f2491039e05b82270036000407180fb0202064c1c183a501720dc400a812f2476030c126908f20f5038e8a7801a816f006c69b92bd016e294c00d854f0a92150c524914f01a2038c53495231645038e0718a6b14da298c107896c81c74b7c0d2909c816f006c2d88a53149a038c05b80d10f15038e6a289d0816f4b7c3738a3a80b3016407840b394a616cc00d8597015a02cc86385df0aaa120462d40b38326294c1d4838307a2294c23383830e16006c2d98597015a02dc2ef80b301ce3fe2059c6e90b2e16cc2ef83351a12023c1c183a904ba0a94b2580b328d2038a05bc0ad14a60e0c23385b30036165c2ef80b7049e039e286836b01c7119c37486430b66165c22381ff21ca1424a0140b794a61ba400d80ad067e09740d7964b0a16292406c8b2315a629a41718abe815b294c0568013012b21b428c809502d63b0c1378a48815b294c009801b088e02b4a14949f0b820ed40b9882f0b2e14649e4886d01d600540c6943925724af436894851be211f40c78eaf01fa030c0948621026e566ca31821b1502038c0b440ad80260ed443692b9003606349e4859701d6010c6f894850c3205f407640a78a9e2d72044c597111248742d883830d96547cb25929b24261bbc37a8613085e030c2fb83f711324abc1b080ad1f221a1a03cc44729da150c5b588dd257901ce3848d7080db006c43c802d20620e140c781912c563c2c43c859f273e018e0ed914e805b004c00d859f024600b443c8f0b2c4e06ec0318a3700da01cc55f406d80363c2c43c859f005a01e40368a9680f3006c039d2bd273e20640e08f8080c7006c43c962702463c2c0dd806314e600247a3829b05323e2c74f876f0281018e00d88792c4e048c78581bb005a00247a381f903d607dc7c08f2b1c0e190403186850a9e4354219857723f64142036c19f001101ae09382db0a0213f4762405da47600540ae8d7080b71774041402388e2008a01ad5031dc9008e3948156803f49e4b9380b70429002e00581b103863d2a005cdfb02da37fa004c1e31de600246f2805d001600240118de48017016c0fe80091bca078c77980351dea01ac77e87d71dfe3bec00f801b00e63bb41f183df1dde445c0368947117e002c0f492bb2a3101ce1e98088803f016c0f18ef300d63bf40fe80091bca007c260807912ce437488b8eee803f3bbc0f18ef300b601ac77e87d71df63bfc01a8ef50012379488b801b128e22fc21c83e3001607a495d8d708017078c779805b00d63bf43eb8efb0fbe3bac0fe80091bca002c00f8e9114920aec89a851680d700d477a805b03fa1f4c00481e31de6039c00d80730cfa19bc0538a7f00d610e4775814907be1f948298efa80e7006c01a8ef50c7e016c3e981e300e6022430983df0d06004c2cb810d1df61cf48c987c50f0e112466b8389236258bc2d79387065644148f4410d9dde006c01a8ef50112184c009859700b607f407387d30c7e1a0c0f18ef30fca3bac10481c51db2251c31c88fd02ca35c2073c0351dea016c0f18ef303d2029c7758eff0fca3bec95d8134814f3bbc00d8451006a3bd402d81fd0112184c8ff8ef10e1e07140e88940811300240f1843880b708040f18ef30012379402d8eb1009a3bbc27f81ee80b700246f281e31de6016c77684390385) (ReplayFast.packedGroup 6 0x6440d281e524d603d431e80a7098a1c34a1b801e837b073400b40fd839e07c205bc0b701fa3a8c0ce8ea68343072424140fd816e03f40bd8ea0832b11a49fb410d80961552071c19103da06240d98fce817b085c0ca8fe2813f0644036404b839e012c04f808f01c6012c0e7809f011e0682025c19103aa005c025407189a201cc2c3883724e5012e025809f039e023c0d7404b813e138426f81cf011e074434486130d0e17c431e810d210a012c09280710179012e1a1834112f6012c36e8730813f006c0de809e83db085c0d3cfa703363eda04fc01b013e01cc82e409f803606f40e781d1022e0644015801b013e069c016409f8d120d8c04f91ef004203220e0c20302ea07020cac1951f8506f608681bd005904361f581d1039e043434341bd832200ac0d3c7350e661a7439b8154834306840c481bd1bf906866fd819d1e91067e0d290a681cb00fc94a972701ca11ba05bc0b71bad035e21880d6823b067c70f817b1f8103f60d4819b1bad03ee1168ef119823fa407d8c30818306840608039244a03f206bc03901aa046c10740c180360684060811d0472072405881ed01ae1c9c01640d7834e072406b82b70059069e0d080c1023a082c95641998476069c71081991c55069e0d881a71f8508ee7ef8e2f033a3f22060c117003606840418613034a07940f381d30e4603020e0c4b700e9030631e8691047617dc0e080c103e607ac960423ba1a2008211cc073008a4ab211bccb103d90686016801b046e068408d800a846f055c119c11b02fd081e31e8164837f026c1fa414b829605920a8c38702a105b60ee807316ed02660b680988317489410540678016062c0f38067024e49620d0c04508ee11d439485770161062e103867b0aee47f40f0410d8c7a069205dce4b254602ec086416d82da05c40d0416d831606640b68fa483173eac0c58fbc834302640d081bf1f4108c60228177205905160ee8729040207ac0a2409981323ea47d1819b1f65026604c8fbb032a3f5a04cc18903663f12009c099002501e603c8012821b043400940c98192004a117d04f002508b68098012826f04dc0094125824a004a05ac0b5002507660ec801284573eb400941fb83f6004a114d41f00250046008801283b7076c009405d80ba004a01ac035002503160628012811b023400942279d5e004a112cee50025051e0a380128447383400942219452004a069c0d30025011e023801281b7036c009421da02a004a018c0310025007600e801284370bac00942179836004a10ad2410025083ea068012841b37e4009420ba29e004a104cd330025081e5ae8012840b2dac009420189c6004a0fec781002507e647b801283ef1ba400941f587ba004a0f9ccd7002507c62ba801283df07cc00941eda5a6004a0f5d0d50025079e95e801283cb4a6c00941e3a626004a0f0d0510025077e4b6801283bb16bc00941d58a7a004a0e8c54b0025073e2a48012839b151400941cb8a86004a0e4c5b10025071e2a78012838b21f400941c390e2004a0e0c5b3002506ee4418012834716d4009418f9112004a0c6c875002503a60c78012818321b400940bf910e004a058c5df002502562ed80128113176400940678bae004a022c597002500b600a8a4c8057175400940158026006c6b880130036005494d811b002a004c00d929b005602fc08b8088802b004c370801b0b2e1a7439b80c120ba06340dd811d01a203a4077801507c600640168a5303fe12f40d1402da5be28d200ac0130036030434e87370b2e37c482e81bb017e047404185dd01a243440c686e10b621c3c03383ed008a00b400080150972013c0588a530486124c96f8a54805b004c34e87370036155404a91ad22864c14b018015005a585cb3840678002019a0ddc0130232453a0d7ce071ede05ec7c040c1803602fc238811501d902fe05f8197003502fe009801b0b2e1c3c09a863d018206bc056854f0a96212c0109213253602fcb9341af8026006c4b7907b022e453a060c013026a16c400d90d50c7a165c0d7914f01de046408b90c11be249bca9380c0835f004c00d8447026a16c486a812710da008494d8117145106966b8801280cf019c98f41158026165c82e8115229d03060608020814f004c2d880a7255e165c39192132e1e4a6a0cfc19b035238a20cbc01301ea453a021c013088e16c40219671090506462ee801282ff006c0b4d07b0025016e02d801282cf367c009416581ba1a02004c0090cb607ac0fb8dec82c7066c0ce8e0282bf4ea400d415d81365c4a0acc4470b6e04fa081ce351fce06747e8407d80fa072204cc0a10132414203cc18d0a8649b407f8103030201e40ac80c92536034c01f959682b312ec65d414981ba40da06bc0d7029236940bf8ca4829306c40b88cac81af035c6544141a816483a09dc25113a904de2a1921c808305cc2df8040825b16a41ca85d3265d0306027872710ce00f481d80c1202a0f8c00a811d097a0782093c0dd1d2504962ca854909c2134426f92c28247059c0b1411f841609d2086c59724e1040623b801a81c7038c7a540fb986a1d3c61940f19cc64362071cdff032e3d5a06ec0130c26183c064801a81af36840bd8db2817b382c7ce819d1f2902de6ec819b1ba902d62a78438816702cc0c4819d1c2902ce71081bd1f4d02260768a29229e)))) (q (q (ReplayFast.packedGroup 6 0xac02e81110e69010e00d802f0072010a017c02f0c9606ba01dc61300f500be03e8e2100fa38cc0cc80111d86006c0318165197238ac000801d0166077410081310c26443401d972724f25c3c08180e7005e37ac6e7823520a62a6454d8a930e9e38da031c6410c7e00246fb8e21020a0b74282806280fb06640008ec300fa36bc7f1806d23923aa400d8fc301023fac01d86410012458c79b403b802225bc00e81dd040204c401d851a810300046d7801b1f86184c0088cd30c7e052400e81dd040204c4284846f2e4e49e47f380e71cd600bc778823520a62a6454d8a930e9e3fa203ec1af00da06740cc80010c26006c6ce807b8022069403a820703a24d5202bc05700f9014608c8224805310c46f08ec700a23b342178ed30036114403d810f1c8a06f40148ed480f7006c218842f08a2378476380511da618ac03e8ecc80ef00f439a812509a20202038c1dd039607aa037d0a72e1e05649374065840e069202fc0c101e22924091803d0036037467081e680bb00b401e8191035e00e4021801a807b02f404c401d8036007401e81c90f16017c47880278072045200ec03d004e006c02281c924b2111c3c5872308f20324b87801d02a9009e04180ed0022009c2aa84d109be01cc02e80e30336067465680750392161c2268191210a086410f8733013606fc88186fd001a443c17a91c680bb020c008855501da134402e8da71b4a01da02ec0830022155407684d10352329c652805d00ea421202ec0830022155407684df02f6138405b802703d21c3c778821f0432182c83f898b00c900f602e803d02c637fc0d48f6680cb015408e8e2b05ea070c3e5403d818200f402e809e807b06cc0e380c10096037433295270056134401e80810035018e0ad91cc807b006c0d981c70182012c06e86652a4e00ac031883708d603bc01e406383663c540e3405d82320304119802b0f1606440ae404f837607aa01dd70f00f500ce0c781ea804f00440864009808a07a410581a50012032482e804f098a17fc05a92a68013018c0c8820b03d2002408c80392add00260228027034a082c031803303d2020c39392bb0c2618f487086852a4e083405f881502ce0f8c02e8021001249bca1e85ab0176045c0c9803b030e03fc0a84027841605d40bb80270d3a0324022926f007e006422380ef003b05cc00e4063888e0114031817302ee05d4013869d24de032401f8019041603bc00ec01d0325018e0f481e7009600440198447034a018c2aa8065254e013c0a1927901e6029c0e6406583ce00440f4804b00c615541058033088e0724022926f019200fc08b85ff003a5c3c93c80f301c64e1ca20819280c7082c0f38033008a07a4031926f019217fc217849280c7079c0d28011006607a4953804f0862124a027c20b008a41742ff80ec806707a4019403d82ea00148b580ae8067082c2f381a4803b006c0748139009e069400e805f006644cc384803c803b0694027847101da18f4391800b0022064400e8164801710e4005404f888e072424180e90272034c064803f00de44cc032805f1cee013c2c0806303224fa400b406386c20d9c1c180c9007e079c00880710c2610bc31e9727237e081c88682012c4a018ca25935480e3005c0228137035d013e074813901a6032401f806f2266017c0e4807500e2013c3a181f7235a063c00e873480e300fc09c80a30022064403885550a12039439a83f703ee44f2051c083044602fc0e9404f8dc2032406883b907c2013c52992df03bd01be05c8e77247605840978074807b0e9407481390706030c86794b3014648ea00ec1c9003a01140ec81eb088e10bc113926b09061a7430792a703721c8c31e87371062434c872858703de07dc3a386d702c2008200ec0e902720724065953b04060074037860f007a3fd436a403b807604a4173420f839607ea08fd4e3074a1bf408f42038196086ca9d40e7845a08bc0734129825201d20f8c0e902d5078e1af853a83a3004425c84b50aa905b60ea816c839b077464c93031b9a49e20e3c555018103be0778220837b27f40e791e6826b1be409a41bb8346064a0d9c1bb032f00440a9c1e7003504ee0608153027506160c7873282f706140bd81a90336389a0bdce1d02f63efa0b4c1c9056d04167ea8feb033a38e2018c0110061007e7e18fcf03663e9a008c01f103200440e380bc81c7038c0ce817b1b25038e657819b1945029e0ce8104802307440e3801f1032205c00881af02861cd2021c8f10415004600f88171032071c0e681d1015a0044425802d002e293400d804301b21b440d790e90179010e0c980e100850046056884b0036011401681cd002e007c40881c703a220b479781e306b2064c008807501c212fc8d681a4803f006c00f81bd01c603240d280a7215e00840cb80e10325029e071801b003e032430781a50c7a549c34880a70d3a05a4400880d037a07c4658891529661cdc515819300ea51048c241f1819205a410e8117046d07b67dc8fd303123fa20c5d6630bed038e00f80e301d9045608a818a81c7006c071817f80be082a071c1c723f2007c0bf40bd81c602f20c5ceb502d102f60c880bc803f006c0c881c7003e06bc01c818a803f071c0e89727007e007c6e380e1034a00840f240f58302082a00fc1d1038e06f410581932e4e00fc04888010056) (q (ReplayFast.packedGroup 6 0x2e0288003031e2a8a003c00b000e01f40018191087d002e0028003031e064c003804b010a02ba001c0050016006c03780028017001c052800b0396003409b400b8392012c00181f105a20cbc003807d014a25540db83032c4a03a410481b3008e1b7c0c2864500d20d5409e815e8007006c0e480230042002c524804b01be114400380a50d3a1cdc03e8d030e66054c044870f0f160074009843100523b0c0da804d0a0a000a009c00700fa012c07680130055008e02580df000e01f4399801526a90086003807d014a012c06f869d0e6e340c3998153011200747ea81c9000e01f47e78fc30096037c22880a50d3a1cdc3998153011207a4387844726aa014c86989591fa6263402a401d8392190c22390e48007000c7f5400d800e01f421b9691012d002e1078007800a07240d9804b000e063c005801b008a00cc06f800d0402007416880a3065e0e8c4aa80eb06aa0d6c36f8d9b00420fcc09581d70a12062a010c0450a1e46a418384492a8500760028007031e003410080e9005e45bc07b806c801b072400280070096003400d818f05a203ac019816900c500360e48007003600cc52480e9031e003402b400b8156001e00281c9032606cc0258021004601cc09a80070622574c0548a49035a060c142931b003a02c401b857d0072002c02d8729006a028401d908f027500e6002803c806b00d400ec0050392001c18881b30042574c0c98135007e000401180a9149206b40c880770036023c03d4007800a008c0c980070152007401c81911ec500f604f808a8073001c0e480370afa008c01f80012112006a01bc1c9000a008c03980b103260eb401b94eb1d6a022c01c8042806f072416b805a800f00140e48135004601cc0108001032606cc02080b1000e031c3e5816d25e6002c02d8037016642145d2813a800f008c0fa80050046008409a80410366012c00e8a49000e00f40358f931f8e01740b882131f9900f60028023032600fc0c0803d003501767e08fc70362387a020c005036606440ea87cb000e0172011c005004200344f14021800a064c010800d0366008c5238041149201840d58a4e80c300740c88f58808300140c9816d0212060404c4023801a291c002801b032600840c8806100460102030c005003605fc75a403d839205548f74021800a00bc0c095cf2c52018475a400d810e008401e808d00ce022400d84470392089c34e800c80cf0084033803c810f008401e84c100c6019e033801a80df03d40c940218392001401e84c1214e5c9c043808d011e549c010803301d601ea010c4c1007a429c0228091011a00fc0378020807b130405d803d0392001406a803911e21e2a05dc05b035d01be03e806e816f0044062402580e6009205ac7f9044900de2598036816701f40a2409d808a0272057c1cb2c2502a60ea80cc814f01140ff40a5a6fa012a051c18f2c49027e03984ee8137072c8af401582ea005204cc1d50455025e039908a811f19c4025408d8cca012a043c6cb1eb900960e7802480db43640364081817e065a03fc6d327e101f633e804a80cb00142bc4031839200c2014c113005100860d2844703921214022806303ce020c00581272e1e02fc1068479019e0082031c0110aa9017e0e58011034a03b431e8447044e03b4099816480bb00140178cdf21b2041202bc16b1d8600bc0e78a63029a2b32028c2290035012e00d8009146d00de0d18231006d011e002808d0035010e0f0801a807f0014918403b807e53ea016c005032500ae042807f0031001600d80050272290200fc3a1008d001600f869d005a04d40d986c7000a053c5298a3514a2293c52383950b5a48f4a219027147e26cc8fa83112d2e28ea002c01f005a1b1c00281b3026a1a7409c814f039e0f7c51a80430e96294c5288a4f005616b491e90df0e5200ec51f89b323ea055c0fc8a3b010e3b9cb4b4043800a0f7c0e7804501fa3f9401dc191003e046c011402b83fa001200fc1a5003e00b40158117041500ae39a8005264211dc21781ea803f00b40228727032249bc08d8082802b20c425e8074801b1cdc09f40058182064400a806d000a03040c88015035d0016002801f0182006c309802b00961994a9381c10f150016b8790a703ca5c3cb93800d000a03040448191002215540ca8001235200ba00fc0c10022081c0cf80c103aa007c94a8191028e00ba00fc0c10022019200ac15302323d8c00f8431086a046c7b78e8f00763edc7378015021500ee083862b13e2015a00fc03b07a63dbc0c48043003d00ee7b7802f000200ec0d3806121ea01f4031403b805e01840008f5521ea00ec91f404380a210d40c48f62805f010c01e8043005e006c022805d03f6019c05881a300bd0176017805d011e084c06e82110036010c000801100560204074801703c608040a080a9012e0524831811f014a414c0be81ed2b9e283a04bc01701ba006c28d858100f5020602e80dd003600040c9817300f501760608011008600bc02e803d02323d8c00e814a80bb0304021802f017a046c08c805d090e1c8c080405d805e046402180c1017a00440a4820724c5010e017803900860304008918f1ec6017410080d5012249e40a180f7012e036408d80fb03363e0202ec02f00863d8c0608011003a04640a5805c80fb080406b40638182004401c81c709a2) (ReplayFast.packedGroup 4 0xb2000c001006628ea000c1790036294c0048a3700ca005c0c68021001a079c000820b03aa002c01d4021839600d40c680db005207ea00cc7d3001d00466c2817303ce00e40538ceb0e8643f2001c0030349003e00d802101c2293c00880210032065c00d8023000e003c1058181034a237401e400f832e025400d801124de0324013820b0106003cb874027841603fc01392248033293c010803100b2293c00880210086010401b818101fe03e40fd956b00321fecb484043804205e40ef8a4f015a292452780310b52008c51d82d314a101061028181006d00fe417882d004900f6035851714910016002804e8007000c103403b800a076a01cc003016d001e24f8006806f000c0904035800602d2019cffd000d00ae001903c805300144d7402580062232011c00314990036002844705a20034b57848c804300b40408a4e803b07cc02c401583ce111c25593d707be01fc012883f09e6024c8c24013800a45bc0d2820b2d5e55e404e84bb002a000481a809a801b01c4017400b839200142238045270e48ec05c807509720694ad78df107de030c0be805e800f00144e740038366002c09a8a53000e29240018379009204b2001c003038a2942005c003031e06cc57280050016000c0038a49031e04d452989dd29b2272c474945703bd))) (q (ReplayFast.packedGroup 2 0x1c00080190016000c01f8075001249d40d2400d803a001a005c173000d002603c801a800f00b4000c0010772077a001c00f004605bc003801b1ece00640014001804605e4000800b001208540164009801e006400081790036294c004801f146e00b49b88a3f002653c401780d10322229a005c179002e) (q (ReplayFast.packedGroup 1 0x82c067802a8017001c00780030012292400281cf03220044b398a52800b006400780070002000c0048a49000a003452980250f2a005452385231ef2) (ReplayFast.packedGroup 0 0x36001c00c8001000600242238005039e0644008800b0342)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38346 : (runProg 6 (evenMask 217) (s38346,get4 s38346 0) p38346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h99 h103 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have good : Claims4 f s38346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3086,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z4793,Z1017,Z1017⟩,⟨(R Z1789 u33 33),Z5373,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2526 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z179,Z3306,Z179,Z179⟩,⟨(R u29 Z1255 29),(R (R Z4948 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2023 103),Z5798,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2675,(R (R Z7107 u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u103 Z345 103),Z3528,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1404,(R (R Z5026 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2199,Z6252,Z2199,Z2199⟩,⟨Z2828,Z7516,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z755 80),Z3765,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),(R Z6540 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2993,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,Z4872,Z1042,Z1042⟩,⟨Z1832,Z5433,Z1832,Z1832⟩,⟨(R u113 Z2558 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3324,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R (R Z4967 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2050,(R Z5994 u99 99),Z2050,Z2050⟩,⟨Z2742,(R (R Z7257 u99 99) u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z408 1),Z3596,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1426,(R (R Z5049 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2244,Z6392,Z2244,Z2244⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7567 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z900,Z3849,Z900,Z900⟩,⟨(R u29 Z1569 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2381 u78 78),(R Z6602 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3022,(R (R Z7733 u99 99) u104 104),Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3205,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1870 u104 104),Z5588,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2605 113),(R Z6909 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3372,Z289,Z289⟩,⟨Z1353,(R (R Z4988 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2136,Z6040,Z2136,Z2136⟩,⟨Z2771,(R (R Z7341 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3645,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1464 u76 76),(R (R Z5070 u14 14) u78 78),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2271,(R (R Z6451 u24 24) u88 88),Z2271,Z2271⟩,⟨(R u113 Z2928 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z934 u81 81),Z3880,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5191 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2424 109),Z6680,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3043,(R (R Z7774 u99 99) u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3263,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z4928 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1945,Z5676,Z1945,Z1945⟩,⟨Z2659,(R Z6993 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R Z324 u39 39),Z3460,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1382,(R (R Z5006 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2177,(R (R Z6122 u24 24) u88 88),Z2177,Z2177⟩,⟨Z2787,Z7494,Z2787,Z2787⟩⟩,⟨⟨Z556,Z3716,Z556,Z556⟩,⟨(R u93 Z1491 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),(R (R Z6482 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2973,(R (R (R Z7658 u24 24) u88 88) u99 99),Z2973,Z2973⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z4742 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1750,Z5237,Z1750,Z1750⟩,⟨(R u49 Z2490 49),(R Z6778 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3066,(R Z7805 u104 104),Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3090,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1024,Z4822,Z1024,Z1024⟩,⟨Z1820,Z5379,Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z6833,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3310,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5813,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2679,(R (R Z7112 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨Z354,Z3540,Z354,Z354⟩,⟨Z1409,(R (R Z5037 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2218,(R Z6264 u104 104),Z2218,Z2218⟩,⟨(R u103 Z2832 103),Z7528,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z776,Z3793,Z776,Z776⟩,⟨(R u93 Z1533 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),(R (R Z6570 u99 99) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2997,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 (R u29 Z3115 29) 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4887,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5468,Z1836,Z1836⟩,⟨(R u49 Z2577 49),(R Z6861 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z251,Z3329,Z251,Z251⟩,⟨Z1337,(R (R Z4972 u12 12) u76 76),Z1337,Z1337⟩,⟨(R Z2054 u39 39),Z6002,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2748,(R (R Z7271 u64 64) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R (R Z5054 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2250,Z6408,Z2250,Z2250⟩,⟨Z2877,(R (R Z7575 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z908 u17 17),Z3860,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1583 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),(R Z6616 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3028,(R Z7741 u104 104),Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z88,Z3209,Z88,Z88⟩,⟨Z1139,(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5611,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2626 u99 99),(R (R Z6947 u24 24) u88 88),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z296,Z3384,Z296,Z296⟩,⟨Z1357,(R (R Z4992 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2152,Z6052,Z2152,Z2152⟩,⟨Z2775,(R Z7370 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z525,Z3665,Z525,Z525⟩,⟨(R u29 Z1470 29),(R (R Z5074 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,(R (R (R Z6458 u24 24) u88 88) u99 99),Z2279,Z2279⟩,⟨Z2942,(R (R (R Z7643 u24 24) u88 88) u99 99),Z2942,Z2942⟩⟩,⟨⟨(R Z959 u17 17),Z3884,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u80 Z1642 80),Z5205,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2456 u64 64),(R Z6710 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3047,(R (R Z7781 u64 64) u99 99),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3294,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z4933 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1956,Z5696,Z1956,Z1956⟩,⟨Z2663,(R Z7013 u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u103 Z330 103),Z3465,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1386,(R (R Z5011 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2181,Z6184,Z2181,Z2181⟩,⟨Z2802,(R Z7500 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R Z560 u76 76),Z3726,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2979,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z989,(R (R Z4748 u12 12) u76 76),Z989,Z989⟩,⟨Z1754,Z5302,Z1754,Z1754⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6800,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R Z3073 u64 64),(R (R Z7816 u64 64) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3094,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z4836,Z1031,Z1031⟩,⟨Z1824,Z5386,Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z6841,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3314,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1304 u81 81),(R (R Z4957 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2042,Z5938,Z2042,Z2042⟩,⟨(R u113 Z2708 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3575,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1413,(R (R Z5041 u12 12) u76 76),Z1413,Z1413⟩,⟨(R Z2236 u99 99),Z6288,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2841,(R Z7533 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z823 80),Z3821,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1555 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R Z6578 u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3003,(R (R Z7697 u99 99) u104 104),Z3003,Z3003⟩⟩⟩,⟨⟨⟨Z61,(R u109 (R u93 Z3150 93) 109),Z61,Z61⟩,⟨(R Z1091 u81 81),Z4900,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1859,Z5490,Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6871,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z3339,Z270,Z270⟩,⟨Z1344,(R (R Z4977 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u45 Z2090 45),Z6012,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2752,(R (R Z7308 u24 24) u88 88),Z2752,Z2752⟩⟩,⟨⟨Z455,Z3620,Z455,Z455⟩,⟨Z1446,(R (R Z5058 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2259,(R Z6420 u104 104),Z2259,Z2259⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7599 u99 99),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z923,Z3868,Z923,Z923⟩,⟨(R u93 Z1593 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3032,(R (R Z7747 u64 64) u104 104),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3234 u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),(R (R (R (R Z4919 u12 12) u14 14) u76 76) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨Z2647,Z6952,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3399,Z300,Z300⟩,⟨Z1368,(R (R Z4997 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2164,(R Z6066 u99 99),Z2164,Z2164⟩,⟨Z2779,(R Z7382 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z535 u12 12),Z3677,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z5081 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2290 u76 76),(R (R Z6466 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2959,(R (R Z7648 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨Z968,(R (R Z4734 u12 12) u76 76),Z968,Z968⟩,⟨(R Z1654 u88 88),Z5212,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6736 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3051,(R (R Z7790 u64 64) u99 99),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3298,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R (R Z4938 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1969,Z5757,Z1969,Z1969⟩,⟨Z2667,Z7082,Z2667,Z2667⟩⟩,⟨⟨Z334,Z3493,Z334,Z334⟩,⟨Z1393,(R (R Z5016 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2185,(R Z6200 u99 99),Z2185,Z2185⟩,⟨Z2817,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3756,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R Z6504 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2985,(R (R Z7667 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨Z997,(R (R Z4754 u14 14) u78 78),Z997,Z997⟩,⟨(R Z1759 u97 97),Z5330,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2511 113),(R Z6809 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3078 u64 64),(R Z7832 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3098,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1038 u88 88),Z4859,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,Z5399,Z1828,Z1828⟩,⟨(R u113 Z2554 113),(R Z6849 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R (R Z4963 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2046,(R (R Z5984 u24 24) u88 88),Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3589,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1418,(R (R Z5045 u12 12) u76 76),Z1418,Z1418⟩,⟨(R Z2240 u99 99),Z6360,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2861 u64 64),(R Z7551 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z3829,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),(R Z6594 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3009,(R Z7706 u104 104),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3180 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5526,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u49 Z2591 49),(R Z6883 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,Z3353,Z277,Z277⟩,⟨Z1348,(R (R Z4981 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R Z6026 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2764,(R Z7323 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z495,Z3639,Z495,Z495⟩,⟨Z1454,(R (R Z5063 u14 14) u78 78),Z1454,Z1454⟩,⟨(R Z2267 u12 12),Z6436,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u49 Z2895 49),(R Z7617 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z929,Z3876,Z929,Z929⟩,⟨Z1606,(R (R Z5180 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 Z2420 109),(R Z6651 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3037,(R Z7767 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3258,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R (R Z4923 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1936,Z5666,Z1936,Z1936⟩,⟨Z2651,(R (R (R Z6973 u24 24) u88 88) u99 99),Z2651,Z2651⟩⟩,⟨⟨Z314,Z3424,Z314,Z314⟩,⟨Z1376,(R (R Z5001 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2173,Z6096,Z2173,Z2173⟩,⟨Z2783,(R (R Z7489 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z550,Z3694,Z550,Z550⟩,⟨(R u93 Z1487 93),(R (R Z5085 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2294 u76 76),(R (R Z6474 u24 24) u88 88),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2968,(R (R (R Z7653 u24 24) u88 88) u99 99),Z2968,Z2968⟩⟩,⟨⟨Z972,(R (R Z4738 u12 12) u76 76),Z972,Z972⟩,⟨(R Z1734 u33 33),Z5226,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u80 Z2474 80),Z6758,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3056,(R Z7798 u104 104),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3302,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1198 u88 88),(R (R Z4942 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u104 104),Z5779,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2671,Z7088,Z2671,Z2671⟩⟩,⟨⟨(R u103 Z341 103),Z3503,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1400,(R (R Z5020 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨(R u103 Z2821 103),(R (R Z7508 u24 24) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z724,Z3761,Z724,Z724⟩,⟨(R u29 Z1504 29),(R (R Z5113 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),Z6528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,(R (R Z7671 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z1004,(R (R Z4767 u14 14) u78 78),Z1004,Z1004⟩,⟨(R Z1763 u97 97),Z5339,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2522,(R (R Z6818 u24 24) u88 88),Z2522,Z2522⟩,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3087,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1018,Z4796,Z1018,Z1018⟩,⟨(R (R Z1791 u33 33) u39 39),Z5376,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2527 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z180,Z3307,Z180,Z180⟩,⟨(R u29 Z1260 29),(R (R Z4949 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5800,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2676,(R (R Z7108 u24 24) u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u103 Z346 103),Z3531,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1406,(R (R Z5027 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2205,Z6256,Z2205,Z2205⟩,⟨(R u103 Z2829 103),(R Z7521 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3767,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6544,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2994,(R (R Z7680 u24 24) u88 88),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3103,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4873,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z5434,Z1833,Z1833⟩,⟨Z2574,(R Z6856 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z239 65),Z3326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R Z4968 u12 12) u76 76),Z1330,Z1330⟩,⟨(R Z2051 u39 39),(R Z5996 u99 99),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2743,(R Z7259 u99 99),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z420 1),Z3613,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1428,(R (R Z5051 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2245,Z6396,Z2245,Z2245⟩,⟨Z2867,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z901,Z3854,Z901,Z901⟩,⟨(R u93 Z1580 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),(R Z6604 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3023,(R Z7734 u99 99),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3206,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,(R (R (R (R Z4911 u12 12) u14 14) u76 76) u78 78),Z1127,Z1127⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6918,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3375,Z292,Z292⟩,⟨Z1354,(R (R Z4989 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2139,Z6045,Z2139,Z2139⟩,⟨Z2772,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z509 u76 76),Z3647,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1465 u76 76),(R (R Z5071 u14 14) u78 78),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2273,(R (R Z6452 u24 24) u88 88),Z2273,Z2273⟩,⟨(R u113 Z2933 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z936,Z3881,Z936,Z936⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5192 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z6692,Z2435,Z2435⟩,⟨Z3044,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3291,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),(R (R Z4930 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,Z5689,Z1947,Z1947⟩,⟨Z2660,Z6994,Z2660,Z2660⟩⟩,⟨⟨(R Z325 u39 39),Z3462,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1383,(R (R Z5007 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2178,(R (R Z6124 u24 24) u88 88),Z2178,Z2178⟩,⟨Z2789,Z7495,Z2789,Z2789⟩⟩,⟨⟨Z557,Z3718,Z557,Z557⟩,⟨(R u93 Z1492 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2975,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u99 99),Z2975,Z2975⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z4744 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1751,Z5246,Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z6793,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3067,(R (R Z7807 u64 64) u104 104),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3091,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1025,Z4825,Z1025,Z1025⟩,⟨Z1821,Z5380,Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R Z6838 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3311,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1292 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5841,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2680,(R (R Z7113 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z357,Z3542,Z357,Z357⟩,⟨Z1410,(R (R Z5038 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2219,Z6268,Z2219,Z2219⟩,⟨(R u103 Z2833 103),Z7529,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z811 80),Z3794,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1535 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R (R Z6572 u99 99) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2998,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 (R u29 Z3121 29) 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4891,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5470,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z259,Z3331,Z259,Z259⟩,⟨Z1341,(R (R Z4973 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2055 u39 39),Z6004,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2749,(R Z7277 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3617,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1441,(R (R Z5055 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2253,(R Z6414 u99 99),Z2253,Z2253⟩,⟨(R Z2887 u104 104),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z920,Z3861,Z920,Z920⟩,⟨(R u93 Z1590 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),(R Z6620 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3029,(R Z7742 u104 104),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3211,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5612,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6948,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),Z3385,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1358,(R (R Z4993 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2156,(R (R Z6054 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2776,(R Z7375 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z530,Z3670,Z530,Z530⟩,⟨(R u29 Z1473 29),(R (R Z5076 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2280,(R (R (R Z6460 u24 24) u88 88) u99 99),Z2280,Z2280⟩,⟨Z2946,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z960 u17 17),Z3885,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u80 Z1644 80),Z5206,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2457 u16 16),(R Z6712 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3048,(R Z7784 u99 99),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3295,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1187,(R (R Z4934 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1957,Z5697,Z1957,Z1957⟩,⟨Z2664,(R (R Z7015 u64 64) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z331,Z3488,Z331,Z331⟩,⟨Z1388,(R (R Z5012 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2182,(R (R Z6186 u24 24) u88 88),Z2182,Z2182⟩,⟨(R Z2810 u39 39),(R (R Z7501 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z561 u76 76),Z3729,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2982,(R (R (R Z7663 u24 24) u88 88) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z991,(R (R Z4749 u12 12) u76 76),Z991,Z991⟩,⟨Z1755,Z5311,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z6805 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3074 u64 64),(R (R Z7817 u64 64) u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3095,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1035,Z4846,Z1035,Z1035⟩,⟨Z1825,Z5387,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3315,Z194,Z194⟩,⟨Z1307,(R (R Z4959 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2043,Z5942,Z2043,Z2043⟩,⟨(R u113 Z2713 113),Z7213,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3578,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1414,(R (R Z5042 u12 12) u76 76),Z1414,Z1414⟩,⟨(R Z2237 u99 99),Z6352,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2843,(R (R Z7538 u64 64) u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z3823,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z6580 u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3004,(R Z7703 u99 99),Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 (R u93 Z3151 93) 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z4902,Z1095,Z1095⟩,⟨Z1860,Z5503,Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R Z6873 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3341,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1345,(R (R Z4978 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z6018,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2754,Z7310,Z2754,Z2754⟩⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,⟨Z1448,(R (R Z5059 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2263,Z6426,Z2263,Z2263⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7605 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z924,Z3873,Z924,Z924⟩,⟨(R u93 Z1594 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6630,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3033,Z7748,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3235 u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),(R (R (R (R Z4920 u12 12) u14 14) u76 76) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1927,Z5616,Z1927,Z1927⟩,⟨Z2648,Z6953,Z2648,Z2648⟩⟩,⟨⟨Z302,Z3413,Z302,Z302⟩,⟨Z1369,(R (R Z4998 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2165,Z6074,Z2165,Z2165⟩,⟨Z2780,(R Z7387 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z536 u12 12),Z3689,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5082 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2291 u76 76),(R (R Z6468 u24 24) u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2962,(R (R Z7649 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨Z969,(R (R Z4735 u12 12) u76 76),Z969,Z969⟩,⟨Z1712,Z5219,Z1712,Z1712⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6752 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3052,(R (R Z7795 u64 64) u99 99),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z164,Z3299,Z164,Z164⟩,⟨(R Z1195 u88 88),(R (R Z4939 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1971 u104 104),Z5772,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2668,(R (R Z7083 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u103 Z335 103),Z3495,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1394,(R (R Z5017 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2186,(R Z6204 u104 104),Z2186,Z2186⟩,⟨Z2818,(R (R Z7505 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3758,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R (R Z5103 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6508,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2986,(R (R Z7668 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z998,(R (R Z4761 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1760 u97 97),Z5331,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2512 113),(R Z6810 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3079,(R Z7842 u64 64),Z3079,Z3079⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3099,Z35,Z35⟩,⟨Z1039,Z4861,Z1039,Z1039⟩,⟨Z1829,Z5408,Z1829,Z1829⟩,⟨(R u113 Z2555 113),(R Z6850 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3319,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R (R Z4964 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2047,Z5986,Z2047,Z2047⟩,⟨Z2731,(R (R Z7233 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z390 80),Z3591,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1420,(R (R Z5046 u12 12) u76 76),Z1420,Z1420⟩,⟨(R Z2241 u99 99),(R Z6366 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7555,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z3830,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),(R Z6596 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3011,(R Z7709 u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3181 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5529,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2600,(R (R Z6889 u24 24) u88 88),Z2600,Z2600⟩⟩,⟨⟨Z283,Z3355,Z283,Z283⟩,⟨Z1349,(R (R Z4982 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6034,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2768,(R (R (R Z7334 u24 24) u88 88) u99 99),Z2768,Z2768⟩⟩,⟨⟨Z505,Z3641,Z505,Z505⟩,⟨Z1457,(R (R Z5066 u14 14) u78 78),Z1457,Z1457⟩,⟨(R Z2268 u12 12),Z6440,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u49 Z2907 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z931 u81 81),Z3877,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5181 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R Z6652 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3038,(R (R Z7769 u99 99) u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3259,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,(R (R Z4925 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1937,Z5669,Z1937,Z1937⟩,⟨Z2652,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z317,Z3425,Z317,Z317⟩,⟨Z1378,(R (R Z5002 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2174,Z6104,Z2174,Z2174⟩,⟨Z2784,Z7490,Z2784,Z2784⟩⟩,⟨⟨Z551,Z3707,Z551,Z551⟩,⟨(R u93 Z1488 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),(R (R Z6476 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2969,(R (R (R Z7654 u24 24) u88 88) u99 99),Z2969,Z2969⟩⟩,⟨⟨Z979,(R (R Z4739 u12 12) u76 76),Z979,Z979⟩,⟨(R Z1735 u33 33),Z5231,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u80 Z2477 80),Z6766,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3060,(R Z7800 u104 104),Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z173,Z3303,Z173,Z173⟩,⟨(R Z1199 u88 88),(R (R Z4943 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z5780,Z1975,Z1975⟩,⟨Z2672,Z7092,Z2672,Z2672⟩⟩,⟨⟨(R u103 Z342 103),Z3505,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1401,(R (R Z5023 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2193,Z6244,Z2193,Z2193⟩,⟨Z2822,(R (R Z7509 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z746 u16 16),Z3762,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5114 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R Z6532 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2990,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z1005,Z4787,Z1005,Z1005⟩,⟨(R (R Z1786 u33 33) u39 39),Z5342,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3088,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,Z4798,Z1019,Z1019⟩,⟨Z1818,Z5377,Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,Z3308,Z183,Z183⟩,⟨(R u93 Z1281 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5811,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2677,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z347,Z3533,Z347,Z347⟩,⟨Z1407,(R (R Z5028 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2209,(R Z6258 u99 99),Z2209,Z2209⟩,⟨(R u103 Z2830 103),(R Z7522 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3769,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6546,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2995,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),Z4875,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z5444,Z1834,Z1834⟩,⟨Z2575,(R Z6857 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z244,Z3327,Z244,Z244⟩,⟨Z1335,(R (R Z4969 u12 12) u76 76),Z1335,Z1335⟩,⟨(R Z2052 u39 39),(R Z5998 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2745,(R (R Z7264 u64 64) u99 99),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z434 65),Z3614,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1431,(R (R Z5052 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2247,(R (R Z6402 u24 24) u88 88),Z2247,Z2247⟩,⟨Z2868,(R (R Z7571 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z906 u17 17),Z3855,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1581 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),(R Z6606 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3024,(R Z7735 u99 99),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3207,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78),Z1128,Z1128⟩,⟨(R (R Z1894 u33 33) u39 39),Z5598,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),(R Z6931 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3380,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1355,(R (R Z4990 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2150,Z6047,Z2150,Z2150⟩,⟨Z2773,(R (R Z7362 u99 99) u104 104),Z2773,Z2773⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3649,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z5072 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2274,(R (R Z6454 u24 24) u88 88),Z2274,Z2274⟩,⟨(R u113 Z2934 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z941,Z3882,Z941,Z941⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5195,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2440,Z6704,Z2440,Z2440⟩,⟨Z3045,(R Z7776 u99 99),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3292,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),(R (R Z4931 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z5694,Z1948,Z1948⟩,⟨Z2661,(R Z7009 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z328,Z3463,Z328,Z328⟩,⟨Z1384,(R (R Z5009 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2179,Z6172,Z2179,Z2179⟩,⟨Z2794,Z7498,Z2794,Z2794⟩⟩,⟨⟨Z558,Z3719,Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),(R (R Z6486 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2976,(R (R (R Z7660 u24 24) u88 88) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4745 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1752,Z5248,Z1752,Z1752⟩,⟨(R u49 Z2496 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3068,(R Z7809 u104 104),Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3092,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z4829,Z1029,Z1029⟩,⟨Z1822,Z5381,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z6839 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3312,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1293 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5863,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2681,(R (R Z7115 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z360,Z3564,Z360,Z360⟩,⟨Z1411,(R (R Z5039 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2222,Z6276,Z2222,Z2222⟩,⟨Z2835,(R Z7530 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z812 80),Z3799,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1553,(R (R Z5138 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R Z6574 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u93 Z3141 93) 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4898,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z5471,Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3333,Z263,Z263⟩,⟨Z1342,(R (R Z4974 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z2750,(R Z7282 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3618,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1443,(R (R Z5056 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2254,(R Z6416 u99 99),Z2254,Z2254⟩,⟨(R Z2888 u88 88),Z7582,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z921,Z3863,Z921,Z921⟩,⟨(R u93 Z1591 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2398 45),(R Z6624 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3030,(R Z7743 u104 104),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3232 u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5613,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2645,Z6949,Z2645,Z2645⟩⟩,⟨⟨(R Z298 u78 78),Z3388,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1359,(R (R Z4995 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2157,(R (R Z6056 u24 24) u88 88),Z2157,Z2157⟩,⟨Z2777,(R (R Z7376 u64 64) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z531,Z3672,Z531,Z531⟩,⟨(R u29 Z1474 29),(R (R Z5078 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2282,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2282,Z2282⟩,⟨Z2953,(R (R Z7645 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R Z962 u17 17),Z3886,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1648 80),Z5207,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6719 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3049,(R Z7785 u99 99),Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z141,Z3296,Z141,Z141⟩,⟨Z1190,(R (R Z4935 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1967,Z5716,Z1967,Z1967⟩,⟨Z2665,Z7017,Z2665,Z2665⟩⟩,⟨⟨Z332,Z3489,Z332,Z332⟩,⟨Z1390,(R (R Z5014 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2183,(R (R Z6188 u24 24) u88 88),Z2183,Z2183⟩,⟨Z2815,(R (R Z7502 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z562 u76 76),Z3735,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2983,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2983,Z2983⟩⟩,⟨⟨Z992,(R (R Z4750 u12 12) u76 76),Z992,Z992⟩,⟨Z1756,Z5327,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3075 u64 64),(R Z7822 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),Z4848,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,Z5388,Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R Z6847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3316,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,(R (R Z4960 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨(R u113 Z2714 113),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z3581,Z380,Z380⟩,⟨Z1415,(R (R Z5043 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2238,(R (R Z6354 u24 24) u88 88),Z2238,Z2238⟩,⟨Z2846,Z7546,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z3826,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5145 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),(R Z6584 u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3005,(R (R Z7704 u64 64) u99 99),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3158,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78),Z1114,Z1114⟩,⟨Z1864,Z5504,Z1864,Z1864⟩,⟨(R u49 Z2589 49),(R Z6877 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3351,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1346,(R (R Z4979 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z6020,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2762,(R Z7311 u99 99),Z2762,Z2762⟩⟩,⟨⟨Z469,Z3633,Z469,Z469⟩,⟨Z1450,(R (R Z5060 u14 14) u78 78),Z1450,Z1450⟩,⟨(R Z2264 u12 12),Z6432,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7606 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z926,Z3874,Z926,Z926⟩,⟨(R u93 Z1595 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6648,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3034,Z7749,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3237,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R (R Z4921 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1930,Z5621,Z1930,Z1930⟩,⟨Z2649,Z6957,Z2649,Z2649⟩⟩,⟨⟨Z303,Z3417,Z303,Z303⟩,⟨Z1370,(R (R Z4999 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2166,Z6078,Z2166,Z2166⟩,⟨Z2781,(R Z7391 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R Z537 u12 12),Z3690,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5083 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2292 u76 76),(R (R Z6470 u24 24) u88 88),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2965,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z970,(R (R Z4736 u12 12) u76 76),Z970,Z970⟩,⟨Z1723,Z5221,Z1723,Z1723⟩,⟨(R u80 Z2468 80),(R Z6755 u99 99),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3054,(R (R Z7796 u64 64) u99 99),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3300,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1196 u88 88),(R (R Z4940 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),Z5776,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2669,Z7084,Z2669,Z2669⟩⟩,⟨⟨(R u103 Z336 103),Z3496,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1395,(R (R Z5018 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2187,Z6224,Z2187,Z2187⟩,⟨(R u103 Z2819 103),(R (R Z7506 u24 24) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3759,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6516,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2987,(R (R Z7669 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z999,(R (R Z4764 u14 14) u78 78),Z999,Z999⟩,⟨(R Z1761 u97 97),Z5337,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z4864,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,Z5409,Z1830,Z1830⟩,⟨(R u113 Z2556 113),(R Z6853 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3320,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,(R (R Z4965 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2048,Z5990,Z2048,Z2048⟩,⟨Z2734,(R (R Z7235 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3594,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1422,(R (R Z5047 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2242,(R Z6368 u99 99),Z2242,Z2242⟩,⟨(R (R Z2864 u24 24) u64 64),Z7564,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z883,Z3843,Z883,Z883⟩,⟨(R u29 Z1567 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),(R (R Z6598 u64 64) u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3012,(R (R Z7711 u64 64) u104 104),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3182 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1868 u99 99),Z5531,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2602 113),Z6903,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z3357,Z285,Z285⟩,⟨Z1350,(R (R Z4984 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z6036,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2769,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3642,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1462 u76 76),(R (R Z5067 u14 14) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2269,Z6444,Z2269,Z2269⟩,⟨(R u113 Z2921 113),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z932 u81 81),Z3878,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5182 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6656,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3041,(R (R Z7770 u99 99) u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3260,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R (R Z4926 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1940,Z5670,Z1940,Z1940⟩,⟨Z2653,(R (R Z6975 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R Z322 u39 39),Z3427,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1380,(R (R Z5003 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2175,Z6108,Z2175,Z2175⟩,⟨Z2785,Z7491,Z2785,Z2785⟩⟩,⟨⟨Z554,Z3708,Z554,Z554⟩,⟨(R u93 Z1489 93),(R (R Z5087 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),(R (R Z6478 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2970,(R (R (R Z7655 u24 24) u88 88) u99 99),Z2970,Z2970⟩⟩,⟨⟨Z980,(R (R Z4740 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1736 u33 33),Z5232,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u80 Z2480 80),(R (R Z6767 u24 24) u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3061,(R Z7801 u104 104),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z174,Z3304,Z174,Z174⟩,⟨Z1200,(R (R Z4945 u12 12) u76 76),Z1200,Z1200⟩,⟨(R Z1976 u104 104),Z5787,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2673,Z7093,Z2673,Z2673⟩⟩,⟨⟨Z343,Z3506,Z343,Z343⟩,⟨Z1402,(R (R Z5024 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2197,(R (R Z6246 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u103 Z2823 103),(R (R Z7510 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3763,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R Z6536 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2991,(R (R Z7675 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z1009,Z4789,Z1009,Z1009⟩,⟨(R (R Z1787 u33 33) u39 39),Z5343,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2524 49),(R (R (R Z6820 u24 24) u88 88) u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3089,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z4809,Z1023,Z1023⟩,⟨Z1819,Z5378,Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z3309,Z186,Z186⟩,⟨(R u93 Z1286 93),(R (R Z4951 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5812,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2678,(R (R Z7111 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z353,Z3536,Z353,Z353⟩,⟨Z1408,(R (R Z5036 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2212,(R Z6260 u99 99),Z2212,Z2212⟩,⟨Z2831,Z7524,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z758 80),Z3787,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z6564,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2996,(R (R Z7682 u24 24) u88 88),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3105,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4886,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5464,Z1835,Z1835⟩,⟨(R u49 Z2576 49),(R Z6860 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3328,Z247,Z247⟩,⟨Z1336,(R (R Z4970 u12 12) u76 76),Z1336,Z1336⟩,⟨(R Z2053 u39 39),(R Z6000 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2747,(R Z7266 u104 104),Z2747,Z2747⟩⟩,⟨⟨(R u65 Z440 65),Z3615,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1437 u12 12),(R (R Z5053 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2248,(R (R Z6404 u24 24) u88 88),Z2248,Z2248⟩,⟨Z2871,(R (R Z7572 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z907 u17 17),Z3857,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1582 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),(R Z6608 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3026,(R (R Z7740 u64 64) u99 99),Z3026,Z3026⟩⟩⟩,⟨⟨⟨Z87,Z3208,Z87,Z87⟩,⟨Z1131,(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5610,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2616 113),Z6946,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3382,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1356,(R (R Z4991 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨Z2774,(R (R Z7369 u64 64) u99 99),Z2774,Z2774⟩⟩,⟨⟨Z512,Z3651,Z512,Z512⟩,⟨(R u29 Z1469 29),(R (R Z5073 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2276,(R (R Z6456 u24 24) u88 88),Z2276,Z2276⟩,⟨(R u113 Z2939 113),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z943,Z3883,Z943,Z943⟩,⟨(R u80 Z1638 80),Z5196,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2446,(R Z6708 u64 64),Z2446,Z2446⟩,⟨Z3046,(R Z7780 u99 99),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3293,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R Z4932 u12 12) u76 76),Z1174,Z1174⟩,⟨Z1950,Z5695,Z1950,Z1950⟩,⟨Z2662,(R Z7011 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z329,Z3464,Z329,Z329⟩,⟨Z1385,(R (R Z5010 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2180,Z6180,Z2180,Z2180⟩,⟨Z2796,Z7499,Z2796,Z2796⟩⟩,⟨⟨(R Z559 u76 76),Z3725,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2305 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2978,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4747 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1753,Z5284,Z1753,Z1753⟩,⟨(R u49 Z2499 49),Z6795,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3072,(R (R Z7811 u64 64) u104 104),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3093,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z4831,Z1030,Z1030⟩,⟨Z1823,Z5383,Z1823,Z1823⟩,⟨(R u113 Z2549 113),(R Z6840 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3313,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1299 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,(R (R Z5906 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u49 Z2682 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z3572,Z366,Z366⟩,⟨Z1412,(R (R Z5040 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨Z2840,(R Z7532 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z813 80),Z3820,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R Z6576 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3000,(R Z7689 u104 104),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 (R u93 Z3147 93) 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4899,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,Z5472,Z1858,Z1858⟩,⟨(R u49 Z2586 49),(R Z6868 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3335,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1343,(R (R Z4976 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6008,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2751,Z7307,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z452 65),Z3619,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1444,(R (R Z5057 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2256,(R Z6418 u104 104),Z2256,Z2256⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7587 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z922,Z3866,Z922,Z922⟩,⟨(R u93 Z1592 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3031,(R Z7746 u104 104),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3233 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z4918 u12 12) u14 14) u76 76) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5614,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2646,(R Z6950 u99 99),Z2646,Z2646⟩⟩,⟨⟨(R Z299 u78 78),Z3395,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1360,(R (R Z4996 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2159,Z6062,Z2159,Z2159⟩,⟨Z2778,Z7377,Z2778,Z2778⟩⟩,⟨⟨(R Z534 u12 12),Z3675,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5079 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2285,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2285,Z2285⟩,⟨Z2958,(R (R Z7646 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z967,(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78),Z967,Z967⟩,⟨(R u80 Z1651 80),Z5210,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6730 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3050,(R (R Z7786 u64 64) u99 99),Z3050,Z3050⟩⟩⟩,⟨⟨⟨Z160,Z3297,Z160,Z160⟩,⟨Z1192,(R (R Z4936 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1968,Z5740,Z1968,Z1968⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z333 103),Z3491,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1391,(R (R Z5015 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2184,Z6192,Z2184,Z2184⟩,⟨(R u103 Z2816 103),(R (R (R Z7503 u24 24) u88 88) u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z563 u76 76),Z3739,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),(R Z6500 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2984,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z993,(R (R Z4753 u14 14) u78 78),Z993,Z993⟩,⟨Z1757,Z5329,Z1757,Z1757⟩,⟨(R u113 Z2508 113),Z6807,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3077 u64 64),(R Z7831 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3097,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),Z4853,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,Z5389,Z1827,Z1827⟩,⟨(R u113 Z2553 113),(R (R Z6848 u99 99) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3317,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1317,(R (R Z4962 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2045,(R (R Z5982 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u113 Z2719 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3582,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1417,(R (R Z5044 u12 12) u76 76),Z1417,Z1417⟩,⟨(R Z2239 u99 99),(R (R Z6356 u24 24) u88 88),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2852,Z7550,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3827,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),(R Z6592 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3006,(R Z7705 u104 104),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3179 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),(R (R (R (R Z4905 u12 12) u14 14) u76 76) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5523,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u49 Z2590 49),(R Z6882 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z276,Z3352,Z276,Z276⟩,⟨Z1347,(R (R Z4980 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6024,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2763,Z7318,Z2763,Z2763⟩⟩,⟨⟨(R Z483 u12 12),Z3635,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1452,(R (R Z5061 u14 14) u78 78),Z1452,Z1452⟩,⟨(R Z2266 u12 12),Z6434,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2893,(R (R Z7611 u64 64) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z927,Z3875,Z927,Z927⟩,⟨Z1604,(R (R Z5179 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6649 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3035,(R Z7758 u64 64),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3242,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),(R (R Z4922 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1934,Z5653,Z1934,Z1934⟩,⟨Z2650,(R (R Z6971 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z308,Z3422,Z308,Z308⟩,⟨Z1375,(R (R Z5000 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨Z2782,(R Z7397 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z538,Z3691,Z538,Z538⟩,⟨(R u93 Z1486 93),(R (R Z5084 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u76 76),(R (R Z6472 u24 24) u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2967,(R (R (R (R Z7652 u24 24) u88 88) u99 99) u104 104),Z2967,Z2967⟩⟩,⟨⟨Z971,(R (R Z4737 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1733 u33 33),Z5223,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u80 Z2471 80),(R Z6756 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3055,(R Z7797 u104 104),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3301,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1197 u88 88),(R (R Z4941 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1973 u104 104),Z5777,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2670,(R Z7086 u99 99),Z2670,Z2670⟩⟩,⟨⟨Z340,Z3498,Z340,Z340⟩,⟨Z1396,(R (R Z5019 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2188,Z6228,Z2188,Z2188⟩,⟨Z2820,(R (R Z7507 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3760,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5112 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6524,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2988,(R (R Z7670 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z1003,(R (R Z4766 u14 14) u78 78),Z1003,Z1003⟩,⟨(R Z1762 u97 97),Z5338,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6817 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3101,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z4865,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,Z5421,Z1831,Z1831⟩,⟨(R u113 Z2557 113),(R Z6854 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3323,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z4966 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2049,Z5992,Z2049,Z2049⟩,⟨Z2736,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z406,Z3595,Z406,Z406⟩,⟨Z1424,(R (R Z5048 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2243,Z6388,Z2243,Z2243⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7566 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z894,Z3848,Z894,Z894⟩,⟨(R u29 Z1568 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),(R (R Z6600 u64 64) u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3018,(R Z7717 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1120,(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78),Z1120,Z1120⟩,⟨(R (R Z1869 u99 99) u104 104),Z5558,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2603 113),Z6907,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z286,Z3359,Z286,Z286⟩,⟨Z1351,(R (R Z4987 u12 12) u76 76),Z1351,Z1351⟩,⟨(R Z2133 u97 97),Z6038,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2770,(R (R Z7336 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3644,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1463 u76 76),(R (R Z5069 u14 14) u78 78),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2270,(R (R Z6450 u24 24) u88 88),Z2270,Z2270⟩,⟨(R u113 Z2927 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z933 u81 81),Z3879,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5190 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3042,(R (R Z7773 u99 99) u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3261,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R (R Z4927 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1943,Z5671,Z1943,Z1943⟩,⟨Z2654,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R Z323 u39 39),Z3430,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1381,(R (R Z5005 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2176,Z6116,Z2176,Z2176⟩,⟨Z2786,(R Z7492 u99 99),Z2786,Z2786⟩⟩,⟨⟨Z555,Z3710,Z555,Z555⟩,⟨(R u93 Z1490 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2972,(R (R (R Z7657 u24 24) u88 88) u99 99),Z2972,Z2972⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4741 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1749,Z5234,Z1749,Z1749⟩,⟨(R Z2482 u104 104),(R Z6770 u99 99),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3062,(R (R Z7802 u64 64) u104 104),Z3062,Z3062⟩⟩⟩,⟨⟨⟨Z177,Z3305,Z177,Z177⟩,⟨Z1254,(R (R Z4946 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u103 Z2019 103),Z5788,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2674,(R (R Z7095 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u103 Z344 103),Z3510,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1403,(R (R Z5025 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2198,(R (R Z6248 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u103 Z2827 103),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3764,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),(R Z6538 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2992,(R (R Z7676 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z1015 u24 24),Z4790,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5353,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2525 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38346 ok38346)
