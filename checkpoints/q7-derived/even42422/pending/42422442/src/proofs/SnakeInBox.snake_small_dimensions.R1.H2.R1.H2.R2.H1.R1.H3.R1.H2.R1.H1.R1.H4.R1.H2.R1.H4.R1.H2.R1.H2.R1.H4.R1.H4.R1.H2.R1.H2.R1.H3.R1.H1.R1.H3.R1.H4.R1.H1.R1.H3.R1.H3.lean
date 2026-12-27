import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s20686 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144014369366499382) (lf 286725) (lf 286725)) (node (lf 7046897713) (lf 864786792409727022) (lf 7046897713) (lf 7046897713)) (node (lf 59928820162629) (lf 936823496263729160) (lf 59928820162629) (lf 59928820162629)) (lf 1148555359906676926)) (node (node (lf 11476770955) (lf 16912449571) (lf 11476770955) (lf 11476770955)) (node (lf 3288702993) (lf 954868679756595264) (lf 3288702993) (lf 3288702993)) (node (lf 14430134423) (lf 7305793448880598712356) (lf 14430134423) (lf 14430134423)) (lf 3506497)) (node (node (lf 5704425491) (lf 786448) (lf 5704425491) (lf 5704425491)) (node (lf 1007679) (lf 1130500272620437512) (lf 1007679) (lf 1007679)) (lf 139652943757470) (lf 3219847)) (node (node (lf 121506572181645) (lf 9298077834343338311710) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559217) (lf 138001863180344) (lf 12953559217) (lf 12953559217)) (lf 130307900154029) (lf 86866653634590))) (node (node (node (lf 7158066364012550996100) (lf 109956397858883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1135002771931119662) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 7674512145478718750734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3383707)) (node (node (lf 112711552835723) (lf 10603446288) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 112163608428616) (lf 16308953267) (lf 16308953267)) (node (lf 778315) (lf 936845484885475376) (lf 778315) (lf 778315)) (lf 3457359)) (node (node (lf 954862087519248516) (lf 95667980976156) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575901) (lf 137998105378828) (lf 4362575901) (lf 4362575901)) (lf 1990887) (lf 85766403489808)) (node (node (lf 1573020) (lf 7527055302971760164908) (lf 1573020) (lf 1573020)) (node (lf 117111747322053) (lf 138001997692998) (lf 117111747322053) (lf 117111747322053)) (lf 13503584176538450182190) (lf 107213927071788))) (node (node (node (lf 7231862348606289805445) (lf 116553870327875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 105565196386356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395921) (lf 936826795603918862) (lf 53331750395921) (lf 53331750395921)) (lf 3391773)) (node (node (lf 81605370651179753903570950) (lf 95662746484752) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 936857581124190278) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 118209782145159) (lf 963856087936253980) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 1130533258775068692) (lf 16980091053) (lf 16980091053)) (lf 6778560549) (lf 286736)) (node (node (lf 810742502000967812) (lf 105564659515436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035937878814244998) (lf 7674476113383164837896) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68727329300533) (lf 95668451147822))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 112162400469046) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 6494001601647080685604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3359023)) (node (node (lf 26939175837705) (lf 918839882200645648) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558581) (lf 138552693194836) (lf 35737953558581) (lf 35737953558581)) (lf 16980353181) (lf 3309929)) (node (node (lf 253979) (lf 6641611579735509680158) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 1130512369261789222) (lf 17114341567) (lf 17114341567)) (lf 15503777959) (lf 954848888547205148)) (node (node (lf 3825524773) (lf 9372080991117006307372) (lf 3825524773) (lf 3825524773)) (node (lf 110514274869385) (lf 747672311913824264) (lf 110514274869385) (lf 110514274869385)) (lf 2056427) (lf 98962489499700)))) (node (node (node (node (lf 1138821) (lf 954868679756505152) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7527172397661583638574) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 7674485122781442850828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2072769)) (node (node (lf 7453250302387237781643) (lf 17046986878) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995961004) (lf 1144019866924728384) (lf 105564995961004) (lf 105564995961004)) (node (lf 999917328870719638) (lf 891802893152731172) (lf 999917328870719638) (lf 999917328870719638)) (lf 3227973)) (node (node (lf 46732801187861) (lf 6715326497336932417564) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 891787497707888648) (lf 1548459) (lf 1548459)) (lf 1585320401457348688) (lf 3441021)) (node (node (lf 10551960965571011592206) (lf 116558836432926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 16845176888) (lf 565315) (lf 565315)) (lf 139104127393965) (lf 86867861594142))) (node (node (node (lf 4630618117) (lf 1135017065582231619) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 963865984212058158) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 738668407972724750) (lf 61028197523471) (lf 61028197523471)) (lf 3244301)) (node (node (lf 112711552966797) (lf 810742494416699408) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 936845486496284720) (lf 1827037) (lf 1827037)) (lf 3244369)) (node (node (lf 2080563207) (lf 98966515908636) (lf 2080563207) (lf 2080563207)) (node (lf 8389107765) (lf 137998239203342) (lf 8389107765) (lf 8389107765)) (lf 1925315) (lf 107214061027344)) (node (node (lf 1351843) (lf 9371729710346070769708) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 114356189265947) (lf 117111747289221) (lf 117111747289221)) (lf 139654017663206) (lf 94568939520044))) (node (node (node (lf 4764852231) (lf 10939531342) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 12080234548) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027423944) (lf 738671709728833556) (lf 14027423944) (lf 14027423944)) (lf 3522845)) (node (node (lf 96217938911367) (lf 864790088797028368) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258007) (lf 1135023662652096590) (lf 65424633258007) (lf 65424633258007)) (lf 6510321693) (lf 3473761)) (node (node (lf 963870385950048390) (lf 116558702215196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 1130511268676403222) (lf 4362592303) (lf 4362592303)) (lf 129757741613220) (lf 138546787147792)) (node (node (lf 8412526040113556504708) (lf 9298077842039919706156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 666607515399782408) (lf 44535120453701) (lf 44535120453701)) (lf 69826975260727) (lf 13087653934))) (node (node (node (lf 139273) (lf 117660831187030) (lf 139273) (lf 139273)) (node (lf 7010555477762724118670) (lf 116560447045686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544200348022960848916) (lf 7674593222366639472676) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3391797)) (node (node (lf 10035389073414974177288) (lf 1135012667535654928) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 466999) (lf 1135024762163822678) (lf 466999) (lf 466999)) (lf 6510338127) (lf 3244399)) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 1130533259983028262) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 13087506460)) (node (node (lf 3288653833) (lf 9297969756748374245422) (lf 3288653833) (lf 3288653833)) (node (lf 14027399365) (lf 882780298319167496) (lf 14027399365) (lf 14027399365)) (lf 14020088513050675216444) (lf 13087703092)))) (node (node (node (node (lf 1138823) (lf 107215269396544) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 918829986730311726) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 738667308461096972) (lf 130306155323589) (lf 130306155323589)) (lf 3293443)) (node (node (lf 24740957921293) (lf 774704900767711248) (lf 24740957921293) (lf 24740957921293)) (node (lf 12886352044) (lf 9371909865326282195008) (lf 12886352044) (lf 12886352044)) (node (lf 1745097) (lf 1062939679261524004) (lf 1745097) (lf 1745097)) (lf 3227975)) (node (node (lf 99516339626117) (lf 7084324429206577840156) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 1130533257969762312) (lf 2056383) (lf 2056383)) (lf 942187) (lf 3359103)) (node (node (lf 12819095703) (lf 10603986974) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 891820483057057819) (lf 1614019) (lf 1614019)) (lf 1135037413930401964) (lf 1134993975838007326))) (node (node (node (lf 11074084997) (lf 112156629106755) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1135002771931267118) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 738668411193950222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3408145)) (node (node (lf 918828892453707914) (lf 94563234840592) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 13690847308) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 107759119401016) (lf 1827019) (lf 1827019)) (lf 3359063)) (node (node (lf 5838921751) (lf 9297978754052024352796) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 137998239596558) (lf 12953559221) (lf 12953559221)) (lf 8929278100447367282850) (lf 112163272884240)) (node (node (lf 1351717) (lf 9371756731943835041836) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 138004547862632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139654017630382) (lf 13087637548))) (node (node (node (lf 9597689991) (lf 138546787237955) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169894) (lf 138550545711156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 6493992586751244533782) (lf 1728595) (lf 1728595)) (lf 3473695)) (node (node (lf 95668115988618) (lf 864791188308672528) (lf 95668115988618) (lf 95668115988618)) (node (lf 100617327796375) (lf 1144031961552699470) (lf 100617327796375) (lf 100617327796375)) (lf 8389369933) (lf 3162467)) (node (node (lf 3825393673) (lf 9371909845535072895004) (lf 3825393673) (lf 3825393673)) (node (lf 4228309023) (lf 1130494776941264932) (lf 4228309023) (lf 4228309023)) (lf 7047274567) (lf 774708756574732316)) (node (node (lf 100617059360903) (lf 1144008871808450604) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 6125057697579801018376) (lf 57729259986953) (lf 57729259986953)) (lf 13798732086116386390070) (lf 864790095440904244))) (node (node (node (lf 109960357789828) (lf 1335392) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 7231916400593078714404) (lf 121510330671253) (lf 121510330671253)) (lf 3424567)) (node (node (lf 1204243) (lf 954875276826345488) (lf 1204243) (lf 1204243)) (node (lf 532537) (lf 17046683744) (lf 532537) (lf 532537)) (lf 8523604055) (lf 3228021)) (node (node (lf 10478020865789331144716) (lf 9371756724247253647390) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568176) (lf 96760781733915) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9224444023324234301610) (lf 1144000075715338268)) (node (node (lf 7046750217) (lf 7896026214343152943150) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 1071931485487300616) (lf 1663051) (lf 1663051)) (lf 2089087) (lf 864791188510081078)))) (node (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 9371864819434403758126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 792710503989641228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3449251)) (node (node (lf 81000833945388945089052676) (lf 10469212176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 138551351017536) (lf 12282405043) (lf 12282405043)) (node (lf 761931) (lf 7674638259462424887334) (lf 761931) (lf 761931)) (lf 3244363)) (node (node (lf 810733704834072708) (lf 6715398554930970476572) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056363) (lf 1130500272888872972) (lf 2056363) (lf 2056363)) (lf 1990885) (lf 3473791)) (node (node (lf 12953313437) (lf 9372080983420424912926) (lf 12953313437) (lf 12953313437)) (node (lf 1613893) (lf 1130533261996294212) (lf 1613893) (lf 1613893)) (lf 69826438324303) (lf 864785697394393132))) (node (node (node (lf 13221601413) (lf 13690830915) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 9372080992216517935150) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 7674638246268285353998) (lf 53331750412361) (lf 53331750412361)) (lf 3391763)) (node (node (lf 25840603766799) (lf 819750793317302288) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366241173652) (lf 9298113888429124780108) (lf 103366241173652) (lf 103366241173652)) (node (lf 1728667) (lf 1071971067906097208) (lf 1728667) (lf 1728667)) (lf 3539287)) (node (node (lf 118209782145171) (lf 9371846795140289593372) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 137998239694862) (lf 12685058221) (lf 12685058221)) (lf 7047258181) (lf 116561319460880)) (node (node (lf 99517413499013) (lf 9297978762848117375020) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1130534364192292972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 137455262646450) (lf 1144008871808360492))) (node (node (node (lf 10134610055) (lf 963886874261880899) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155303) (lf 864791190456238134) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 792716001547780118) (lf 14430150867) (lf 14430150867)) (lf 3457321)) (node (node (lf 44531361898509) (lf 12214255632) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465887019158) (lf 17046683726) (lf 104465887019158) (lf 104465887019158)) (lf 16980353237) (lf 3309923)) (node (node (lf 153935386165268) (lf 139648446742556) (lf 153935386165268) (lf 153935386165268)) (node (lf 8523341855) (lf 1130533259848810532) (lf 8523341855) (lf 8523341855)) (lf 7986798663) (lf 900805692213452828)) (node (node (lf 1035923583015338118) (lf 11543511084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 738665112659066888) (lf 57729796874249) (lf 57729796874249)) (lf 1040507) (lf 954862082686738484))) (node (node (node (lf 13422895236) (lf 138546787385411) (lf 13422895236) (lf 13422895236)) (node (lf 4362477615) (lf 918839882334961728) (lf 4362477615) (lf 4362477615)) (node (lf 65426780905495) (lf 882795691481956388) (lf 65426780905495) (lf 65426780905495)) (lf 3375425)) (node (node (lf 12013723795) (lf 139646433083408) (lf 12013723795) (lf 12013723795)) (node (lf 1007677) (lf 1130480481410842632) (lf 1007677) (lf 1007677)) (lf 8523603999) (lf 3252619)) (node (node (lf 10537312397) (lf 105563719991326) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047669808) (lf 1130512369932877872) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 68726792233005) (lf 819741998096760862)) (node (node (lf 3825508361) (lf 9371765740242601426990) (lf 3825508361) (lf 3825508361)) (node (lf 15772262603) (lf 7674728314962298044424) (lf 15772262603) (lf 15772262603)) (lf 14093884496544902398014) (lf 100066497658934))))) (node (node (node (node (node (lf 548875) (lf 900825483422752832) (lf 548875) (lf 548875)) (node (lf 7046832137) (lf 105564793733166) (lf 7046832137) (lf 7046832137)) (node (lf 44535388872717) (lf 936823497203253256) (lf 44535388872717) (lf 44535388872717)) (lf 2089213)) (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605713) (lf 105559559356480) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967038151) (lf 7674728330355460833316) (lf 14967038151) (lf 14967038151)) (lf 3522881)) (node (node (lf 3557007381) (lf 16912449552) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558540946620442) (lf 137997836550152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1585320401457348688) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 86867861684254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581245) (lf 138001997414456) (lf 1581245) (lf 1581245)) (lf 139104127590605) (lf 107212987547678))) (node (node (node (lf 872488965) (lf 963880277192015939) (lf 872488965) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 1144009971320078382) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028331806791) (lf 675618013189423118) (lf 61028331806791) (lf 61028331806791)) (lf 3391755)) (node (node (lf 95118293049477) (lf 1134993975837704208) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 13422411848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007711) (lf 96764003024944) (lf 1007711) (lf 1007711)) (lf 3539279)) (node (node (lf 1237015) (lf 9297942725255005323292) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 1130533258238197772) (lf 8389140541) (lf 8389140541)) (lf 1892547) (lf 107212852920336)) (node (node (lf 319523) (lf 783720898397323308) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 1130533262130511942) (lf 125907840344261) (lf 125907840344261)) (lf 13503516619794991923246) (lf 954857684640227372))) (node (node (node (lf 1105927) (lf 116561319460942) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9298023803242437673012) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 936826795738136590) (lf 53331750363153) (lf 53331750363153)) (lf 3440925)) (node (node (lf 81605370723237347941498886) (lf 11677319184) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508503) (lf 139651667968076) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 1062963868517335120) (lf 6510321749) (lf 6510321749)) (lf 3375457)) (node (node (lf 819742003734659206) (lf 10469621788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091037) (lf 1130534358286712852) (lf 16980091037) (lf 16980091037)) (lf 15906676933) (lf 1335312)) (node (node (lf 1026919682631049378) (lf 9298023798844391161900) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 6493893499862860808200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727329169461) (lf 107214061436974))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 9371864823832450269238) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 747687701855387684) (lf 1744981) (lf 1744981)) (lf 3457327)) (node (node (lf 44531361882121) (lf 105558351282192) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 139652204838996) (lf 3825655861) (lf 3825655861)) (lf 1135028616360984732) (lf 3195245)) (node (node (lf 221203) (lf 7379481342685233922078) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 936839987327189019) (lf 12819292335) (lf 12819292335)) (lf 130857387475110) (lf 954870333855924252)) (node (node (lf 2617548809) (lf 7527082325669036064814) (lf 2617548809) (lf 2617548809)) (node (lf 14027399367) (lf 792708304966385672) (lf 14027399367) (lf 14027399367)) (lf 2072701) (lf 107214464090164)))) (node (node (node (node (lf 1204357) (lf 963875879145463872) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 900815588220796974) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 6493929530858903093260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17047716032)) (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (node (lf 11879694508) (lf 116561118134336) (lf 11879694508) (lf 11879694508)) (node (lf 14430150857) (lf 8781541981979301953572) (lf 14430150857) (lf 14430150857)) (lf 3293509)) (node (node (lf 99516339626131) (lf 7526983236581629083676) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 1130512367248523272) (lf 2056381) (lf 2056381)) (lf 193520556818512) (lf 3473789)) (node (node (lf 10551960982613777399830) (lf 9298113863140357341214) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 138004547862584) (lf 581699) (lf 581699)) (lf 1135037413930598604) (lf 10603487262))) (node (node (node (lf 4630683653) (lf 112163272900684) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 117659421818926) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 7231862345302922264590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3162383)) (node (node (lf 774704907278172292) (lf 819749693805658128) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 13422559304) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 8707800048277673082928) (lf 1810643) (lf 1810643)) (lf 3277139)) (node (node (lf 3691241495) (lf 7379517370382741323804) (lf 3691241495) (lf 3691241495)) (node (lf 4094009373) (lf 1130511268139532302) (lf 4094009373) (lf 4094009373)) (lf 1925283) (lf 98960543219728)) (node (node (lf 1368227) (lf 7527082324569524437036) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 138002668781648) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144045712696983726) (lf 107213927219244))) (node (node (node (lf 2617434119) (lf 1335374) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810471) (lf 117659824472116) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712332) (lf 792714902036152340) (lf 1712332) (lf 1712332)) (lf 3359007)) (node (node (lf 783713206178758790) (lf 98961281417232) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 1144030862041055310) (lf 65424633159703) (lf 65424633159703)) (lf 6241820749) (lf 3490145)) (node (node (lf 963870386419851398) (lf 9298113862040845713436) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592287) (lf 137998776467478) (lf 4362592287) (lf 4362592287)) (lf 1892455) (lf 138551552344080)) (node (node (lf 1368103) (lf 9371864818334892130348) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7674512142180183867400) (lf 57729259987013) (lf 57729259987013)) (lf 69826975162455) (lf 1144009973803499566))) (node (node (node (lf 4899086345) (lf 14362001475) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879316) (lf 747687705076613156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424565)) (node (node (lf 10035389090457605750796) (lf 1144019866924613648) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362543157) (lf 138552827412566) (lf 4362543157) (lf 4362543157)) (lf 8523620447) (lf 3285391)) (node (node (lf 1269907) (lf 9297942726354516951070) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 1130534359494672422) (lf 17114325167) (lf 17114325167)) (lf 15906726059) (lf 1134992876326379548)) (node (node (lf 7046832167) (lf 9371756733043346669614) (lf 7046832167) (lf 7046832167)) (node (lf 13490495625) (lf 891787497708126216) (lf 13490495625) (lf 13490495625)) (lf 14020088513050138345532) (lf 1135006070465912884)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 7822338317239982850094) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 7231862344203410636812) (lf 114912724033677) (lf 114912724033677)) (lf 3318163)) (node (node (lf 42333143965709) (lf 783712100156669968) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 12885688384) (lf 1466419) (lf 1466419)) (node (lf 14363033800) (lf 1071946878650482724) (lf 14363033800) (lf 14363033800)) (lf 3293511)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466539) (lf 1130534357481406472) (lf 1466539) (lf 1466539)) (lf 106994141370981130044981282) (lf 3383707)) (node (node (lf 12819095695) (lf 1144001175227203614) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 1130512371275055172) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140) (lf 1144001175226966046))) (node (node (node (lf 13221568645) (lf 112163273048140) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 1144009971320225838) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 8781388847497343172622) (lf 1712209) (lf 1712209)) (lf 3457297)) (node (node (lf 918828892453707908) (lf 11543085072) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915996881045) (lf 1135019264605536332) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 936857579513495608) (lf 2056415) (lf 2056415)) (lf 3408215)) (node (node (lf 47832447049751) (lf 7527136358968959959068) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 1130533258372415502) (lf 12953559213) (lf 12953559213)) (lf 1876069) (lf 5235040272)) (node (node (lf 3557138469) (lf 7527091331768779194412) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172895966150788) (lf 138004682096744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1990771) (lf 1135001672419401772))) (node (node (node (lf 10134560903) (lf 138551552344142) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 139650057355316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 7674584207470803320854) (lf 5839167571) (lf 5839167571)) (lf 3490079)) (node (node (lf 95668115988614) (lf 900819985864507408) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015642742935) (lf 786510) (lf 105015642742935) (lf 105015642742935)) (lf 6241755165) (lf 3195235)) (node (node (lf 3825377289) (lf 10469769244) (lf 3825377289) (lf 3825377289)) (node (lf 8523341879) (lf 1130500274499485732) (lf 8523341879) (lf 8523341879)) (lf 7047274535) (lf 783715955829489692)) (node (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 6493992579054663139336) (lf 57729796874309) (lf 57729796874309)) (lf 13798700558169410289718) (lf 864790088998453300))) (node (node (node (lf 109960357789828) (lf 786499) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719405) (lf 139650191573046) (lf 3288719405) (lf 3288719405)) (node (lf 990909030104334484) (lf 7305703376888051138596) (lf 990909030104334484) (lf 990909030104334484)) (lf 3359035)) (node (node (lf 82814444134824463330082835) (lf 13690830864) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516157) (lf 1144052852273938528) (lf 516157) (lf 516157)) (lf 6376054815) (lf 3309941)) (node (node (lf 10478164980977407000588) (lf 819742000042917918) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806208975238779568176) (lf 96765278093360) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1941613) (lf 774706001822973982)) (node (node (lf 3825606693) (lf 819750796135940142) (lf 3825606693) (lf 3825606693)) (node (lf 5302231115) (lf 74774575775752) (lf 5302231115) (lf 5302231115)) (lf 69826975227999) (lf 900819985864613942)))) (node (node (node (node (lf 1335435) (lf 1135012667535679552) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 954858784151945262) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 7674638245168773726220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 1134992876326060048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (node (lf 1007709) (lf 792724800862027814) (lf 1007709) (lf 1007709)) (lf 3391821)) (node (node (lf 954848892909928580) (lf 7527055294175667142684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150015983770) (lf 137998104985612) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1876163) (lf 3506559)) (node (node (lf 1294492) (lf 6641611587432091074604) (lf 1294492) (lf 1294492)) (node (lf 97926681115943860034904130) (lf 1130534361507938372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 69826438324271) (lf 864785690951942188))) (node (node (node (lf 11074183301) (lf 13691805772) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 100067638165556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523123217) (lf 792711606722494478) (lf 44535523123217) (lf 44535523123217)) (lf 3375385)) (node (node (lf 43432789811215) (lf 864786790262095888) (lf 43432789811215) (lf 43432789811215)) (node (lf 99517749035156) (lf 117661435084876) (lf 99517749035156) (lf 99517749035156)) (node (lf 2056395) (lf 114357128790072) (lf 2056395) (lf 2056395)) (lf 3359067)) (node (node (lf 100615985488007) (lf 112160655638556) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 137998239711246) (lf 12685058205) (lf 12685058205)) (lf 7852630117) (lf 117653516083216)) (node (node (lf 125906229502117) (lf 9371765739143089799212) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 138004547928172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727329415253) (lf 864786796906020910))) (node (node (node (lf 11208351879) (lf 116554675683395) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 105565330604086) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 936831191234314262) (lf 16309199059) (lf 16309199059)) (lf 3375405)) (node (node (lf 26939175854089) (lf 1135007169977434128) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617260679318) (lf 1144052852273938510) (lf 100617260679318) (lf 100617260679318)) (lf 14832803997) (lf 3342691)) (node (node (lf 153935386165256) (lf 9372080982320913285148) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953575607) (lf 1130500274633703462) (lf 12953575607) (lf 12953575607)) (lf 6912794663) (lf 900827138327379996)) (node (node (lf 1035927981061849222) (lf 1135001672419639340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101424440460528091144) (lf 6494001586253917896712) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 2072827) (lf 954870335466537012))) (node (node (node (lf 1006739467) (lf 138551552344160) (lf 1006739467) (lf 1006739467)) (node (lf 3288719377) (lf 112163071557696) (lf 3288719377) (lf 3288719377)) (node (lf 12617996332616565440534) (lf 891802890870915108) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3408193)) (node (node (lf 14161436819) (lf 14227767312) (lf 14161436819) (lf 14161436819)) (node (lf 516147) (lf 1130481580922486792) (lf 516147) (lf 516147)) (lf 17114587351) (lf 3277175)) (node (node (lf 14832345237) (lf 918821190637289502) (lf 14832345237) (lf 14832345237)) (node (lf 1441187618913452080) (lf 1130517867491098672) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 13429788191944845590604) (lf 864780749256523806)) (node (node (lf 7046897701) (lf 7379562416274619760686) (lf 7046897701) (lf 7046897701)) (node (lf 13758980235) (lf 882780300735184904) (lf 13758980235) (lf 13758980235)) (lf 14093884496544365527102) (lf 12215148598))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105558351282211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897673) (lf 9298023799943902789678) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162573) (lf 6051171644292049518604) (lf 59928820162573) (lf 59928820162573)) (lf 17114833089)) (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (node (lf 4362477585) (lf 12885540928) (lf 4362477585) (lf 4362477585)) (node (lf 14967038103) (lf 882795693897973796) (lf 14967038103) (lf 14967038103)) (lf 3547567)) (node (node (lf 5704491029) (lf 17046683664) (lf 5704491029) (lf 5704491029)) (node (lf 1564861) (lf 882780298318929928) (lf 1564861) (lf 1564861)) (lf 1585320401457348688) (lf 3391869)) (node (node (lf 1302559) (lf 10603839518) (lf 1302559) (lf 1302559)) (node (lf 1581233) (lf 114354578456603) (lf 1581233) (lf 1581233)) (lf 139104127590573) (lf 954849988058832926))) (node (node (node (lf 4630585349) (lf 13422362659) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 116559910174766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 6125057700878335901710) (lf 44535523106831) (lf 44535523106831)) (lf 3457291)) (node (node (lf 112710479093893) (lf 1144001175226662928) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 1144024264971239496) (lf 1482805) (lf 1482805)) (node (lf 778267) (lf 7674728336952530599984) (lf 778267) (lf 778267)) (lf 3178833)) (node (node (lf 2080563219) (lf 9371729701549977747484) (lf 2080563219) (lf 2080563219)) (node (lf 4094074925) (lf 1130493675953225742) (lf 4094074925) (lf 4094074925)) (lf 1892515) (lf 86865915133968)) (node (node (lf 352291) (lf 95669054717996) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 1130534361642156102) (lf 125908377215173) (lf 125908377215173)) (lf 140203773485231) (lf 954870334929666092))) (node (node (node (lf 4764803079) (lf 117653516173379) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 109963242962996) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 7674521155976508391444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3473693)) (node (node (lf 81605370723245044590043142) (lf 1135002771930857488) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 30239992635415) (lf 9372081008709192351820) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 114357128986704) (lf 6510321741) (lf 6510321741)) (lf 3408225)) (node (node (lf 963857191810515078) (lf 1134992876326469660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 1130494776001740822) (lf 1564735) (lf 1564735)) (lf 15906676901) (lf 548880)) (node (node (lf 1026915284114751620) (lf 9371810775139363586092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575395639430) (lf 639585917635510280) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13724904574675183108148) (lf 11677319203))) (node (node (node (lf 1122313) (lf 1135023662652096579) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 100062001217590) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 7231871364596804927524) (lf 64327135043605) (lf 64327135043605)) (lf 3506479)) (node (node (lf 44533509398541) (lf 954868679756480528) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543159) (lf 9372081013107238862932) (lf 4362543159) (lf 4362543159)) (lf 1826911) (lf 3162479)) (node (node (lf 221195) (lf 7527055295275178770462) (lf 221195) (lf 221195)) (node (lf 12819292319) (lf 1130517866820010022) (lf 12819292319) (lf 12819292319)) (lf 1621353597059760200) (lf 85768349966364)) (node (node (lf 7046750245) (lf 810743595673223214) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614601) (lf 7674638242969750470664) (lf 114912455614601) (lf 114912455614601)) (lf 68727329366109) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 105564055797824) (lf 1335429) (lf 1335429)) (node (lf 3020251147) (lf 109962840309806) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939107644646129676) (lf 6125057699778824273932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3187075)) (node (node (lf 24740152582155) (lf 17047249022) (lf 24740152582155) (lf 24740152582155)) (node (lf 105564995961004) (lf 9298113881832055013440) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761493) (lf 936838889426518052) (lf 1761493) (lf 1761493)) (lf 3162439)) (node (node (lf 117108525670547) (lf 9297870667660967264284) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 1130517864806744072) (lf 1564851) (lf 1564851)) (lf 193520556802128) (lf 3506557)) (node (node (lf 10551960982613777399822) (lf 9371900839435329765406) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 138004682096696) (lf 614467) (lf 614467)) (lf 1135037413930598572) (lf 10603749406))) (node (node (node (lf 9463472261) (lf 954875276826345539) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 9298122879135705120814) (lf 97318390243469) (lf 97318390243469)) (node (lf 100948774286038799349235726) (lf 7305649321597894688782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3244303)) (node (node (lf 918820095354028164) (lf 864785690750451728) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93089501971846011145191444) (lf 138551887888456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 8781587024572645507120) (lf 1810635) (lf 1810635)) (lf 3391829)) (node (node (lf 5838725143) (lf 819740899323330588) (lf 5838725143) (lf 5838725143)) (node (lf 8389107757) (lf 1130512367651176462) (lf 8389107757) (lf 8389107757)) (lf 1990851) (lf 100060054863888)) (node (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 1130533262801600592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407344877742) (lf 11544059948))) (node (node (node (lf 4764917767) (lf 639043) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 9371909858729212428340) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712328) (lf 936830091722686484) (lf 1712328) (lf 1712328)) (lf 3408159)) (node (node (lf 86871016292486) (lf 12080021520) (lf 86871016292486) (lf 86871016292486)) (node (lf 93694038668630720082395158) (lf 117654187327566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8389369941) (lf 3514795)) (node (node (lf 1543675913) (lf 9371900838335818137628) (lf 1543675913) (lf 1543675913)) (node (lf 8523358271) (lf 1130533258909286422) (lf 8523358271) (lf 8523358271)) (lf 7449944167) (lf 139646432993296)) (node (node (lf 3691372583) (lf 11543363628) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 675614714654539784) (lf 40136939708425) (lf 40136939708425)) (lf 69826975162423) (lf 1144021519413788718))) (node (node (node (lf 598025) (lf 14362894422) (lf 598025) (lf 598025)) (node (lf 8781505959783715651726) (lf 12214599734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 8781397866791225835556) (lf 117112149942421) (lf 117112149942421)) (lf 3522869)) (node (node (lf 10035389090457605750792) (lf 13422362640) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (lf 6510338079) (lf 3482023)) (node (node (lf 1269899) (lf 7527082316872943042590) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 137999850307622) (lf 17114325151) (lf 17114325151)) (lf 16040943819) (lf 1135014318951071772)) (node (node (lf 3825524745) (lf 7527091332868290822190) (lf 3825524745) (lf 3825524745)) (node (lf 14027399305) (lf 936823494652919816) (lf 14027399305) (lf 14027399305)) (lf 16980484317) (lf 1144013269854871604)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 7305649320498383061004) (lf 130305886822541) (lf 130305886822541)) (lf 3326211)) (node (node (lf 42334217707533) (lf 819740897712504848) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 1135012667535917120) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 90167738957860) (lf 778333) (lf 778333)) (lf 3342663)) (node (node (lf 117110136348821) (lf 9297933718055750565916) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466523) (lf 137997837041672) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 3408255)) (node (node (lf 14966579343) (lf 138549069316126) (lf 14966579343) (lf 14966579343)) (node (lf 1663171) (lf 1130517868833275972) (lf 1663171) (lf 1663171)) (lf 1135037413527748780) (lf 1144021518340046878))) (node (node (node (lf 10000375941) (lf 13690830883) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 138550143057966) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 6494001589552452780046) (lf 53331750412365) (lf 53331750412365)) (lf 3490065)) (node (node (lf 1171471) (lf 1135001672419213328) (lf 1171471) (lf 1171471)) (node (lf 846776247694688404) (lf 1144026463994495052) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 114356189265976) (lf 1728715) (lf 1728715)) (lf 3424599)) (node (node (lf 100615985488019) (lf 864776895597117468) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 1071941932995690510) (lf 12953559197) (lf 12953559197)) (lf 7315726437) (lf 13086867472)) (node (node (lf 29140078338053) (lf 819749696624312364) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 16845275240) (lf 1630279) (lf 1630279)) (lf 7986913395) (lf 1135014320024813612))) (node (node (node (lf 11208302727) (lf 139648916504654) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 9372080995515052818484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933395) (lf 738672809240461334) (lf 5704933395) (lf 5704933395)) (lf 3522847)) (node (node (lf 9346855575561) (lf 918834384642424848) (lf 9346855575561) (lf 9346855575561)) (node (lf 855784546461073558) (lf 138546787385422) (lf 855784546461073558) (lf 855784546461073558)) (lf 8389369885) (lf 3228003)) (node (node (lf 1261038683465875464) (lf 1134992876326617116) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4228243487) (lf 1130512369127571492) (lf 4228243487) (lf 4228243487)) (lf 7986864231) (lf 864780749122306076)) (node (node (lf 819750800901554310) (lf 9371900847131911159852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 738665109437841416) (lf 44535120437257) (lf 44535120437257)) (lf 2056315) (lf 900818886352986164))) (node (node (node (lf 109960357789828) (lf 1597536) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416622125) (lf 9372080996614564446262) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 7674638258362913259556) (lf 1761367) (lf 1761367)) (lf 3391803)) (node (node (lf 10134659219) (lf 1135019264605519888) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 139654889193596) (lf 499755) (lf 499755)) (lf 8523604047) (lf 3162487)) (node (node (lf 10478164998020038606868) (lf 100066161770526) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 138000520904752) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68726792478765) (lf 878297595452440606)) (node (node (lf 3288637449) (lf 100067235512366) (lf 3288637449) (lf 3288637449)) (node (lf 5302214667) (lf 74774709993480) (lf 5302214667) (lf 5302214667)) (lf 69826975227967) (lf 954863182198366262)))) (node (node (node (node (lf 1597579) (lf 1144019869408149568) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 95663954706478) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 936825693676175372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3514795)) (node (node (lf 95118293049483) (lf 1144000075715018768) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 9372081002112122585152) (lf 16308936883) (lf 16308936883)) (node (lf 761883) (lf 936839987327336486) (lf 761883) (lf 761883)) (lf 3457357)) (node (node (lf 954862087519248530) (lf 7895990175650529263644) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575925) (lf 1130512367516958732) (lf 4362575925) (lf 4362575925)) (lf 1876131) (lf 3539327)) (node (node (lf 12886196380) (lf 6715398563727063498796) (lf 12886196380) (lf 12886196380)) (node (lf 97926681079912863791333380) (lf 138001863573572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826438291535) (lf 918841537910636588))) (node (node (node (lf 13221666949) (lf 1135019264605519939) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 9371765743541136310324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412305) (lf 936826793187803150) (lf 53331750412305) (lf 53331750412305)) (lf 3424537)) (node (node (lf 43433863553039) (lf 900815587817930768) (lf 43433863553039) (lf 43433863553039)) (node (lf 846776247694688404) (lf 13690994764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1663131) (lf 7674737355146901635140) (lf 1663131) (lf 1663131)) (lf 3391835)) (node (node (lf 118208171532423) (lf 9298077833243826683932) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 882786895388696596) (lf 16980091061) (lf 16980091061)) (lf 7315693637) (lf 6442999824)) (node (node (lf 125905692565637) (lf 864785691690139692) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 5239505895649074839560) (lf 127008023044231) (lf 127008023044231)) (lf 68727329415221) (lf 107214061289518))) (node (node (node (lf 13355835527) (lf 116561319559252) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 9298023804341949300790) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 82470351863830) (lf 16309215443) (lf 16309215443)) (lf 3391789)) (node (node (lf 44531361898505) (lf 1144014369366392848) (lf 44531361898505) (lf 44531361898505)) (node (lf 104465886920854) (lf 117661971955796) (lf 104465886920854) (lf 104465886920854)) (lf 16980353229) (lf 3178857)) (node (node (lf 153935386148872) (lf 7379472335485979164702) (lf 153935386148872) (lf 153935386148872)) (node (lf 12953575599) (lf 137999849816102) (lf 12953575599) (lf 12953575599)) (lf 16040911047) (lf 89620667285532)) (node (node (lf 8486322024707295297670) (lf 138550008840236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 747672308692598792) (lf 114912455614661) (lf 114912455614661)) (lf 2089211) (lf 963869282075697204))) (node (node (node (lf 80396297311661228071944203) (lf 139648916504672) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 35737416622097) (lf 9298077853035035983936) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104422856248672278) (lf 936838887815708708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 1144030862041055248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 1130485978969063432) (lf 516139) (lf 516139)) (lf 14967038111) (lf 3449251)) (node (node (lf 12684861581) (lf 7822338308443889827870) (lf 12684861581) (lf 12684861581)) (node (lf 12953575601) (lf 138000521297968) (lf 12953575601) (lf 12953575601)) (lf 139104127639757) (lf 900806791725080606)) (node (node (lf 7046733833) (lf 7527136368864564609070) (lf 7046733833) (lf 7046733833)) (node (lf 1053954476615417994) (lf 7674737322161552801800) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17114718431) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 105564055650368) (lf 1106053) (lf 1106053)) (node (lf 10920724719606016802824) (lf 9371810776238875213870) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 59928551661581) (lf 6493893502061884063756) (lf 59928551661581) (lf 59928551661581)) (lf 2089153)) (node (node (lf 13624270987) (lf 17046683683) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 1135012667535769664) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430036119) (lf 7674737337554715590692) (lf 14430036119) (lf 14430036119)) (lf 3195205)) (node (node (lf 5704687637) (lf 1144052852273938448) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 1130511267736879112) (lf 1548467) (lf 1548467)) (lf 193520556818524) (lf 3416479)) (node (node (lf 10551816850382935736334) (lf 1144001175227056158) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1597507) (lf 138002668585016) (lf 1597507) (lf 1597507)) (lf 130307497500845) (lf 963857187447791646))) (node (node (node (lf 1409392645) (lf 13423370312) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 9298113871936450363438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 6493992582353198022670) (lf 61028331806735) (lf 61028331806735)) (lf 3195149)) (node (node (lf 112711552835717) (lf 783720896249823248) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 116561655005256) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608356753915930) (lf 7674737344151785357360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211601)) (node (node (lf 3691175955) (lf 7527082315773431414812) (lf 3691175955) (lf 3691175955)) (node (lf 4094074909) (lf 1130494775464869902) (lf 4094074909) (lf 4094074909)) (lf 1990891) (lf 107212987154448)) (node (node (lf 417827) (lf 9297942734051098345516) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 138001997807686) (lf 125908377247941) (lf 125908377247941)) (lf 140203773452463) (lf 963864884029186092))) (node (node (node (lf 2617368583) (lf 117660831105102) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 112162266251316) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027423944) (lf 7674584206371291693076) (lf 14027423944) (lf 14027423944)) (lf 3490077)) (node (node (lf 96217938911371) (lf 1144009971319816208) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258023) (lf 14227767374) (lf 65424633258023) (lf 65424633258023)) (lf 8389402717) (lf 3440993)) (node (node (lf 963870386419851410) (lf 1144000075715428380) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 882787994900324374) (lf 4362592311) (lf 4362592311)) (lf 15369543845) (lf 1597456)) (node (node (lf 1026919682161262724) (lf 112161729380396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 7674485120582419595272) (lf 1646665) (lf 1646665)) (lf 69826975260759) (lf 11678277678))) (node (node (node (lf 1140924421) (lf 1144030862041055299) (lf 1140924421) (lf 1140924421)) (node (lf 131403384938639) (lf 12214452278) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 7305658340891777351716) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3522863)) (node (node (lf 44533509398537) (lf 12885426192) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543159) (lf 14362083414) (lf 4362543159) (lf 4362543159)) (lf 6510338135) (lf 3211631)) (node (node (lf 1286299) (lf 783713203023888414) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 137999850209318) (lf 17114325175) (lf 17114325175)) (lf 7449976939) (lf 10469531676)) (node (node (lf 3825606695) (lf 98967723868206) (lf 3825606695) (lf 3825606695)) (node (lf 13490512009) (lf 792708308187611144) (lf 13490512009) (lf 13490512009)) (lf 68727329366077) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 105559559266368) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 9298059828740921819182) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 6493992581253686394892) (lf 130305886871693) (lf 130305886871693)) (lf 3227907)) (node (node (lf 24740152582149) (lf 1144052852273938499) (lf 24740152582149) (lf 24740152582149)) (node (lf 12886352046) (lf 117660629778496) (lf 12886352046) (lf 12886352046)) (node (lf 1761481) (lf 8781587017975575740452) (lf 1761481) (lf 1761481)) (lf 3211591)) (node (node (lf 117110136283283) (lf 6715389547731715719196) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 137997836943368) (lf 1564843) (lf 1564843)) (lf 843877) (lf 3539325)) (node (node (lf 10671546511) (lf 117658348077086) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 16845291576) (lf 680003) (lf 680003)) (lf 1067481769849749676) (lf 13087522846))) (node (node (node (lf 10000343173) (lf 963882476215304259) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 11677728814) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 7674584203072756809742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3375377)) (node (node (lf 918828891447050372) (lf 918828887084204048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 139651399532616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 936856480001851448) (lf 2056413) (lf 2056413)) (lf 3424597)) (node (node (lf 3691175943) (lf 100066027552796) (lf 3691175943) (lf 3691175943)) (node (lf 8389107741) (lf 1130517865209397262) (lf 8389107741) (lf 8389107741)) (lf 1990819) (lf 105557613084688)) (node (node (lf 1466531) (lf 9297969755648862617644) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 1130534362313244752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139654017663150) (lf 11543273516))) (node (node (node (lf 4765048839) (lf 1597518) (lf 4765048839) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 12080382004) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027423944) (lf 6125057705276382412822) (lf 14027423944) (lf 14027423944)) (lf 3440927)) (node (node (lf 95667109314694) (lf 1144013269854748688) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 14362001486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820701) (lf 3539297)) (node (node (lf 3825393685) (lf 117658213859356) (lf 3825393685) (lf 3825393685)) (node (lf 4228309039) (lf 137998776565782) (lf 4228309039) (lf 4228309039)) (lf 7986815079) (lf 711654507528044572)) (node (node (lf 88859811120685952352403462) (lf 1135001672419491884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7674521149379438624776) (lf 57729796874311) (lf 57729796874311)) (lf 69826975031351) (lf 819754099167117364))) (node (node (node (lf 9195012228) (lf 786467) (lf 9195012228) (lf 9195012228)) (node (lf 8781505959233624260750) (lf 1135007169977778230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295802005) (lf 792723698129174564) (lf 14295802005) (lf 14295802005)) (lf 3359031)) (node (node (lf 10035389090457605734408) (lf 112155421147152) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 466997) (lf 16912449632) (lf 466997) (lf 466997)) (lf 6376054863) (lf 3178869)) (node (node (lf 1286173) (lf 98966650126366) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 137999850324006) (lf 1581121) (lf 1581121)) (lf 16040943787) (lf 1144003926019784732)) (node (node (lf 7046897703) (lf 819750794927980590) (lf 7046897703) (lf 7046897703)) (node (lf 936859236700815496) (lf 74773770469384) (lf 936859236700815496) (lf 936859236700815496)) (lf 1139548160517701820) (lf 864791194952532022)))) (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 9298077843139431333934) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 738667311682322444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3416479)) (node (node (lf 42334217805837) (lf 864776894657298448) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691405331) (lf 1144019866924875840) (lf 3691405331) (lf 3691405331)) (node (lf 761939) (lf 792724797640802342) (lf 761939) (lf 761939)) (lf 3457353)) (node (node (lf 117110136283269) (lf 9371720694350722990108) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056371) (lf 137997837058056) (lf 2056371) (lf 2056371)) (lf 1925349) (lf 3441023)) (node (node (lf 8191210140077751713934) (lf 139648580960286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 138001863475268) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 783720904101576748))) (node (node (node (lf 11074117765) (lf 13691543628) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 139649654702126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523155985) (lf 792711603501269006) (lf 44535523155985) (lf 44535523155985)) (lf 3522833)) (node (node (lf 17043571204107) (lf 1144008871808172048) (lf 17043571204107) (lf 17043571204107)) (node (lf 103366241173668) (lf 116561923440716) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056403) (lf 1062963868517138488) (lf 2056403) (lf 2056403)) (lf 3490135)) (node (node (lf 118208171532435) (lf 9298023790048298139676) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 1130534357884059662) (lf 16980123837) (lf 16980123837)) (lf 7852597349) (lf 116553870237712)) (node (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 16845291624) (lf 47834058006599) (lf 47834058006599)) (lf 16309182643) (lf 1144008874291871788))) (node (node (node (lf 13355786375) (lf 139651063988302) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510375) (lf 864791189248278582) (lf 97318524510375) (lf 97318524510375)) (node (lf 102158438002440724053245970) (lf 747680005273993238) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3326247)) (node (node (lf 26939175854093) (lf 100060793061392) (lf 26939175854093) (lf 26939175854093)) (node (lf 104465887019174) (lf 16912449614) (lf 104465887019174) (lf 104465887019174)) (lf 14832804045) (lf 3260771)) (node (node (lf 153933104447496) (lf 138548935098396) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341871) (lf 137999715991588) (lf 8523341871) (lf 8523341871)) (lf 7449927751) (lf 864776894858919964)) (node (node (lf 1035927981531652258) (lf 117659287601196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 7674584199774221926408) (lf 57729259970569) (lf 57729259970569)) (lf 1024123) (lf 98961281540148))) (node (node (node (lf 13422895238) (lf 138549404860512) (lf 13422895238) (lf 13422895238)) (node (lf 26941189365777) (lf 109964048269376) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426781003847) (lf 792723701350400036) (lf 65426781003847) (lf 65426781003847)) (lf 3350935)) (node (node (lf 12013707411) (lf 638992) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 16845176859) (lf 499739) (lf 499739)) (lf 6375989279) (lf 3211639)) (node (node (lf 10478164998020038606860) (lf 7527136360068471586846) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702576) (lf 1130511270421233712) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 68726792429613) (lf 810734798842003486)) (node (node (lf 7046832165) (lf 9297978763947629002798) (lf 7046832165) (lf 7046832165)) (node (lf 99740291179273090748661770) (lf 7305793433487435923464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 14093884496544902529086) (lf 963870381587324982)))) (node (node (node (node (lf 1597587) (lf 1144019866924638272) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 11677581358) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 936825696226508812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3547567)) (node (node (lf 112710479093899) (lf 774706000279355408) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 918844280381472840) (lf 12282388627) (lf 12282388627)) (node (lf 778323) (lf 91266444886054) (lf 778323) (lf 778323)) (lf 3359055)) (node (node (lf 954862087049461892) (lf 783712103512260636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 1130517865075179532) (lf 4362575917) (lf 4362575917)) (lf 1925351) (lf 1597475)) (node (node (lf 1573022) (lf 7084333445201925619756) (lf 1573022) (lf 1573022)) (node (lf 97926681115941660810297348) (lf 1130517868967493702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826438094895) (lf 94568939372588))) (node (node (node (lf 13221798021) (lf 1144026463994478659) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 7527136372163099492404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 7674728318260832927758) (lf 53331750395977) (lf 53331750395977)) (lf 3375389)) (node (node (lf 43433863667727) (lf 918829986595848208) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366241058964) (lf 1135019264605683788) (lf 103366241058964) (lf 103366241058964)) (node (lf 9224371956932425629850) (lf 936856481612562500) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440987)) (node (node (lf 118209782210711) (lf 9371864809538799108124) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 137998642249748) (lf 12684992669) (lf 12684992669)) (lf 7852564549) (lf 13087014928)) (node (node (lf 125906229436549) (lf 864785692898099244) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 6493884492663606050824) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68727329300565) (lf 963877534318641198))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 109963377180726) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 8781587010278994346006) (lf 14430134419) (lf 14430134419)) (lf 3457325)) (node (node (lf 44533509398543) (lf 900825483422728208) (lf 44533509398543) (lf 44533509398543)) (node (lf 855784546461073558) (lf 14227865684) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832738461) (lf 3211625)) (node (node (lf 237595) (lf 94568603549726) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 1130511269750145062) (lf 12953575583) (lf 12953575583)) (lf 16040911015) (lf 85767142006812)) (node (node (lf 3288653861) (lf 139649520484396) (lf 3288653861) (lf 3288653861)) (node (lf 13490512069) (lf 7674593206973476683784) (lf 13490512069) (lf 13490512069)) (lf 2056435) (lf 98966986031156))) (node (node (node (lf 9597722763) (lf 139646433230915) (lf 9597722763) (lf 9597722763)) (node (lf 4362477613) (lf 9371864829330008408128) (lf 4362477613) (lf 4362477613)) (node (lf 14430134471) (lf 90166933258276) (lf 14430134471) (lf 14430134471)) (lf 3473729)) (node (node (lf 1220629) (lf 14362001424) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 1130494775062216712) (lf 516123) (lf 516123)) (lf 17114587295) (lf 3187075)) (node (node (lf 14832345229) (lf 112160789856286) (lf 14832345229) (lf 14832345229)) (node (lf 1581247) (lf 1130533260654116912) (lf 1581247) (lf 1581247)) (lf 139104127639725) (lf 918821190502998046)) (node (node (lf 3825606665) (lf 864786791201767470) (lf 3825606665) (lf 3825606665)) (node (lf 1679437) (lf 891787499989942280) (lf 1679437) (lf 1679437)) (lf 17114718399) (lf 1135007169977540662))))))
set_option maxRecDepth 524288 in
private def p20686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1854002404f8ab6013c21283b8877f15741df4c87809235da634c0531add0afe1c982be98a706a46aa445b8bbe116a623c3951a3930be27b8d2897af0e4468f425980c2096237fc05b1a2903f60b580fc8b73177c2dc4219835a08620ecc1ab03b1075e0d581d687fb0e541fe418382ce060a0e4c1a90391071e0d481c6838706a40e141c5835207120eac1ab03a90eb61c883ac87670e441d945718bc215c2151c1af054511861cb8460838306a40e0419782d2065a2f7c5db0bdd16be19785ae87570e441d5469f80c61a7a1e1c3910785104e26e8ce2875f104c1d7468b86260c3c16b404b8d16321c37f8bd70096014c0248c2f1ada01ba345cbd707ce311a120cd590d1508ee11d83090481012e5eb804b00aa314c63486fe98a72f5c025805518a601346438c698ac20f9c685404b98a631a45eb804b0dfe361e1f380769ad715746854d5f9abe0ee266ec185033d323e2a18d6a991b0a3c66d829098fb014c0374c7586c63372623c07717ad1bfe64686ff03de31f237fcc8d190e2f5c6348055188e0f1c1e586fe988f31a463a8bd71b1e311a641c05500dd31d66348c7d029e314c6438bd71b2631d46c380771906123c6474d9398fa080464646578cee195a6c8c369033d363e02a8d709b1b00bc6994d8b80a201c26c4c009019d361e01983eb1a65360627d8d16991f2f5c029806f0016323429c8551028a063c6178d5d035636046bb81d90abe323a5ebcc8d17ae081463e4d858d8a1ab638386ac9b0719041b84471870a0682236c47108d90e7e1c4839e9b03096c12e8c2f1aee323a6bfc6570a2619dc36d46d38b46144c37387010da5346e2758d1a8dc71c043714d7b8a7e11942e246ff9af6320a315c6ff0c551ba637c86e89afb063c0a24d6d801235b26bdc03300e119ce3898673060535e619d831a9aef155c21483b89aeb149c2d64d73805e01c267dc1ab19f50ec61c883b09ae300bc0374d6f805a01ba6b5c391007235aa6b6c18f019935ae20a83ae9ad31c04369851283b706ac0ed46138c261a2a37ac6ff0de9359e0bc811a9acb0e140cf4d638ad216b26b0c2170635188e311807c9abf1a1c3474d5d9ab21a4a6adc4b1082d356636086e10ac912162428481097d34160c781468c5b018c68242dd8ab211e41dd42db85b60c3416e43c18df218b21dfc393077d0afe02e83c085770afc18382ba99f7018c67d414b805a01bc00880ae828f052c00981468b2b06a401b81c08b23165428b8590844f175c26880951a4e15e4113870b0cbf1bb432f4d578416094a6aac547039111b623684be9aa701fc0554d5186c60b526a7c0f50289336612985d919b1353608a82b89a9701fc05744d986ba136237ec2cf0e2e19c637e86709a9301fc056445b88b616e26a3c07f019935160d682110041350e00a853087730e2c1dc4d418356157c2984d138026344a69fc20f04d134f621e8aa288cf119c38486af8dfa1aba69dc39107d600cc1d84d39887a2b3a69bc3030cf21c4c339470586920dca30bc7050c2e34d63628506873b0e241ce468d8dfe1a32699c05300e134c61c4853907a60e72697c5ad041e0c6a065c20f010a032a059c0f5023502c605880090165348e69185069a5b135c1d084189a5705841a8812b031534a60b08355017e063259ac3491669349e19685790bd534962848d2386ee348636586cd0d011366107828704d904862ed84d90bdd047630c864e80f30474005812080ef01e400380769a3f00f41d64d1d8ada0ff268dc5090bf6346638886c28c7b1bf431e4d1786d6180212cc39304b1345604282610195344e00c80cc9a230a8418d4d0f85320b5a686c03d023d2cd619183768c03177430046f3841e08da372c6ff0dc9184e30986f28d6f2cdc59a84be8787151c01f83ae84b3121c1f183c28287063c0a1408982da022212bc25904ae0c6a325c6b70c95342e1c983c09a0b0e4c6824cff99fe192a684c59704d9186e216861b0ca11886310864a8e3315142c74143819a00640a146a18e321a82683c5690b5134162b083c083bb06ac0ee4d0381f2050a680c16f034133fe38986c2878b0e4c1e24cf799ee142267ec3930ac20f1234fc1ab0ac20772314c6f90c5119b6389869e8c3f187c33646878e021a1a67dc56103b51ac638986b099f318d4362461b8c361a8232ec7070cb9188631086c30a1133de66a86c48d6f1c4c38146b58d9a1ada30cc6190d6933d61998ce48cd719ac37e870899e7083c1354cf18a42149c2d44cef8a2a145c2d44ced8c8e1c32675c08b0ae63392674c31304dd339e0d681af06353396107823c99c7176c1a085890bdd16be2eb85ae99c3186c31980ea8c8319ec31ac7070c81187634080eb0c3a18d2334c7070cd1337e1ca8397097d337614c8cdb841e0ce418d46d182be13540ba45b199aa19ea2d7c4d50bd1034e2d7851f0b610346068801101a51a0e30f86828ccf187c333460d8c1a1b442894cd999ae17ea38cc6ed0e31335e38c86638dda198a330c7130cc13356383870499a719e4668c7130c95333e38d86538d9a194a388c7130e21333619c823899970ddc38887130cf133261a4832102be09d41bb80910d0205dc323c61d0c8d18c60af809102ee03ac32087070c610dee274850886f30dec17983788a1b057c264832102e9142e28684950a15331e173834706f1) (ReplayFast.packedGroup 6 0x9dc1134c2980b60752384cc290e11313e1ac84f90bf5311e2a281c48ccf094c333842e986703fc15c4665816a34220e1c5450385194e3298664986319841294c2d89a21a12615c3f3081530a6357846a984f07446a84c258652170c2f446b58d6a11f260bc29905710ec62a183b0982b048c16d45b18b6217aa157c329055e17a20ebc55f03ad304e38885fa9823078c64d4c0d846e30162a281c691af0fcc21748cb80b60082389c6770a051c2e1ac85f90e03333c0c646ed8b3e17ea335c10302e90abe33582ae8d4317ec350842e8dd7173c2fc46db839609aa333c6670d451ad635a871a8d9b0ff425f46cb8e161a7420541c18076070235fc12305b106060c084be8133016c04c46bd80b235f2353c05d1ad50e7e232839e808f016c02346a58a4235d2348c5470d210eb601c83ac8d2b151c01f83b28107020c623456f8ade0862348c03f0761120e00483fc88ff120c23f84be875f00e41d7457187f215c2315c29905b1189e2b081d88ab70154062450f85320d8c16c445b8a2a342a210c03100e9106e28a81c487c30ce467243c18a8e071a1c0c0551add08ae2a381c483bb08b40e24145878e01da078c051018b00c403740c3883612b4210409984ce157c0ee404784ce1af2019c36505b1009e0138055013200cc67e8c2c8067011c04c802700aa01dc1e3804b00de00cc0168c2b180a039461386bf186630c42ab8c68808f02640628c2d004e01dc02583c707d630c461580470d96297c61382011851011e02a8d6f008e3012040c22b0ad6020204cc04b013201dc1e3802700aa030c1f580f118ee037c6428049084a05146b78c16828b00a42018144848b141c30786c4828b111435386a50d0e1a3428740f1809210942a883b90d1a1b7407885650a72080463c40f19ade347204cc0c30092012c212802700aa01dc1e38d7107d635bc60880f101b2304c04c8c1681e30ba417882ef11ae238c465838105320ad2061c07707ce009c02a804b018603c452f86cc818701dc1f380c3028a009c1e3804b00aa35bc60a80d9008d051e150845a81e333f438040c5804e015467e408181020862061c3e71911011e36b84030c4d009e0238c25004e309c0f58c30808f01dc1e3804b008e109402480c307d603c2061c077078e011c025804f0d2a195c34883c10ab601242128027028e037c12280c5039e030c0958c4e828f009c63b81ef18dd030e0a380c4808f009c03b83c70096011c6308c6701be015c1f08c6d18d635bc63286db181a111438986d6808f012c03b80270dd60f1c02b83e11ade1bb402b8c7103d609140238c73190a305c03d8403018618ac352844498e331dc6388c0f0aa631dc634cd1f0dad051e0c28147039d31561b2819e9893100469846278e2611120a2c3e71901009e0138c25028a30c229fc367063505160f78c28804f361c03b83c700960fac0a28425009203c402780270d1e03643438627190a305c0168d6f0022004c62a8c910462052c05583ff02f23124015839d0a7e325262ac4010a7a0e6c1ce84630056359c6244627884a012463480f198d6319404cc5510a7235741dc4027828a012421283c71a2a013c34786910d2a189c1e086a90cae009c63d8c8518aa026460b80f1018a04ac0e740f1848603c46488401088903061c2828e813301ec0148403018202640c2816f033531ee1e3814518d3013c34686dd1a2a07bc63c85390ac90a2e1c28290804f013c34a86910782068c0248425071631a401381ef182105166448c6703de31ea078c2310515009e0298d6f182e01ec0608185028a353c0788c49004e1852286c6350a1934a629a85649a4f15741e24d1f8a720902649c6df0ac932061f58c8098db109c1e2855d18d931ce21383c50aba324a608cc7f182231cc63c4d1d98ee31c46398c0e8daf00a436b439f8a7e0e7a68ac5530ab63222671c05700e1313e6278c5503d6314207ec29b01f9322e02a80728d831b0463f8c6303d631ba639c0290dae15446af4a5f80aa1afa389c6a90d111c1e36e85648e03109c2128c8a8df713fc0cb46f987f60222287c39d0a1e0ee2376c0df01b2303a366c6cd18f51bae6448c6703d631ca36dcc0d0806319236cc55107711b5e2018d308dab297c1718a448d9b31cc1008c888d9710942118c328d831b0463b81e718d51b060f7820118c11afe12e86bd8abe07620a3c2c1028d18c61958630844f0cb4113414380b2050a1d7c391075d1aee028806e85bb0e2c16e46858bae349a0bac15f02e9061e0b08186831b05840c6417782be05da0b8c15f02e105ce0af817287370e241cd418b82c2062a0c4c1610311073e0d181ce87770e2c1dd45f78bb217da2fcc5d90bf117a62eb85e88bd7175c2f545fb8bb217ea32ac6850ca9192634286488c6f1a1431b46778d9a1b2a30ac6770c29184636086108d271b04349407d8dda01f234ec6ed0d391a5e37686968cb31bb432c46338dda18ca307c7070c1d0c0e383830281e71c1c07946238e0e188a34dc7070d35189638986248cdf1c4c33744578dd6115a355c6eb0df50fde37c83f68d531be435446278e02189a289c6db0a251a6636c85128ceb1b5c28946398daa144a253c6bf094d189635d84a68c1f1af425344578d56115a1fbc69907ed0c0e33a830281e718e4079407d8c4a01f2002c60f0009184630880048c2b)) (q (ReplayFast.packedGroup 6 0x380631a82831c01381e0d783148ccb313c3328d949c0b17ac676839e84271784109831a9c070ce40dd82b6943b13e450e44a5894a09426fbc0a91bed380633d83769bff0ce418d82b5037235126fec1bb0575338667086509bf30a4c3394df186aa06326f4c0bd1505371e0b5829b19b50e8e06483a2814b04440524d79986e30a464b4d7583620ad26a8c05b019d353632f864498cf05fc0548c669a2f017c0ec4a658216044401048718952060a2ffc33b1a9916e619c8313056208da01cc60b007237e22d8c27d145d00e63058a4f007217fc2cb85b10b7237641918de906ee19e433089d9145e082c1298649817a2b4a2dccdd90b2e0a6416b81cb13b228bc1a4820b166a354412845b18bfe177419c8597145e09f41a48b350cf219ec33085b1051e075c23045b185320b5c61981cb12a609440b3854984120c6a230ca2f14da07341728c96807300e46fc860a86130c4c18482b68747031c010416d853a16e201cc60b149e00e40b68573092237644ec85b10c920a644a9816710e105b63058a4f08c200e46ec836b0bba29941d18549091e06fc148816d1a2d184e309802a9a2f2b9c2718a6d026201a462c8c7d17c505b60df829905ae0744131816d1ae929963058a65149d2b3615b82b900760712532c5a50b4e00e46ec89d909060a742dc84b908ba2b9c4388a6d09c6331c098867b0cfa18d431e8db902b2254c07f8d7890e30dac2ee82d704c60c6c19d8dc712a516c61918a6d15be13342d88cc68bfb0b9c4da44e385ce29b2241c87110ea14c2230c039074b376455e822713b104ce20f83e9083900e601c81a10bba0a14191816718ea345c6eb84e509f637c41bb867919a226440c6818b14ca02ec0998acc862b0a6c010403980720dac2ee83a50b0e0c521d2c5a50b4e0dac2ee88751bf90c560d08181841e0ce40b384df0152336c11f82b1030500e62d285a7041e0ce41b585dd0bfa00e42c585190376150c15b82bb091e124418a8299053611840c0823704be0e94271811b090612fa1d2c44b0222067c0cb8c7d029201841f74181810600d40c0403990ea083c19c819d19b637ec14e829b037608fc1d285490576020c01c848f08c206060c0811a9bfb06746fdc33919b6339c14e85308c930cb426a86491b7137e66eb819e9bef137c0c14df59afa0af21fdc26b1bda09b210cc3f907f608626f9c36d033d299653280bb12e537c61a5834712e537be53280bd13e537a61a48de89bdb016c0ed4deb8506089a6f4c34713e5379e14e831a943b02e40c643a5874a15224c1c983143a02ec4b34983817202f44c14de599a60dc26f1c0390765378602886fa9bbf01540ea4ddd957a02a44a94ddb817613dc0c64dd9850627626dfc4d71b7d375e27f836d0c01375608a81829ba7169c2984dd184fa2cd2615c4371855373e04a80ea9b9b084c2b84dcb8d060dd26e4c33f015208f26e3cdb90c6a19ec6da4227864630b4113870f05fa371634183769b870d9418d4dc1850a0de20eec03703b936fe0d08339022a02a40c14dbd8d0636ee1428db49b7313546344db78b2e09426dac2f106f136ce29881d305ad36c6189823e9b5f0ac411f45bb8b7635a26d6c23b047e083c1474d7986760ae26bacd7903413546330867880670a640194d31812a330268dc5d91a3531ee2748c7a996315346944c2584fa35d21dcc04507711c2e27a8cb08cd713cc6a8445789f21c2a0b2c3270cd5058e1c7845681e7058c079407d82ca01f2311c1650c450fde1c683f68dd70cac69845f989f217e2236c3530dd50e7e197846c85bb1334612402b80560e7a026c04d05b907262a281c8845700fc1154c53807e314a698c4d31a6136ae14c8d4c8bf30d642fc4c33865e135431a8c3302e936a62668105065e05d2375c4f10dd5369e18f828306e1367e2698d9e9b4b13ac2834da38536232a2fbc4e70992141a252c7110bf617dc25282c70ce53686279812d031534662838d190bf1232e135826d00fe232a236c4d502ed0ec601e846d0761367e04981768df70db437d41c9806e08d40e445a18ace16826cec55d0b51366e02d8d469a87005c6a14d998b16029c2c644118a720e721eec3dd0821365e67b85ea882310441e14d7d806e35f2623c03b188d35ee01f8c468c27184c6bd4d638abe09746b14d7d8a8a08d40e2416d82d605b46be4c47845e311a1dcc3cd0771365627c818c9b27135419785ea8c4f018c3134d8f8cbe19fa324c6490e1e17aa6c3c6730d8535f628d851d004106760b38169033935de46188e71aeb09d445943bb808a0eea6b6c5691a81359e1268a109abf01ec06b809a9abb059c6acc169033531c62768c709aab0d2c1ba4d51825a0622698c09702ed347e1a382cd06ea19c433e456d8bc215b425f4d1d835a06ac1344d15899219aa684c137027a008267ec21504d933661c88395082d33061408cbf80d203ba658c20b017a32c2548c4e709d62a42658c27706ae167c66c4caf899231a264ac4c918d2324667c8506991310f42748c85899231a4640ccf90a1131ee05d843d031a31e667f850a98e7142c07586378c6e1b3a052c0a5030531c60c68c6d99fe141a634c32b012205da600c44d01852fa665f8c01079a33021ecccb117d20f64657446b88a611aa633c083097d1a162628cf70d091a2e345826a8db7082436d4c658416) (q (ReplayFast.packedGroup 6 0x57c2eb8db90c7e191432f8223036229b415b834f1bf1308e06089d89823082c5e8cbd102e1301e27e819697eb0ba4034815497e313f409f81968c8f191c38d4beb84ee2762329cd0f143a072c3294bd19a9a088a5e2c1fb1935264e1aa83571325194e329824e977f276c0488954952f2f745e881fb17c12a0e27f8cde94b302f407546418c820dd20c0c4cf03012806034844f14511a863508c7718222f9a350ca8303e207f463042b589ea1a820c0c10502e90306060818103420ad42708a9305e2060413880c1067217bc54983790cfa18f411780691c55259e1b4828e88c3014402a8268856b06040608461056a06046c842b5856a060406084619aba068427085db067217bc23083131402259c15d4a0186720ac454b446186720c6c11482b6856b060462a8339061a06040cf80c1034213842f782b7046a064c5008a2f08c2377c15a82f1177e306406a8be288c328042308e4314b12f0e034820694030a1413d8a00952f08d40c14a8397a607945ed4101867206e408048118a4614a42d445ab8abe16aa0c0c609018105ce0498172818303040c0835d1b21189e1978d9e84ab07fc10181e9193d075e2cb8c4e830303040c083611be5060612a818110220304313830d033e386c0348365032629640eb82e917e22f145f5842915050ad615a819f00d20d945f182e914b127ce19786d084ab20440c080c1033e0d9452c89f304e228041a281cd04aa2a5a4f9c181102203044f9836503262964500827b039a37a461a49f39022067a0b6c45d02d920461bf80c08f870d6427c8e09189d03060c08a930f86030440881ab0336059c4f980c1041e0a1c3e1819b178605bc40882b50c0e2fd400b805b04da33c46b683e11b92112c6ee8a6d00d20ba45f64bf5818220443e1819b041e0a1c5e18167056a0ce40ed851f0abe13646a38ce50b1637dc2dc897319b52f0e19c81bb1bfa259e0bc82368f8703041438811033205a40d5820f15de181c4b3826d0f8627ce43a8e188f87165c3e14967831e18ac06080c71022016c14382b50356083c6f6852312ce00846e3897380d2260a4b3c51f0a2a0ce46cc491f87962ff2408c0c110220a1c3038d0f15e229b44c883511bf52046060820f050e09a40c7881105ab0a6416a481181822bbc143819919e6165c30387c394da2bc41a9895315a637bc27a8c128dff014c6f04649865e135470240c18182060432486ff056a1f0c0cf829912e60a6440688111c660b623e1ca0104f630a46f48bbe8dff060432486ff14b2067c14c82d5101a204471a46ff8302192450080c1039a09ec72040e39786301c0718c388c930ce432480c1123e066c0b382b512ce0a6437f806913060c6c4b983390f860a647188d4502160ae24c1ca3316060804587497380be0b6237fc19b06720ad44b3829902ce09ec519831b0dfe260a4b3c1cb03aa30a402f897313e6259c03482e902562f324b9c27b18ae02e461189729307260c5dfcbc3187630da519cb0116ea08145be46498c9228ba514cbc3177e03645f246498182247c324829905b2030448f82b50c92017c09a81d90a4609ec034829902d20ce45f38b01191a0c6c6a281b903f62f4a15ac055056919260e58ddf03aa30a4707805f032e13f432489f3146628a403482e90b9e2fd2324c27b0c92315e5e18d791877081461d491f9a1e030448f8c5918ba315a6f7c4d5065e0ce431f87030da20e7c2f580ff01160ae42b98313047931767178a6c98b309ec5174c5793e6308e03482e917c5247e0608aef123e0ad40298c2313e6259c174812b18b2315c0f58c5c984709ec5368e3b1c81247e0cc82b500a6014437d819709fa37bc4f98a331452247c174813108da308c62c871501ae18d41cf4def84f638fc6f78e43839a39061748c969c7f30d461b81ef18750ad619c8d711ade01bc0dc82b5062608da71ec31b0976022271dc1cd14d938e62cf8ad29c6f0ac418d4e2f80d238ba66bc1b905750956541825519ae1bb271ac13b1c6704d471981a09c370ce464181b91c3538ce0b483391c623514010831b013a12ec0c780889c630ce40dc8111056938be0e682e917b9388e02981489bff181c5794d99837208e46cc82369bf7083c1348cf3016a165c2f88d94991b0a645f18b7505b20a640b4813b026a35c46ff4bf3805e0aea2f8cccf189d06061b7818115dd0f661b58dfa830317c417881a1054a00e41428e2306f219f431e807702ce2bc403485dd06d62fcc5f18c8d1c562f8c5558339045a08bc1588dd503022f2434a8adf089e11941ec45f18be2182a716c1230df538ae15d80ff02b9388e17885b1054a00e41478e228203028c11b40f3824e040407942558b3e0952714c13f05b1375626d8dd49c4f13e46954e2589a210142f547078c1a1c1a711c07700d22f8a710c0bd1c3f10ec0764255817a095270cc2991c0631d42ef8e189c3b0d1c17383749c3700bc15a4a31946229ba70cc29918ea0d8c2f08db28cb7024432d822303620aea32dc15f0cb619cc14982b89aeb35d41114db1867236c415a4dfb8b4e16946fd4e17811602540c184df157d37766ee843715a5338605d8ce09c2b06c415b4e138b0617ba708c5a71bad383e0eb8dd69c1b0c846cf4a31839a28c2376c4f50dd9382e10a831a9b97372c38e4da3861a0c4c6d14e09999e062a35fc6bf0315) (ReplayFast.packedGroup 6 0x2fc62db845f054505d6143835d066605d25dfc34d15e526fe1a689be96eb0a541708d1e96e70edc6594b718032002c05642af8b86133408382ae8213042467682dc95e70bb4320816495d30fcc21b842e95ab2bc471c8a2e8dfb04c437e4abf853e0b6230ec61d06f11c566688714952b02ec3354a3186ce1802514c007019d21ee1b28bf08e2b19e46d3408584ca021237ec3530b9e1bf4236466585a209a2267ccd10e221afc189866482eb083c1e087150c9a1992084c327099e04240ba4877868e0dd21e0c32f09aa18d466a83c08ccb0d6433243c1873e33ac2f542c78b2e0fea01fc03f078106560fb81f517dd03062d28dd280730b1c01c85db1452059c19e887b033e0da467384e1018221dc0c1810b022206542f782910c0628c4189826d04d215a4537c55f0b5128c601c8a2909c203044ed4877867a138443b85ee945321ec0d04a01800e046a4edc33d17a217ba4dac0b30571255615c803b056d21ee3048038832b065466f83a290ef05e46be82ba8f5705e415c45fd8022001c05744e3803a003c055445789f20d640c543a5867a048216ac3591b29075e26b841f096a11ca01cc03903ae030414842c5842a027c37c41d7870a00e20b8c0ff030500e60b881d700720b1c060819f058a0a6411383630676059c15c8111021605e416a851b15990b5601083a3042a38f2162c363035634740c782d4844f04ec613403983ae05c416380c112aa00e44ed8a6f152a0d1c6ec819f05ce369c33c867f0cde18cc11382930626182c56a8a3104d21bec0e581230599089e0eb8039152a29bc1a380c113b60b9c6d3867d0c7a19ec32e8dd916e22dd45b9819f063e21ec43b895502e20cec0b382c70636082410a8303186a306470b80ff0222042c1d18021186e03545f1815500aa0b1464b403992aa075c0b882c7018200e40d78313062e0a7414d819f1526376427185fd09fe38441d285a5044e115c2988973074609a437d805f0add0e9627f80c106260b1c1368a29074917f60eb860a89c703041638a9306460c4c14985fd136a1eac13481cb0c1638b468f403992aa075c0b8833b02ce0b1c06082a51632067c5498dd90bfe0ae415b8111021605ec0bc81a90a92138c30584ff0072337c34880710746300450044e389c62dd2518c0c113b60b1c05a8195146228a614d8317035e0ffc0528457074525ce08881bf05751eae14d81af0f560e8c08882bb006225ca4dfcdcb0bf525ce4df85fd00d20a145f1495583ae36441634701835a06ac13541d7858e05c419d835d02ce075c14c82b9056e044408581a905320b1c43a8d0f03a235c401089731c15075e0eb8aee8cb7313c1ac84f90e0117c61368d9b04d50b260fe8be283af05c40cc860703ae165c5368af1132208762f88e2683af05c455f8c23058e0d74303819905920c4c136826b00b6340c14981af065a175c19d887514da2bc44c881d706b20584713812b0e0619346168303157a137c0528da30306302c158821d18a10b260b88c23065a0b1c1ae833b0c0e066416445498a8a1632164c2b901fe0b1c536899103ae04ac31d8bf483af29b457881d7132105c60d08abf0182308c164819b14522efc4aa85490b2e0cc414c832b0c0e19445798ae90572196c27880ff05fa05c432385fa8a930b1c198835d05920a640cd8169145225546118abf0182152258cc5e11ac128a6514859703360b2414c8c2306622afc303865112a60244619865b15e22b9c38a82fd09e217ea514cc23033605a41648299058e0d741988abf0182254c2a4c2b9056e00ec048854906322c646a9826c8593308c55f8953058e0d740608a6d012228a41748c1883af1c440eb85d906a2058466887111b2a0b2405a8673041209b260dc13b026a0082608c3511bb52afe0608abe85930d4c27c85f90592062a514cb3514512fae2ef8de6966b00d401b82ba957f0a044ec456f8ade09b2514cd530156004410a8cfd0adf09a42af81da810b02142b740e39452038c06a80dd183528c66088abe80e31bfc03840a589be0cec05246639ae235bc0c142c7858e180c331499388b211cc2458c8e8bfb17f44df4663945e308c578870b15a5194e18f8376858f03041638a2f17d6198c146899313b62a541058349063e0ddc33c86610ca613fc1b68a311a1e18040e58db69463383c53782e71462325a4c9ca2f0cc603045f582a5152600e459a8aab0cfe01ac3198e2115a5198e30382c68ca70b1c322c607033d0b1e32282c70332182a328c3651c51115e0b38cdf09be20ca163c0c10c1627645178aef058e0d6c57882c70416264c13b865313210b1e536899315e20cb42eb820b04ee26440b080b9143a115c32686510606198c163824e8ca702e432946bf89f20d6466886be986b0cec04581791ae930a614c8dc2982310dc6e74225856e0c6c0d8820904492f4615b85451599086610c831a8c8b068430486448a93152432d46458c8a254a252c3570cc21292368c36f0341197e1a683768c8b19140d0465b86560adc15c81b101fe2f42322ca2f066203045f5865b05320adc15c81b101fe19144ed8bbf06563042322cbeb065e1b44322865f13b2024410582228cb703045178beb0662308c1058c2914de0d3c32d85d91bfd196e048832b02be196c07f81710c7e1914339865f052638541114c298416024419580c117d6)))) (q (q (ReplayFast.packedGroup 6 0x123c41341a380ca0f6c6f082051715016600780f500b22c3a07ac3ed00e901662ed85dd00ca01361ed83850c1500ae2a285330ab2000c0d18bb117322eec2b286df0dba1a1c346802b009a321c5a08b4d166603d402c86bd018a11d41dd8b10834714cc2ac838b0006159c0df8b97173a15942da86df0dba35a434681a3104a01346438b5f07da2d245958d1704b60f6a0dfc433076a000c25985db0bba12dc1d784890c16123c2468aaf155a2a9c55585f3099a140c3628cd505ba29140df8d33070a0f6a1d7c5670a3614cc2ac84330716000c2ea85db03520ebc57b8bb50b6a0f0c2f985f517122cfc01d83cd0d1e35a40d281a7110221bc2f285e71b0e140a1e6c311062e01346438b4b1662016407a8d4f02920e8c0ec82d6878716d42ee88871ad21bdc2e882e917110ebe2b38559071617742b286dd0d1a1b940268c87075e18342da8b4f167201641e185c7155e16841f68243162a07640f88b6c87872aa41dd83ed16290ebe2ac85650dbe1a1c000841107fe112a16fc5670e3e223443685c70e0d08ae551859f155d051625d84af083235f420b400385be051400183c706160c5c11583cc85bf000c0a283c706160c5c16f8b0b079608ac58342df80060f1c185831707ae0f445c9822b9bde00fa001c3c700062a5c16f41cf838e151411e4003839e0f1c1ea8b97078608ac6bd80231762000c29d8bb4845706a42a385bb1bbe2d9a011c4bb095e35ec6e9841c80070f540e78b970a8e0f1c1d78b21004637742ae8bb307ba2ec42b3822b035216ec5b381a3176e1a4423183c307fe152c01f82a504362ed42da85c500d61bbc378860d0c52000c04d43d5839e0f1c10281f107aa18b45af43d58352151c2dd8b5c85bf073c58381a90a8e16ec57f8657161d073e1c985e10632177c18885dd062e06a41c483d50a720f5c22d85bb0a62152c2ae84210086018402e8057077a2bf416f826f15f62bfc58b8b13059609340d189f113de27e40e785990b8e35fa210c3d507ae06a422d85bb078e10846f8caff0caf07bc581455395fe07ac580445b87aa0f5c1e382bf8a8a145429c8389057e116c021806100c6015c57e8aff16222c5457d85531bc62c4c2b3824d162e068c2da82cb0a26195c0e743d587aa2c3c1e38a9687ab0f541e3844d1755377e0f48b7c9a9b377c5c44b3f976a2e5c5db8b3f0b6a0aa2371c025189116ee2f085df072635322bdc6e30b7615ea6f7c69108de0ae2015c3cb005537a601b822d1a95379e29c85351bc22e625a1c15316850e76203839c9bc317842ed8de09bc717842ee8d9c9bc308bc2a44ddf82a22d2a6eec5e10bbe06a41c885470a610f365d08b97079a2c3a29bc5390a6e2e726ecc0550841184e481857911e50aa61548612830f0d2c18e829506e2061c33c4665862619921ecc5dd07b1375619983c098bb02ec21e8c5c8b5b0ce466d82130b59374e116822a9b9f0aac6264c37986e293a6e5c1b305de31ba21fcdc911da10fc4794dc9888611045504dc385de293a500c013140136de09583510a7d36ae14a86fc8ae315f42b8470985ba170c3844da786ae2f720b9c4d302e51bb61ab86ec9b470cec6d54d15864e3452465c7011195366e2638d969b330cec5328e070579365621f850a8c830c843204c1389d6304c2834d79865a17a26bac32b02ed19063208176994b32945f283cd194d358631a8da898af02e462b48a589d613b44524bc1869636825dec05f1a9d039e31a839f01160ce411e83131865037e05c8df081b7038c06d80d701be2f02072c0e701ca2ef26a9c011000e02aa6a6c5610a612f6e20a8bda9a3f0cf42f747138e261c6a609cc130d85347613b89c49a332f846504305861a0c1415b4d0389d60d346924cfd9a420de2519c4e10bdd0fee1a68d1a87b70f6c519429b86260a641fd410f8536043c15c4ced86763752675c06b02b530a60b48c289307132431843db930607fc1018b8884ab09541ed465f8646197a5f7c5450b2523c626284c311e12f865f281ed19312a3626384c315192f762758d1884ab09545f081eb04022f725f0c25517c2079c5f74cb38676381c15c82b70352299264dc4df082d31b62768621031127ee141827d0f2d23d626384c511e9237e46f828504f627ea46fc8df04f222f24a5c4c70992130c4a54c6b8c6a05da631c54307552f6e2a18de2952f015c210453f89da31b40c541fd8bba0a6429f41e383c6318c5ed81e503fa2a5a631c1e3040a07bc54b4bdb97aa07c463141e397b6078c0f081f9152d078e64f81e317dd2f6e63f8c6b03da2f621edc3db192e326c1028bda87b70f6c5f381ef17c50f6e0f881ed194509461ed8250991b131c2628a7c98c3334469548bb8676059c18acce7062a0c6a128c251133e0a0445d43db850a0f6a62ec4ed069631662848cff0319315e1aa8c709573131c26284c315710f6e13c827f114d09ce035844307b5094613d82731159061e1aa8161030d0926139820b04a1061e668866f0ce6061c12482cc945300245144c558012001c0664c51838e004c28c82a298770cfc6fb4a1d86ae2872267c363099d30de0d989d88387070c2ca8c530382075a61ac36f033d309e01d823698470c8c2f54c1984160c941814bf586820c6a1fcc3f909ae107c5fa841c981715142c540cf8032004c0674bf587421132167c2e3059d) (q (ReplayFast.packedGroup 6 0x364c1c88635073e022c2b980c3016210cc1c88635073e022c66a8d930ae6030c39840b1887a20aa04dc50700de13a42458842807f217441984d7007d011641384d502120114362848f00e601be037850680f70d341ba40738e7e00e43f1406f89d2139c4234063865e016631a8cd51c4a0e7a02bc84f009f10d441d40498806100432440458c6a33544f984650b5d00fe1ca839119b210642b9808b0c9100c62b4856b04d900ae28a851f0b1d00a61438dd4804b07dc01181fb1941008e65a81f319510006000803f06160c5c01183e91bdd008e000803f0a8e0c2c18b82b908de1a5469d802307b5000e2128423166d000600180010ac2018c316848f07890006000802516ce07b45c44025800207c41028b5c800700040128433028a00ac5d08003174608bc07a400380562e4c5d080250002000c2f085dd0dc61a1c10181f10dbe2de45b082df19622e92000c02b00022c2c5d08031008a2c74037802b00922e8c018805100522cb2022c057009d00a6012802b1726100400185dd00521b5c06c807b0d1218a4354809b008a086c5d28cef0389013e0158ba116f2156c0274053884e2cb2024c02b172614e40128433028a000c6be822f00922c745bc821b0052100c36b86890d0e18a436f8d5f165a013c0238ba50a9a1592027c1eb16c100060128433028a06a40008053009e2c442a2822f0b76154a02bc025086605140a5405380020e4c0128433028a000c2f083190bbe0c440d48bb1172e2c3c6be8545045e2c842dd853116fa100c5b3855d176609ac12383e7141100060278053004a000c5878b13160e14d41c48401162a015c69486df0dba1a1c37a8c49073600042bd85111be2157467d806305820f1423a85d3162d015e587854f162d014e0128003009e2c3c583854d00a62c0402b8af90dae1a1c36f8d2880af009458384010b2e10cc0a2800306320c440ee8de90a2a2bec2138a9f091e0f140318aff04de359a029c1a3009f015c0624045884e0f0a012c02b008a009402780f11741013e012802b174200940228b8903da2d9c2b082591a990096012804500a600ac0278ba5170608040f78072809f17842ee804f1b3a2c4a029c05300b101ce5bc83af16c1016601580b080a700946f183cc804b011402983db008a0164116854d00a6090415f8687040a016429a800306160c5c5c08025073a10440398b1a857f153429a80031925090602c85350006324c58380590a6a000c343839d15f209040ee422d80a600ac58580b1840a2e0a039c3ff045a02c43d5859480a700ac02783ed0062165c001831909660c446ec8d8b00e62d84596826f00a6093450588bd032e02ec4b1424187c60afa0d1c27107b501660158059174637845bc8ba104022e0a07ac20316f101660d48059176215146f085bb16fa2d9c0f480f1809e2c3a02cc0591bc2013c0d14059835203c42dd85450c5a0f9402c40f181e22d6c0f8804f01e903c60f5820315fe013e1f28a96808b00ac0d48145173e2eac0228bad0a8a08bc2dd8b7b03d62d92022c045172a2eac29c8003170e013c5d78cb10dbe1a1c1ce8b1f045a08045bd404f9756013c5c34045975605140018045163e01245d68b950a720e7434386df170e32c45d7804f840208140f78b7b161a297c5b240498bc2176c5f7404597560514027402b805605140248bab008a2c7c027cb87040a0804586814b16f501160158145008a01245d5804f175a1544001853904820e72027c22f16f608045c34049809201140278401080600ac0a285dd07ba2ec4591838119de0772027c049008a00ac0a283b50006101402783bb154203c41f7404f87ba2ec42ee804f04be034a027c3af16ce14f400185dd166233bc02781dd0d1e2c84343839c880b00ac0a283b500062a841f780310d7600ac0a28049080a0ebc5588425164e07bc594440580920e061c083bb8bc20c6418885dd0b52034c2af82688703011c1c08b5b040603c457f438183e207ac0788b0080930114024802b028a0f745dc8401076a000c5588aa1084a0fbc0788b36809300ac0a28423156200ac0a28045076a108c00183bb07ba2a8c1f784031646052c1c0804887bb17842ed8c0a87ab100c415404986320c44135804887771004558404996d22dfc1238a1e808b2e5c0158b95028a000c2a880451656012434986e107762ddc1178d2917310f0e20280d9088908be2f085db0a8a08bc2c94045808a2ddc1ddc201170101161dd8551000603c458380450db21a4c3708de70ac90eee0158b95084610945cd8b2b008e2d7c0f880f1160d012602484250db1052e116814a873b00a41ce40599622080c5bf402b877600ac5c7820503de2c5c02c8b6e87772edc015c02b009b01dc2ee85db009900ae01583ed07862ecc5878b89077607b45b343c387da00ac1e185e10bba29bc58983cd840a2e321e1c48f0bba176c30583ed00560f0c1e68b8d03de2daa1e6c5dd01a50f0e18b831105ae0c641e18aff16ba05441c28b451a0a09a21e1c1ef03e22c0a1ddc5e10bba29ba1d7c5e10bba0b7e12e85aa81eb2c446f08b008057165c1da802b0ac6176c2ee860b070a03d20d1cb8b040a2c4207ac3db00b300c41f68c8a805700ac0d485df0bc214c40078d430ab20e2c00185dd00b214dc0df81a301ea2c446f083da83471774001838b0ab214dc0d181bf85be) (ReplayFast.packedGroup 6 0x180c53941ed841e09a467281ed046d10061a68233863a13545794229845208cc18d43ed8a3e0a64290851507290fa6261850687c7114c273847a87b72f6c2f74003800632ca1ecc0031b310f5e0018e06862b000c18a43d5800622ea1e7c00314c90f360018c1a8183000c06043a380060e8a1e5c00307b10f1e0018e18876b000c4654397800635b21cac0031b650e4e0018d088723000c6a24387800635021c0c0030a610086001802086f711bc6864073898e13ac0394373899a1c220fbcd3706e507965a981e516b5077e0fb81df16cd07ae00081eb03ee2d4215acacf1456167c576422b84562832137c43d06f507e617683d683e3357463a41ed800615146b640f18dda333c61740b9869a013e1418652804b0a6435f400390ea000c40c804f004a2232027c04f0e8d015e1788374809f0d34275804f0f620a0c18f86531a461a0426186770a16218c24883ca809f0a14027841f1b4a142c261844300ae1d8c248875a80af10cc1f18056802f13246d28d21002d013e0018d00807f1434362401d863a09ba00bc32100f5000e3a38875002e182400184c71109005e0cc8769007e18244424003800621d42008017003a07b406683b50a1213643618cd10e22013c078878f0a121b0c6688393072e02e46368355024619ac3df84fb091107861ad862a82970d741438cf2809f000c2008017003a033426c81f1009e215c3e68c2f0f29013e0278783143a1ef2027c0d90dda1dd2007c4eb0295000e304800310ea0f3c027876d0f6a3224429400383c2003c43a802500060e042268199091e14020f0c44b001d06fe1ac8da081cf131c6bc40af870a31dc5f381f91945014e360805303e607dc0ef8c9e80a710940f08bc4809f0f34391400f801e14a428d839507220f6c64d86090b19003e28d800f009e014c0e2804a80a71824294851b0b1e013c0738cc303f632da027c05710e9007e1ab859f017a0ad2001c003003e12bc2ed85290a36005c00e858d019a0664202401f8a52176c28d85930002039c5ac8bb103f62e2a001c3930006007c0278ba3072600045aa8391172615042008ba50bba0e1c22683c7174215340df8ba6803f12cc1ca84010006000425785db0bba14a428d838707220e5c00f8b250d6e2cac2ab85410b1a2ccc2268b31078e06fc59d401f909e0004200842900060c2c18b801f001e11341f68b13171a0adc248811f1685013e2ed85290a361632001c4af0bb6177443a840107260e541c8804f082e15cc0018baf173e014c597842910ae214c3d084eb098e0cb46cb4053809e0e4425783950832005c00e8052800712bc1c88395009e106400b801d015e000c029c42109c5000e200800300a502be2ed84af07220e5402784170ae6177443a885710a61e8427584c7065a01ce30b85ea809f10041c985db10ea14a428d800f072200742c980af009e2e8c5dc8b99175a2c8c21183d4809f003c00e80af0002176c1c883e9009e012c5ca8073163d0fa6429882b0af21e8218cc31907d1014e2008393174a014c5cf4425992e079465144218332033220fc2f119f910461a98d1a880f0a040d98c0e81cf039c4424405801e0e541c8801d0156107a201c34906ed1006408802510e90fbe63586c487d3000411c432b99021baa10fc32b043e05da1f2c00106320c2c143823887c70e541c884df015210621eec28700e90f6e294851b072a0e442718419018613742c640258c0e191427f85dd07260e5c40c8025091e12243018827027e22143fe822f079e1a041c086771b2a20ea012c8190c8a0094260836d09fe05a42ee8523002e21b427383db0c0622142838323079e1b141c084db19aa218c2f582dd01ce1fa463a81d91a1d0f6e43688190ffa139c32280250982141c3678683045e180c442439d89920e721ebcbc119a635521e7c03f0ed10f3601f874a87971d1c221882687930f445fc43c58a0a1a7436443c3825a14fa1ddcd2106e90b7e21a8508804b05a416f4023804a008a1dac4e909da1e0a1d7c0bd15d10e76282839b99f234521c0c16709be337a188c4d708e502e60c68ddb01721ef216fc5dd15050afe0ae863d0cfa0dd2137c2ed06e909ae1a1818284b30cc460b4247867a0ae2120c29906ce0b62117c3231c3908b61ab8c1284370d345ee41f18e4e1cd4617872883db1d1c21e884e83bb1b140d1ccd505b906061b38d0e829711042844145864e2efa07ac28719e903c63c780b90f91039e41d85790f6101d61ae8d3e80e70884203879c80db3614234404587ae247a01fc03f078e005c0078075008a00fc0368393072201cc5fc8bfd07962fa2039c39300e60f241e98bfe80e70e4c1c88bf7079e2fea036c06d007d011602285290a46146c2968482808b10cc03980e70a161b1431a839f011633546c9857313e603fc1c881d70c6a1ce46dc87a519aa364c2b9804481cf00fc1e3844880e710cc039806f0a1501ce084807281b302ec16a40b18662026e14c8c32808b18d426a816f02ca06843ed838501cd00fe413803f0922218a01fc03f104e13540848073008a1424037cd610d89011627384e9091e211a01fc827065e135401f8045091e1244434885d08a6060408280498c861abc234404589aa01140318048808b135402280498d8a123c0374045886602c201fc827009210cc022803f09aa026c36280b199aa))) (q (ReplayFast.packedGroup 6 0xd1400a801b035e0ed200dc7f9002a21f401c87df101a0c743e082e104fa0dc433c871107c10056006834103d600541b083ca802b00341a082ae801b003400d8015015605f40bb81ad03be0abe0f5819e83bf0af40ef87a910921f04385887c83bf003400d8015015605dc0d68317068a022c157842503bd0abe006801b002a02ac0bb81ad062e0d14175862f0c661c4433f82af0ca61eda175c00d003600540558177035a0c5c1a2808b06fa0abc38e86830ca61e7c175879687c3212437687c086fb21f442a87cb05d710f425942bd801a006c00a80ab02ee06b46c841df8ef6138c40341ad86fa06b20ddc277017a260a00ac2eb057a06ec17581df07c206ac00a81a9068a0da41b6828d07de07946b886a0884b20343cc881d100e120c385817706d21eea1f7c3ef09d6120c4fd84250ea21d743858752884b13241908d25084a10f43cf44838eaa1e64644880687df1edc3b78c8910a90f860cf82eb85d606b41be83cb82ee066a19bc6c904dd0c9e1938d9e862f0a14140879885d705a42ed82ea837714ac292851d0a5e120a0d7c17706be06bc40a827d111213ac18b817706ca0cdc3fd41af82ee0d7c40a817706be0d0c261885f06ca06bc0dd84c5093a126c1a2827d06f21fec41b87e50cf6104c14a8c190f590ed61b487c6866f14243678683198d0c5e21e884a855f0abc42543158c6a1b142fb425f9bae097c37d42af8dda1f1a0f9c1f305f60aba164c4ed1a5507ae0b481ea857b05dc0d0426b898e141a0d7c1af0352045415e42058e22080627585fa83d717741b68ce683cb138413541df902a0b243a141bb837608143e741ad86fe06b40d581a903be07945be41df835606a40f581df16ad06b61c181ad035e0802179c1ad035e0ccc10042eb86be0cdc67342cf8b1608fa164c2830f5909b61708378846b0a5415741f383e60b7210ec7151bb5081617587ee84070c9c57941f38e1e1a0c00e41bb85c60b9c3e8417782ce176c1a18ce681cb0a5416740e386c6083c1368167067e0c6c14f82a103da0274051802081c323b4221843911ed036e07180db01ca2f1c0708c0882eb10f44e64075812a024c48b40298c2622ca001cd5d062e0d746e3820f0662339c66d8c750526080c04582c9046a33340dd8037076a165c1e5800301520284209831500ea05dc014895909d605d2014c4c9005213ac68d850905e60fba014c4c9040a1b140f9802914e9081628484ed114a09bc4c341f38d861b1466880291332241c6088ada82ef0d741078597074609a402f819709ca05d60ba84c9098e255a0bac5090d8a18d40ba8af5005225620bacd1b05e60d4c0bb892e80eb083c1ae8075074609a402f819709fa05d421e890511b20f8447f417595b2299c1f08ace80eb01d421e88a1113224140ba890280eb2b644a1898502ea2b5a001c31706ba083c11a8ccd0376080c6e38037076a0f2c2cb82c918ea14040018075086a25fc561821d14c101d656c8a67043a2612001c20f062e31d4101835d046a333401b81f3040a112c04e800308c2054c02f814300e9054e2888bcf18b6054c62245118a222f2c0a88c4c8a23053c0a68bec8a030d740cc8204846b080c0f9823505750e5e136839704d10f8617486fc859300e448042059a9202b42b74203862e31d4107835d040615bc1648ded0a3e0f8419882370a8a339c0dc8dc7074607cc10242c986ba0cc41078237040606e418b8c750ade339c1f08dc70746052c2b482c8898303b431b850884070cc4107823703720d7418b83e117d6339c6e3820303da15a41d182c9866207cc1f0820f046e1514102c2050b1617b40c1819a840b30ec0cd420389b2016c0a541f3841e0c5c198835d03e616e4100cd5d063507ce18b835d041e0cc40bc81f3199a0ac46ac831a83e713041ae820f006a0c5c6e383b50c0e33ba0cac901086a23da057c195015e07cc0fd82c883e72f4c1028c6e832b06540f9820103fe2f620f9c19518fe080c5ea419583e60652260c35d062e3574107833117d6339c01a8dc7076a15a40bc838700ea0e8c0cd4317862e0cc400082b688df09b438083a2815b004400380ac883f134c0498640880b175c266860e842f085c2b8404f809e14044ba404f94ce29b446c843d08de296c27484c1080a27d41b485290d861b3c28d87110d0629cc1a685fb0b2e007451d833b19da29a4261851114e2176c2708183083e013c4db451194da130429486cf0d0611bc52d851b14e60d3400e8a3b19da29a426186c519aa10144fa8c230cbe15cc288452994ce29b446c8523887a142a28dc6cf0d061b1466a840513ea11bc52d8a6d0c0629c42638c230ae636d4288c8d9098211bc52d8271050626dc19f8ce4880b299c53688d9087a11bc52d834904fa1444538850b0d861c4437684048a2329b42378a5b06460ddc286c6810cee142a280c46f19b9138e6ed843d19c1135e221850a8983299c46c846f14b60a1404588d914da10f428586c90c6632fa259c27d14b112be13a870488df11bc3038a7288df2364536819912ea182453884c714ce119606c845b99fe09ba222c63701d910a627383e8884f0064009800281bf13b406f4425864202447008d74884713ac261861705b9107e10784e90a121b3c34181670636236462e8975083e16e4210c2711b69107e51d8dd714e6105e1a6801c880b) (q (ReplayFast.packedGroup 6 0xf9e303881a878b1d141e28872833b09f40ce43c5986a375c2cb818b0a161b0c336884d07160e34274842a86030e3c1c6816109da091207ec45f026e042c07e42ff85f2216c265883085f3130c262882c831b214421e818c857f131c2eb838f071a0a0c12282ff1a4505361c7838d02c2091206bc14d10e6139c06b8761057e1d5c304876b098e141c1c4838b0d921a5c248875904e61c8215fc0d70da104161c7838d0a0e0c0436182f905ee189206bc14d10e6041415f83c5102e048c09880d707ce131c43088830686048430187451072162444587af069a0a0c32986810cee062c28543e789ce0f9c1c4838b0a0e0f7c364869707d609cc3968da30e550fae1f58da309221fca1f5c3df09221f521f3c4e707cd035e27384c501ae20241f3c7f507be0d9431587d881af131428386c70c7a04740458ced07ce0f7c39584c507be022c67685070d9e1a0c361866d0fae138c06b8db487cf022c67684db0e5e1f4c04a879b067e060c07f84d0823b131408e872f0e5a368c39583df863a0bb418043c5829a21cc08282bf033d0c061c7838d02fa0bfc1808244857f04b40cc84090f0a136c19a83c5030603fc6768777057e090428543c589ce022c08e877f01521dcc25282bf887a1e02120c6c70c7a134208ec389071a131422083c4820b21cc3b38105023a1e340cc8816831710f4426411d90e60e2c1c784e708f61864363850b0a0e131c08e86030e9210f4428411d829a218443984e707160e3c23d86190ece1c5c35c868311160d34236801d0616368c3f3410587160e3c273847b0d7219540b0811d03160c0408284c708ae062412084e50c12223a120c2bf048202ec3028850857f180c40d42418c121d220a6c405048205343b28789057e01a439e43b3868613841ed81e5007a0ecc2a18394857f0664279880f0fc20d3418e810705da0afa0a6c24109e2118c23a83890716130c20683df1722124c1f3814d16090f7e23184750926090420684c309e20e2c1ef814d8a0e0e241c7838b0d861b1435886ad08f6053423443df87be0fac584440d898613c42ec838f071a0912204c1990e490f161e28408848310141c7838b071a09043b287710e9e139c21486c31bae19b4358859708f6048c37d80b508621d7a120c40d094e09043c9887f09ce13341c7838b08ce10a43f686c30d6211ec091813100662002120c4cd071e0e2c269878909ce119c21487770d861ac423d8123026209043bc44d3833213342338389071e134c23486ad0d8a10a427987e089a7133423385d7071e0e2c1c684d30fa61f8419184e707d2091436186cf05fe1ac4341851a89a713cc27384d307d113ce01c873c89a70e3c1c5838d0d861b3c35886250d0611ec17f82f7024604c40a7837504821fc2253c38f07160e3443c888f0f22139c1f486c30cda1ac423d81230df6375c05a859708622142206c389071e0e2c1c684e10686129c27384c30c061e4c269846901fe060c1ca8199011615cc40f874d07d21b0c36286cf0d621a6c341847b081a053c41f837908260a0c3dc44d38d5a34d2253c60310fd10161c7838d02c20474279812d09a6101435c86190caa14440c58301094e130c43f880f0c0a21e2082c38f0716041228dc47b029e0dd20c6c791031a2142233c389071e0b742e18466831b02ec0c6411d89e6134c08e8bc089ef0c841768d8302c9120e14c8650820b120c359847a809313541c4838f020a01246d4418d87160e3427b861b0319144627c83590a223682271c38b071a10dc216440589e605841c7838d080a138a288c64f0c32134a280c861022a1f9a272c45703160d2c40f44e38d66134e1c7838b025a11ea268c06905de057217ac179184e047a0cec0bd069210f4274819d1a4a09bc17a8c310d8512ce1c08196894b142c31b8cc0893f37d41d241f7869a1764105831f03ed126614c8246803f109424c801e89370fb467c8326849f0d3c0e6827b049d1256268800e89070e341c7860e885f0cbc6cd437385ba0dcc386849f0cee0fa203fc26700fe3542213c4eb09da2632212c357087a106e2cf8d1a87df0d2413e8d2487db131400743d9863e340a1e7c4d30c61038e1868ce8801b003407143cd801a0fb21e3c00d07b10e8e00683ce872700341e640c1801a03021c0c00d07450a6e00683c68513003414d41ab801a0e4a0d4c00d07010086010800d801a06ac0d4805283d70b9c185400d85120dbc0cf836f001a182c36881eb06d20dbc2ee83ef052107ae1c2800d03d6182a144c385102907ae14483851aca07ac19f81a087df059c19f8ce685130e1414443e1898e09ba1e9c4c719ee0b721e5c33903f90036006874287770da40bb42d389ba17ba168c2d305a20c6a0ecc1a9004208541c8841b03b10ed615082d8872b0d0c519437d8016001c0a44315862a3452011c02300950dc61908d22830b061461a41bb887a06ea114c001045107e618e81f8808b0f4c022436b861a19921b0c2e31b550d16005842686330d6c687431789ba384a185c04f125d0bce185831885d716046e642bd8bb21292157c16718cd0a6e1b1839483bf0c3414d41af863a2dd20d6c609033d06761a48495093210bc33386a305ea37120bec3bb0a0d05de2ed8bf480370dac18d4015868e13a4692400d8bb600341a0801519ce0bcc0ce401586fe06840cf836906ca) (ReplayFast.packedGroup 6 0x96e03b80da847f0da4259423185ce0bb451e41c9820e0dca011c0230c1503de21e8ad88047067c27085db09fa059c1ca857f092a123c21f839508960cfc270848d01ee047c0c181c90462008a07bc44b067e1384246819f08ba13f400480a309a6060c01d84cd0326129c10780f7047e096c16d44cd832e259c06d445d89c2176c19f8167027e04dc09e8191090a1234266800907fa149c1518212847f13842ed833f02ce05dc11f82a30afe117436645138826182a253c463019e129a288c13d031e06ac280c3910df113ce26184c5156d139605181aa89c7083c19f82f5030612ac244848f0c5a1a9c67944d3814600be01781e4899b047c010809d03c9132e2128394894f362408f44958032117c366447b850a331a0dbc09d036d11ce1918d0287a713a421a83d2846b0b8c11a44638026001c08f40f782ce083c17a80f702ed1166172860907f5103e0b383a30b7208440bb44099a722b9a17fc15f04d106de0518020836b06d40db82fe87f72b9c47f8d3911fe1024547840f07f6275c576834d0a1a194a20ac10702b1102647f840903421054573445580d22fb220ac2e5082a104c47f840f151e34e40b38aed157613ac1a683ed098a3494367831d0d06292c663829b14d510e603482ef02b510962c2857f03511056573840f11fe28ac576801f159d103e30182e487f70fec4eb440d99e20a8a204c285151d10163138cf909290fee1418a8e85ff0bfc1c743ef81be192c16e43eb89da188406f43e789ea26fa1efc5df1a210f2e2e986ab06d50f160358e1e809301242bd4005809200121e0c0490c290e6e0248638871f012434c438d8092144a1b5c0490ce90bfe024861085e708441c942e595ce23fc69c8aeb05fe0c8c47f84c706d60b9417982831bd62aec567838d09d20f8469286cf068e1a0c027837905da0e2c52542f395d60bfc19188ff098e0dac172838f159e275c1f086c50d9e33543418c23045e15cc027839b15da0d34681801d04e2292c17981f0873708bc027820f02d20f2c52582ed1b810e3e19188ff098e0e365678a2b09d20fba17fc2ff151d03ce02485b50b7e19d434c86ab0c22174c22a80f28717029419d8299182e089c1a283a307020b121c4c28307b10dae17f81a08633371c63a814885ff2b9c303831915d60b9447f819905fe000c1c482ff050e0ccc4a783c10d8a0daa1bbc2811b950c663038aeb05ca23fc18c819906ee0e262218a4b129e2aa4084849115b90dde263837712a229341cd836a86ef13ac28486c50c6a292c68a894e863334e40cc833106320bfc1b586c50d9218d466a8c330cb20e7c4f98d9306260a6404580ff0ae636c411e81b104e228ac53582e9039a2f0a1b5c4c707c214242758ad085ff275c17f84eb15d90c66263891d12a210944a0401f887a007a172c2e5033d0c06024832d06b2131c2848d1b0d861b14668871119aa03642fc8d790bd616d42aa853b0aea1b4a17fcc95129d0be61e086c485ef02a407a42e585ca181c57642e595ce0e14575898f05ca131c17b8db714d50bde27584c7099e1b0c28342e5931e28ac0788ace857f07845de831882bf03e40af421d869a0c7c37682751995062e07c828707ba0dac0afc05f029101b621a859f07f5000e1438002809301b4680860702be01b430482bf043a0124433415f8c120afc17b887300da13241c7838d0bae057c122846307120e2c0c5850b0d921a5c13982e485ef21cc03684c9071e0e342eb815f080a0912172c87309d2139c1f58844857f0874447836f07cd0876439806d09920e3c1c685d902be13ac12241f3864206361a68056829f375c22c84ff08121bea0a6c0ff03c9047617681f2820b0bb41a5821c81af13f40d5819680db035c3b383c510e6053403684c709d617641808105098e141c364869707120e2c0cc872504e6123c3be4105898e01b427583890716141c3648697020a1cbc139848f1005041626382f880db131c27585d900da1f740a7878703320f7c405406d8bb213ac0c6882f098e0c0428387870d9e1a0c036885919da0664045811d045e202a036c4c7067601b407f8199101604141728c170fed06362638389071e0e2c1c6814f0f0e1cec122850705ee1b2434b82731046124442c806d033203fc4058c3b057e1e9a0a7c4c70601053606b886b029a18243b3814d078a21cc0cc879106b206320a6c3c510e613ac2ec8767029e206c17f883d098a05341ef81050f221fac17384830ffd0bfe1a684eb0bb20bfc43283890716122c41488510872142c364869704e61d2217fc38f071a130c1f4806d048a1b3c07f82f70d0630ec1bb87b305061d220a7c3c510e61d9c0a7881705fe10340c58732881b10f43a242ff85fe118c28586cf0d06105c28042ff8a1603fc36286ad10c20e241c784c308d10be627582f10209053e40b876710e60f140a7840d03ca13842ed84eb0bb2059c1c7838d05fe09141ca838907161054207847f1721053e1e288730ece13ac2ec8389071e0e2c1c6848d05f20ecc122810517222cf4243814f168d0bfe26182fe831b06343a442ff8e6e0bfc61d87a3063e0d3414183770d0219dc285843d108101b61c4838f098601b41f4446788b2136c24583a5022a33b46478472881b0794270899307291026244848b0d4d1016274873287d721042458820878b222c1e28607102d))))) (q (q (q (ReplayFast.packedGroup 6 0x15600c800b019e035a01ec03d17c207fc02e40098012008c303848d091e033400180790336357403b844d008201540c78152808b02bc348804480ab0a1c43d8054819b00240cd800900461234247811b089a01041c28077019a033c51481410329079e6c985eb03ab0ca4494411b891e0024246844f087e07540678a290236063c03b815283ab008c247835f09fa0e1443d8197027a01dc0ea8254839f0a1c1078333181a03d20d1c0df12d1050e25c83728283063c0cd40cd81b6029c050819b06fe035a004c0230c12002202ec1e717bd01561ae833309b20f7402a8cf119de2c641c3405586ba083c2b784d900261032004c0230c0e0024001816d019a034c0a08199015230ec05282eb01a2042c2dc805d1c0606a4247844d01b60ef402a8562828306ac004848d1572008c00186070332068c4b482a904ba048c0f040cd870a008a007c23d0a8a08da004c023066600240548c3b070a003c10780f5046e00ec602400f8012008c0cc8385187602a424680d108c6123c6b9844d01b500260078247091a0022043c1d102820b6a004c44b0356008c043835d050e083c19981ed1a260bd400484610282054a004c20f019a351c00481cf046d021e55c81ab0046181c0a18597010e13b428486c319a234ac027408795720c34043414386ba0a1c107833309b217c40a18d1309c60bd443841ed841e059c199835d07be0a1c26c83dd03da07440bc81b71ade04e40a94373896e2fc418d430d8822013a007c48d001d0aa627685090d86334463684570176288a12fc4c7098a285a12ec4ed0a121b0c6688d2b13f211944f741a38356037c1f584c7098a2b0206fc985003e265a007c0230c0e091c0078a251572037c0d18465144207244f241a39432288c51c83d313d5037e4b581c912c1003e123800f08822b044bf8ab707de291a007cab9048e008c30383eb1572037c4bf8087001e1b144b781a31329037e21385090d86334406f8988848f066401141e9820e090428241bd869606f20f1c1070a0a0ab430f86ce837b09f46f280de80df01bc1f441b9887a2a120cac11b02a5064612389550165047e1a383491171044627483f3086a10b2061c27d0805026610783ba811300dc6a4407f80fe23f2043c98d12e207244cc407f913a233c08489068047008c0d0405d810e0284010405b91ee10d4479401b8bba083c00d403d97da32740f48ca0804712340cf8089004600f427d848f01c2113403f848908be065427d807f091212d4255844d01c21bec2ee833f02ce030c02e8bd700b635cc02288ec8113067c011803d0bba0cfc0b3860306da04dc1b9813d1bae123c070844d0a161b143678cd50d0602246c6811f02220e4418d80ed046e02640c8411f9b1a121c09e813f026e0db41bd83b1031e06e40228e0f076502260118487091e04f409f8373026e00f408f84ad0286022466b8c3b01c2142c36786830d8a33542268dd706da180c2ee833f02ce0ec40bd83ab0372383c03b840e8373083c2b7807704e201141bc82e711a505ee28a85190a2e0a8c697403d891a00f208fc33f061a060a06ac4ed18b1030e27d81830956067c03f848880e3307c60180d5188500f60cf848f007a01062218d3c807b123c011844d00e20dcc6eb833f007a010434a8c631b5901062478023089a01c42438481031e01dc6eb803d026e04fc1b9836d09f6177402280db0082030c12e8e0e80830dcc06d8dd7026e04fc19f8183095a022402081b9037a0a3c06085b3023e1b545f680d51839047e6108c41187a0aa461f40c3867e059c0bd84bf0ada0ff40048211023e03b40f1403d826e0dcc61d8511031e363401e803b01b6030c04ccd6303c501c6247802300e2067c03fcdd70d4e1bea038c48f0046026405480a3075a123c2248dc9033e13ec244845f091e375c37d8071047e01fc207409989f6122422f84b50956123c2ee833f02ce060c0cf836d1bae1bec226805d03562f5c02d8d73008a0264253825f09c502662418111013208fc1d9405b8dfe016c064840f808a0ece14788df1a3106561b98179036e1bfc0a9410189da25ea011c023120a008c289860b076604042338195098a23ca0cac4eb11e6103c3408677032a14220edc2a30a42076a080c1010766008c28988f11b4a1b3c341840f869a007446641018766008c28988f1033e03f46d286cf0d060d34609859711e60f24210820f06d2040423743c991ee01b446143b38046239a02bcda50d9e1a0c1a6832300ad0ec647288e905ba2322186c373033d06461898dae82a3161c2c081a8810f140401040238a26008a02ec41907621072028ca89017a281a011c19f004603f4043809d0146008427e8191047e05e4045848d067e123c1d684491b92054405a805d00a231cc02288de84b7111428541ab887a11045584151832e0c3415c40ed800238da043c0230322067c246860b02da03f427e84e10766079468f8111084a08fc2478447087e06ac0c980d3010e0ef402d8562810f034c05a850b0d9218cc0f284e10bb6059c1d18d73081e021c138847f01da01141158c5f02a232e20d5c197060a311c12d41918c16123c243819f06e6064409e813f091a008c0b783b303ca103c6b9844f087e09c428586cf0d06011453b81eb06f101165f48045079232f2044c13d03560e440444373813a1392011c5130045) (ReplayFast.packedGroup 6 0x19e0cf800909da131428486c519aa182418640058486110427686c90c661b1434d86c30cda33442628ad9110e277c1f98ddb01762ba4088809505fa062407485570816188c094812500ce16843748004869f277c3428af4864f35c415c4321886a261214bc6851381097e0b286eb135d09261a781cd049108de0cc899880db0e7c37589e08047008c11b806d0c12097a036c06d046e008c14b860714310a5e0368237064222fc14b8022864301b40048237134222fc48d8c8914210a5e0cc896508ca284211bc321098e01b40118327098e08dc00f8609156503ce079829707810c86036802300b60c843038ac286430d5c1908d1a864f181c3048ac48643167c558406d80b601b204bc199114101b604b8321064e01b404a8a35008b1314022406d8642002404b80230c0e01b2193c32100122692190c09700460c841938607065e319457a432f8c0e0cae00489de864f0c8430389048643002426284eb0a121b1466a830d07d60aa41908c65190a06644ab432193ba10140cc8912861b240c61688b280db01b446242eb8a161b1431a82ea85eb22ac34288da85d71bac342889a85bf241c61688b68567167c4c242a9932a30b44af42a78d8619b40d541d5865e0752146c55f1a2d025e304802280eb01d444e8097116d037e50e80de84f30c7c19189c884cf0a0c1e7425d867a127a0ffc4c505bd06ae21a81fe80830104070405b8356016a076c2b301d9091e2f182e483cb002422c418786c60f32024c53b009105fe1708186815f0e1405740d386d211ba068c4c7064605f2011c0d10046034c21e88f281b70c8c190893c81a706ac47740d1804610d422088f680b30cbc02c86c4810700240f288e08047008c0cf406d914e22fc0bf88c6808b1a14616857909421b2a017cc8d14fa2a7449b89c309d60caa011c083005e01b402280231432285c12f834d09d614243678683003a08bc4f1848313d9008e0118ab5156609e4068402389d2008c0698509098e272410e8ac481a71b0c36787110d061bb404289ca808b01b4041802f01a6285c12f8a1109d214243678683045e27b40228a130392120c4f140d380da020c0178023156213a406d84c70646034a06dc4e90692272418f82751a4a123455c40d38692349413a89c680db020c017802301a601b406d89a3144628840bfc4eb0d09036e26284e905be1b3c34180db0d0a08bc4d4899d069a00741b2813f0c56266a06dca39051a0d3400e848313d101b6262806d01b6099c28484eb02fe23e206dcadb01b6273a069c023005e020c12380d3134628846f588c081a7131427482df0d861b3c336868301a60a34342825c851b269c4fb831f1c39091e011802f0106091c56b850b04cf1b143678cd50d0630b46e888b0848f1314274824705be0c8c18f86c30d9e19b434188b501a609f466389b884bb08bc4ce42478692131427482df1a4a1b0c36782750cda1a0c069837505ce26da115c22f061507f613c8db48107020c017802303fa28545618ab1043a007c45741fd83fa13140118083005e28dc4d283d90506230a0fec4c50046020c017806d15b213ac28486cf0d0602144e6406d86921314274806d05be1b3c341801d010a22dc4d8827d09060a9a042c3490109036e18f82751a05021613a8652810702140d0402f805e020c004826711c500be0418c8d005e07f406d89fc83fb00bc01184e9010608ac0f2c8e90d0a22b2017c4e90106323428486c30cda00bc0698a7a81b7091c53f40d389fa28c443d859701b5020e0d08023010a034c2258a8514060a3412e8cad010635da042c34309fa05a4004802f1462011443d8a29010a352c0fe84a703c909762cf8a9a848f0d5c20d423d863e12ba08fc7130dd9036e05a81fe81a3131c239402f805e016c017800911ce047c6bb80db0c0623dc27488f3098a0f24692831f116d00be0d5802e810709dc4e0402f8012020c068802f0552097413b8a02845708f4133801f048d00be0688083005e02d4004828d089608ac2628a7a8457034c6568a8509d21304035848f04550346041802f01a202d400486031bae32342cb826704de1b0c33681ff14f5099e543826713fd020e004802f14520a34225808300d21aec5f24247848e2812154cd1d140d0a9e66389ba848f27fc4cf824713f9099e53c8c65137909764de801f133d091e2748684847b2a7450389c518ca29fa0bfcadb13a237ac55a402f891e00ba06dc44b051a016c11e402f8342067c03b802e8107309414189a4805f020c301802f001205fc246844b051a036c27083430c0610fc1ed825101a632b4652822a82ff034c21f844b00120a346bb8be5194e32b411583d11951020e0b4860b0df6375c03b8009051a10fc225823d009a036c0bf8083090900be21f8009051a1a7c017860b048e09740168ce284bb112c00480db0bfa342c0158394848f034c225828d1aee30e464c8cad049a230a017c6fb1bae04f46b5402d805a00ba11ec5911aee00a4655414f98a215ba08dc4fb023628c2022c13f029d0026246848f00460e14004807701c21134476803d0c5a011211bc60911e907fe27488d683db0d6c1ef4195854e373a006c28707ba0744006405d850e083c199805c828317b42bf86cc8237099c16d40cf83a20f72066c4a91ab50226285863701d101e6562832714a9017607a80890471)) (q (ReplayFast.packedGroup 6 0x36f43674067800223341a684eb098a0bb418e817c801b0c8c0c34001801a000454d4065985215ac38c830880030004002800d152201940d089c111ce0fb404a86c50d3613145428c2b0ae60e52032c8e708820a5c54c4001898a001400683fb00ca239c1f686c30e2211b40338a5b067e059c14c8e311c0605b41b282131a1e18ac02f8135036e0e44614817700020b3a033c005001a0fec47383ed0d861c442368a5b001a0014548806511ce0fb4363863d0d9218cc220819f0202280c0338a4106ca059c1078177053e01a4268814d041e0d9404580a3036e03bc1c081d104e209a2033c00d0c15019600681a080bb0d9419c862b024601a40ab80ff182d0036002800d08b20174032860909ce11041a7406580ba001422c84e7098a182430b82de80bb001402e8459098a24140328003000a11640cc811080cb066403484c509ce141c363863d132e04b40ad82ef14a5018e098807a80bb0014482844100ba01d40328951122e139c342806280cb11642fb86c50c6a1824036405d920a110426281e509ce1414364863300ba2564001809300d203bc13d8a3680bb1b1431a860900ba2562031c60912b501763138078806f1824483400d806e182400640458b9e1ad2006c199001a001422c84c509d6141c3628cd500b20aa2006c199008a001422c84c509d6141c361871108da01740278003098a001422c8059132a110426284eb000a116428386c90c661b1466a8059041e0d7419a8167000a25bc19485eb0ae603d41f2808b02f2003418d80b5053e03a435e806504bd01760028459008a131402c896909d6141c3618cd101bd01160028459098a016404b40378c1200dc27584c50a0e1b1466a8045088201744488c2d1135017631a80630dd622d2022c1eb098a13ac28386c30e2211b401b804500ba255c342891280bb131427585070d861c4423686c50c6a02e40b98405190a03fc12c89b8808b131428386c50c6a0bd41758067112202c445a40378c1207ac01b84411206011444c403783d613ac26285030d861c44236803711b20c2c2028a70806f13ac26285030d8a066c00281ff03aa000c12680370ae6255c66a84c503cd00de0018287041e0ccc1af816907ca03d402e8239063602b45b88037018a062c08c825f8896054a126c405093629420eac1ff09d61314281819b04be09340ea8956849b1b1c31e80330246093407f806902ad093614c833305710756262892109d6140c3628cd50d861c441ab85fb125207542f485030d8e18f4364865900d209ec26882ef09820aac126820684bf13ac26285030d8a18d40b98405093603fc12c8a5083ff0ccc27584c50a061b1444c839d1206026c46641eb800a11620b6c97900b22a3a08fc955072618aa088c997004628da080ca85098a10d408f405986b20f0a022c0590bed008e1aa83c2800b04440028045001205b4301827900b6008c02782e70a1a21da011c02302da00240228111000a0404041c08310f505b6022800502da07fc246825f063e07ac561425f8012271a0f5c4eb001213cc0f58d2283ff0d341a38a6283d705f417381fe82db00240228111000a008c09c848d02da0d34561416d82da2b0a0c3c2f102f904060808603027212340c3834b130225f408e896c830f2ae413c8a4705da05f2080c4e9020105b627581eb148e0bb4279817c82730d8c0b3833b030e0a640b6850f010e2c640d48139057225cc01082b7042a03b20ffc8d5050626ca0f5c31f063a26aa022c045000a29ea0c6c0690502096a0c4cc07024601ea08dc283138d044602281a081d7059451f407b80d20ba40ad4045808a00140cc8009138e23cc49d8c89156101160228607000a2b0a022c023000a090c004897f138e20d447984eb00b60c043048ac0805f23cc63489c6802b0b8c20a400580b600bc01180050c06181c022807b002a02d404180eb04ce025414181eb0c390056022831f098a21ec0d0816f01d60a0c6f5830b002a2b5a075c8f709d2062203dcd810b2e180c303800900f602d44e684e9054e07fa041c13f023501ee004887b0342273427481ff0d9e1a0c12f40458012270403d8095008a2a6203dc8e309d2020a017c05b005e0014262807b01d60cac18f8905050629cc1a38d2509d22b62075c4c510f602d41958905050602540758ad90c660cda03dc02f098a13ac28486cf0d0604440c6831f071201ec17388d8831b044401784c509d6142436786830d8a18d40c68e0d08f60c2a12fc04f045e27720c6c009116504460178005098a063418f8110831b131427585090d9e1a0c20b8009090626b2088c4eb0a121b3c341818c805f016c002802f03322a6c002802f04be0bf408883ec85fb0664473425f833200244e0402f805e04a630481a0805f00bc3058199000900be0048129005e02540228957190a13ac57a402f801204a412f802f122210144e2425f865e00244ee8405122504a60148129031213ac03a8045120d062634289028253224445a88b709d610ba088c6c9012a18cc66040b98c4e097a033c89102ca22a2002c645000a0c8400289970012131427585090d9e1a0c450806712f202e44af40678012131427585090d8a335430482a8800b016c03380230012241426284ed000a142206cc60911d5019e03384c509da142436486331a621314276850900121b0c66880d91399) (q (ReplayFast.packedGroup 6 0xfec2fb850b061610f40178ad8821b12340864111998e02144db410d821a2b8c261826f15b10436275801f07d22b1a07cca3501f22bd46eb8597033a2b5a07cc01f15ad003e086800f118604444f3400f8646131c2f1834901f2233424182e509ce348c0078c2481f30d2426385e304fa374433c86810cc219dc06f80f905ca0794241887b09fa26b452980b51462165c6ab4111898e178c24182e500da037a086c4c7021a236418589f51ba2332434089b70cee037c0f2410d898e08bc3408677021a375c2cb8111118609bc50f4111845e19e433080ef03ca044412488b2822308bc34086770cf2198407781e5098e09bc12489cc821b0dbc080c5e30c1503e62638da481df0b9c273834701a103ae26a84f681b711e40ac40b98cf2128c63040b18626027614e839680cb0d9c687862b051a180202bc1a5034e19ca01fc4d90be231540e7402984ea0b8414a81f68037059c19f801a800b009c301800115820004014800505ca00fc02b804f098e037c3678683045e29ea022c607034100a60138603000a00fc013805700ca00a41fd84e7067617746148da300022ae404e8181008a375c131825104f202e4691409d807e02c202dc06904f6096a014c0270c0600fc0328057004e000400282e500b61b143678cd50d0629ec0148ac1098e308a014c0db05e215cc1bc8271013a046c014409d89fe059c19f801b19ca0a7c04e40db948e007405cc3491429025e1418cfc80cb00fc0cf405b81d6037a02bc03f034101166eb81810abe0a640b483670bba16b201fc607004f00045618097004e000400283fb14c200be27583530b9e011424b8bdc804f025c01785db004e13841a1803f00ae016c00b806480b7025c00080b1148e105c340867700b6142a058c00114f5015e0008a7b00ae02c44bf84f300b1015e000897f03f2291a01fc097000a0fea013c1eb012e00bc2ed8001004e05a41b2803f067a0a6461480b9032218aa01fc001007e132449d403f81be1b1436786350d06015c20b8a46804f036c24c80ff004e132448581851265009e013805901be00fc4bb40db81b61324485893303f2249a06dc02700b225dc0a2896c81730e942b582b704521c6204bc609005f0004075860b005e066405c402f800a000405c82e501be1b0c388846d005e2b045308a7b1276036c2008097148e003c4e3402f800a000417280df0d861c442368a61000200141728ac10002037c3628635127600bc0b283330136291a05cc001017203ae2638ac0817300040f5805912fd011623681310089028e22980df0d8a1ab423486c70c7a1b0c35887111b4e1bb42e5862b071e048c34983e30772055a04bc34d09d6348c6d280730d8a18d410f409581da01d610a802080af03ac4994027927e0164485400f867205a41b28299182e255415b805701d900062628005004e0dbc00086810cee037c1fd4001800a0004013800f00ea180c26280df0d8a33546dd830c801f009c2628005001e1a0433b80df00e9003e0028001004e025404b860309fe0db419f8167098a01d427385070d861b143368cd50172083c00d80a3001e36d41388e11012602d456b82c70355003e19f81670036083c27f836d07be0a7c6eb809d0182108400740a3867e05bc262822b18460a7c2b9809d0842339204ec0a3013a0e4c11f40b9898a139c28380b90d9d037e273850681731a0c0fe8dbb1185024e1b682ff0df501d61b783fa80e30d2400e40278002131400280930882009c03a83fb09ce14143628cd50c0627046168a98804f000430180010126025c0f284e7098a110428286c70c7a01d4002844b004e01c40318a5c80e300140008093012e13140f2844109ce141403a86c30cda1ac40d081690896009c05c836d0bba175c6eb859701de371c54283f315d210ac05a86fb0632388c02f86fb0246079427384ff0bba037c23e807108a20aba077c5a50b2e0cfc0b4801b03ca139c27f836d0bba00145428ae9016a1bec1be80f902f60a8c2c585b7055e071c6d640b989ce280c26284410a0a1b0c33680b901d3165c6eb4027898a079422084e70a0a1b0c33686c70c7a068419f81690bba375c2cb80b91406083c00d8c75053e2a141f98ae9085602d437d812302760b440db802701be175c21c8a42804f32ec03880c5004e07ec66240df89ce11dc1228b8516c607bc5d440b9875e2a12058c299022a097467640ad81fe044c0868159024608fa04bc075033d025603a81a08127239c03ac60700010036118807506f221dc14189ba80030004006844100f301b42854075863e0c744d840678d9e1a0c0fe400d801a241200bc29906ca05a40bb82110672047a006c00100ea019c00084c5001a005c10d85cf00f2013c2628da50d9e1a0c1a6809305320cec0b384c500b2227c1b280331a1e04d409d82b7182e25540ec80ec80f313146d286cf0d060d3403c809384fe194a03cc4c51b4a1b3c34181f3112101960328d1e802f001447f400d80021314002800d11fe086c2e7804f0da1003600685db00ce00042628da50d9e1a0c00b816718ea07f44614017898a369436786830bb607f4178801703e2248202bc2f3006500360338001069a13ac262800511fe086c2e78057001a236a02bc8ff098a01642628da50d9e1a0c0fe8057114623140b4829a80af131402b40678002019c03ac3ed00db) (ReplayFast.packedGroup 6 0x89c12c82b712aa0252018c00b0c0e123422c84e700de0a9401183690662002c087848d0c0e00c4189803d00660e040698cef016100ce003811706fa00cc248844d02a500f614e8313021e0da401e838101a609a403a8cef070e354c1fc403d8752045c59a81d680630a94011800b0662043c2468acd17a225541d3810d047e124422680cc80571824148800b0c060e941528023025233b408a80310056341c0ef825c806304541d2833d06d20c5c052803101620ae2005c00b000900ce0628bf280170a94011800b07160a640d0833104b22554059850e80170a94011836902d2002c1c281a1067600cc052803d041e104c0548c3b17d603b4305810b1b5a13fc00d823f02a2057c02d85a70ac500f6145800b854a008c0058607034200f42ee8369018e032405f82651bad00f615280230016181c0d0803301260b1437d833b05720e8c02f80528017002c01e8475092500c606380c9038a0f1a005c2a50046002c06380c900620cec05283a307ae0ae2018c2a50046002c05a803d0342000c304803109ce11d404780648063035c363863d09ce01940c68063136d002e152802306d2002c0cc84df014a182c68f84130b060cec0e28bd106120272005c2a5004600f40d086090662000c23a836900c2065c25484b10016354c5008133057600c42a4400b8ade01d4189821500162f440558132807b04ec152802308b200cc09b82a500460104226818f009a0684198807702a600f415880ae826f0a940118459006606841988369180e04f409b80758ade01d418989548277123c22c407580ea15ba086c37d18fa052402f8254817f02941ea406f817e01bc01788d881fb10cc6968040807b03241b4816906360c9c130803c81270c4c14c809281af10a42fb894880c30cc41b4819906fa26d418982fe80b7018402d40bf920a25644ef8c8915b100ce1b480fd014a0e0416280d6804702fc0198025001e043409d8023098e18243038a71005e2bd2086c033001e02fc086813b88ea04d615f8258821b00cc00780bf01e7181c4ba802f132d00061ff8000817f11640868033004a1824303848d01e60d5462b8c71017e23da086c033004a003c3048607021a265c159822c821b123408640f3898e130c07980f115c9044626384c315c1043626384c3131503ce26384c31591009601289e68137116c54a4025801e00cc3038969004a131c6db84ed098e141c3618cd1146e115c09181e113e9009627686091472231401286c307d20444513848d1459009666882c913ee0d6c012405d898e130c5134033833e003e01989e7001e00cc08688c30332182419881350012079407986c30d8a1b1c388863d028a017404d813a80bb28e4017805d13ed0516492802f00ba246209ac921099204d428384eb146d04d63628635195e2692086c607001d03ce49085f71455003e019800f1405027e2db82a2806700cc007809f01b3181c52040a3876e09ca04fc033021a2332047c06f09ce102202dcd271bad00ce019860700b501be0ba8c950225014e12a80530dfe0312032c903113201bc47d405b806613fc032800f011e2a14468843d017a016a047c00f00660a3c047827b11cd023e0e682c11c1e3902028c59f1509010e37689428067036400780430c1200ca021ca9b02ae239a019c135000a01441ab814500661234546809f091a2a34241800906ae13ac00f8a87100a295c54089bd07d2082c1968da718261b0c36286c700e617342e4859b0cc2335431e85771af20e3402180a3016a093a021c0fd014a064c187865d065a09dc10584750086088c0d883048087022c047808d0df2008402180f28147120c0c48a56806700cc47484c706ae027e609859f11c500ce172801f150e00bc00f800509be029419d84c701be1b143568159100a295c540836500660e4c051809f02e211aa051c357098e304c2cd8da70b8e16fc60b80ff014505666d18a5682af007c5424145912e007c49a4051826a23ac5448051087a016a09ac199026a250c00f8898826b06644ac40e18976086206cc00f026a009c0a284c902ae03641ab859f0dda1c6c33b84e91a36037c1f480e111fd055e0a281bb003e104c30489c4828b051448283570b3e1bb438d867709d2132406f83e91a360b94070c8fb091603820a2c4c904de1b1c31e86c50c6a007c0dd89df028a079209ac027001e04d20a6c36b0736058c1fb8244826b2b6409a814d0826273209acad9026a05362758c9511ed04d656c83570992304c5428ad7139a0cc40048134828b2a6c4828af513e603fc12c806314e504ee51b846d13e904d6264859f056a037c01786c50136299a096c43d143d047e49189a71912288208dc43d1491044e21e894281f310f4563408592b60f844a34067922e11b44874017887a2b5a007c00f06de05a407c836500ce240c46688c30bb6180c14c833d002e009c1698251116615cc18f80851b1e0892033c0f9000a019c301811313ce04360868a528227137414c841313b5019e00780f914a228d4241834904fa0b94273811312ae368c570806707d1044e26483708223135c2148a0f0922289a07cc00f01f2240c46180050826180c4598905043a23da07cc00f01f1043600f8a4881f303e41b780050826180c128810d13ea28dc66384eb005e1a041fd867707d21234512410d82221a0433b836f021a)))) (q (q (ReplayFast.packedGroup 6 0x5400781990c1226541ac80a4804b005400784eb002e009c0058025098e0ca428380730d8a15cc66a82f70bd217042de819909d6131c28386c30e2222cc2ba8741114223dc02c8db7189e17e42ce83ca804b00543048902803f01dc0124015802e040400f80150066123422c4015803e239c01b81e508b2067c00789c1064a13ac05586c70c7a1b240dc800b06d2204c52d8a8b150a0d4c1718295002a130c6098bdd00de048c09781270b3a16642e48c07036a02d41fa820d011a01f201bc01f0067003c1b0804e803f007c4738a99002e009c0058343062e06e428586c70c7a04842be81470352074c60a8438805321ec09f836309be00f200fc8e7001e13ac0dc80611515003e025800f0392010400f8247091a01d200fc4c7002e06644cb809b15b1003e007804b00a6005c00f860914ea08dc63c82c8803f0cd400b802709be000c0058609003e079422c89e1010e027c331802585de01a40d98bd4803f005c28586c319a206644cc8a9515b5003e00b803711d5002e005800f003e010c0148049009a0c5468a81e505ca18d408f86c50392135c1f080250065013600f80431241012602684c9009213ac005800f00a3324468a404d8086007c4494049802e007c46340298c1200a2021c00b033200a2019c01f00ba09bc50d40298066007c005800f118604b4014850a8067005c00f8a3680531b3c34184171405007e024804d09d6002c007801f0052141c28584c9022500a636186c50e2218d468a8042803f002c0cc8049009a007c005800f00a2250c005800f009213ac026801f00da0fa45638017004e17640b485070a16127426381b915ae105c2ed8343082619ec4e6803300520d94533406d8d9e1a0c20b8a84809b0134005819900d901461ab84c91a2a080c31f80510409013602483570016003c44c804d1a2a191c100406d80920d5c005800f009a080438e8683082e239a026c59f11ed0126005800f002e01242f181c90082013403681e505ca02040428d15091618d436284d707c22a92042c5e3002e02144a389170d9202f413b8633078a122c49c4081802e011c4a6404d801606640264075802e2b8a024c049009901b600b831512b1014e00b80f6809b0104005800f002e012c038868115b219dc291404b802e2a6a024c0170c122bd2012c48b1415002e00b800b03460092022c31d01850096450800b8006011400580490f8a01340f289a5004a28d40968074804b009450f8105009501360268a35098e119450f404d804a07e4025c609140501260058017146d002e022800b0092131c00f81ad15ad012662b80448017011400b8a530016131c57a80990c122a6a005c355002e002c56c40459186010407888f68083241400bc0030082005c3018a51098e2334524806d04dd010606c8017808a01343228041063a181c00b804b05da072402980a3000a131c30380df01de1b14367804f19aa1a0c04a85eb06f215cc128814700920202029c0af06f21a0433b83e1158d012e00b8607039223ec0518041009a005c32282ed039223ec00284c709fe0c74152860701be1b1436386cf19aa18f434185e90bd60de42b98251015a0204248803118a611340ca804a802f0134301804100a60bb44ee828306f21a0433b80170a15028e24683fa809b0794020804d013b131c273831d000a0bb406f8c3b0152034436286cf01fe0bec3348cd50d060ab42f58379036215cc138823a809b0134322860309fe010418e8053000a0bb461d8ad7087a142c36386cf0c7a1a0c05680c3146901360f2809d098e01340028c3b01fe090406f404d83ca013447d409d8c060794273805315c22b5c21e806080a7180c481404180a6123430186070081014e301860707f6014c00288e7150a2a64263832907c21b143648cd50d2e17ac2b9808107320e840518a76810302740bc8311092212d42268c9a80a7181c1fd860300a5010654581c9153100ce0ba8041074210cc096834918320a4c18d803301fa020464d40af91f60a0c4e940ab87d22a2a01fc20f050e00fa052cc7b15ad02460488406813f16540e08182813b12446004099863a0bb40de409589fe28c2049c3630d15023e0b4809880f703ec04f407589f20c02037c4c303c50196189814e80c7176c0a04061898607a202fc16b0929016e0c7818a80a72a2c54c804d83ba10a2024c3a70181011e4ea8c89159500f61da82db05b2011c0e98307042e384c0d44033897a0382018c491008100ae31a830b195e2362011cc7b1289002e21e80bb01a9000e005819f00560a94001802280570014005819f006600ac018800b007a116402484c71b6e04d4027404982de240c02481111b4612441858aad059233fc26b404980b2181c57a403d805600cc0b78031054a008c2468139022236dc18540338016067c0158031001626544af8033131e04d40794033865a131c00588a10f160ffc15280230486181c2468139132e26244ba84eb07d201cc1a986c50d921b1c2ba8c1317ba335432c863d0aaa039c02486e70b4610f401982c30596129403482810442081a019c13912ea01ec45040318c12002c0cf402b8336002e00282a5004600ac0018dbf001500ae002803103320a441528023001600ac01880a5091a06641a285ff0702024c305403183420e140d0800b054a008c198810f00620cc41b481690532) (q (ReplayFast.packedGroup 6 0xb8c152800d0c1613d44df8597000e005c2708413072a083c1b483410286023c2ed84fd02d215fc031805f0022031c0ed80e2800f0d1c171841f0826007a000c00500560c74001800f05c6090c004802f000e0034012800107cd00260028003001e002402140078056001c004c27d0065001e019802b000e004c012836d02d217741218005017a015402286790cc2375c1218003001e0d1c00282a50b2e1a9412982a3041205dc18d8031067e0022009c0050006003c22c8131039a06ba004c0eb002d001e0158003001e001401382e3047a19e4330802b0006003c002802704ea010c0178007068e00940748d57017a00ca003c02b0006003c00282750416090c18e82e3001a08f433c8001057900160258028800700140cf80330006181c0068005005e004c19a80070066181c006803106b60014017804b0052008c1c284cf0e0600e416e8069002a136c004812305b60744331802517c602ec140865b004e165c01f4009806601a40258039000a00bc267863b02ce1f0c0aa859701fe024c0c181d11ade2f8c5e68b030502002416880cb004d001e1b785e3008d00160038607000e180c015804b005200c408e8015003200cc0028023009600a4038867f0c66009405e83c50922002a00cc007010600cc0258029000e006401582ed09fe11643018a310062047401280150922002c22683bf08762dca00cc1990031001e0038019800600ca003c00d009600a40cc802b069a007433c8711000e0664015804b005200cc176860b09c20d9400c83fb027e21ec16d803d005a010422584548033012c0068199005600cc3058029063a0bb41a6801d0cfe19641a185db02d213c44df85970032072c0e9802d00d20a141038be3006e095c15084ca80330d9416d82d7031e038a009c0f10049001e01186ed0049000e00b80030052040c17780690336000c01480170da200ac1c283830026001c0108d711ade0314625809104f60062010cbe3179209ec140803b006a006601186f3004d004e1b2804f023200640098020809f2f246418c7d05b501361a58ddb0049012e001803280930424023c02b0c1200c2010c393157e0082021c12b04da02e40bf402d805a320a020c025086e007a000c00115a900e60008dc2806f000461b403380022402018c00115dd00be00089908057000454940298002293a013c00113b100960008ad280470004517401f80022af200bc00112a500560008ade801f0004536400d80022bc2005c00115550026000828504f60a044ec8a9309b228ba002c0010b61000e01c80018006001400584eb000200540048c9513590026000800f0012003200ac0051199003e002800f14a1000600280011251002e00f8005805213ac00a8025001e008c012800f000a00a401784c7065213ac28386c50d861c44039800d0002005c236889500b22424005802b00cd002e0b4857300160d74000820f06660f9418d892d004e12444954027887a005c0138573001603d4053808b041e0ccc143823906ba01ac04480b500c900be0008931005e008a014c025001e00a40184005804a003c0028029862a008e24682e48013002c0f2828706660be42fb4005802e0034012803109d600241948073000a131c28386c519aa008c01385e90d8e18f40e182ef00d21344155849100ee2f52011c001113100162b98001001600a40024009804a003c00680310002005c44d8027001211c448a81c306ed002600b8001004e002c004820f066600a40118d5d0b0e160401981ed0512016c16d4033841e0ccc0f681d302a200a2018c001002e2562014c3e50051008e000889b121a0d6401140298052066a012c001001e252c01284eb0a0e1b1431a8d150002252400780011296009427585070d8e18f4211889b020e1342014c16906c6083c19980f50636029c050829f0702033c0104025801e009400b800100fe0c540f2801509d22b6c0e48046804b000400b894d0392256a00ac4c900a1003e304800d83420006007800d0002000c08d8078801b00340cc800300022902006c00d0002000c007802512de131c0008003002900960008003003f005c529401588ca2922007c00100062332006c001000606b452840018002123400640018002116400784170d0219dc28580310019003e273800105da005c007890515ea0274135809713bd003e00082ed002e009c20980150a161b3c3418379120a0a0c4ef400d801a13ac00084170d0219dc1f4850b01f223ea006c00d002e01d40e48af4801b007c000800f004a002c004831d002e009c01480150a1a38740064025802e265a00fc001063a0bb422c84e700ea130c08383e902fa1b1436386cf05f619a431e8683055a05740fa8378801b000c00b800d11b9005600b80531209003e0c2800180660ca40e484c7004a005400784eb0a0e01cc3628cd50bd217042de801f08b20664000848d1311000627585070d861c4466885d9000205841ac8c7b05aa115c62785f900ae02dc09285550ace053200fc015001e0094019800b002e009c19480730ae60bdc26384eb0a0e1b0c668833509be000c0df80370922010404f801e8083002c00b8027002a00cc00784eb098e141c3628cd5065201cc2b982f7004a1b0c66881bf033217a4363863d066a137c001895d00d6027c03b82ef09a20aac5ea4037839206644c44033804a) (ReplayFast.packedGroup 3 0x22000c033000a00ac001800f068e007433c8cd10002013401740018006003c002802b00020b8c0058347003a19ec334831d052a0a94301800d06c211642468015020e001a005c003001e001401582e3068e007433e863d006208d400a848d08b204c42488ceb0015001e01b82ac80030004011816900560014001800f068e007433e863d0cf219bc33682e3054a001c22c813106c2039400685dd09fe180c6eb80250062165c2778233046a005c00a833f09b6006c03d82af097e060c1f880ff01b6055421880dd0855001e001800f000a001c01882350013123400a40078c06009401580050006003c0008023063a))) (q (ReplayFast.packedGroup 2 0x8c1c2835d0c0e00343e184570b2e19343278671059a1b6c181400980020024005c60700190026001800f000e00bc095835102c200041b7800505c60a542ec87c308ae165c326864f008e19c419482cd0606072c125814b0045001e00386070001001e0068001000a000c007836108b2066400b836f0092) (q (ReplayFast.packedGroup 1 0x1400480270006003c003802f06a205840008295001a30643268e27001500362eb80050012009c1928003001e001c017812b06a2058400082e3052a) (ReplayFast.packedGroup 0 0x41b780470bae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20686 : (runProg 6 (evenMask 217) (s20686,get4 s20686 0) p20686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have good : Claims4 f s20686 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4511,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1007 20),(R Z5537 u112 112),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1936,(R Z6857 u116 116),Z1936,Z1936⟩,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z226 65),(R (R Z4713 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1213 20),(R Z5725 u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u108 Z2219 108),Z7522,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3618⟩,⟨⟨(R u12 Z463 12),(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1476 29),Z5984,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R Z2433 u103 103) u112 112),Z3868⟩,⟨⟨Z715,Z5283,Z715,Z715⟩,⟨(R u80 Z1646 80),(R Z6496 u92 92),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2770,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4559 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5564 u103 103),Z1114,Z1114⟩,⟨Z1976,Z7045,Z1976,Z1976⟩,Z3341⟩,⟨⟨Z283,(R (R (R Z4780 u56 56) u72 72) u120 120),Z283,Z283⟩,⟨(R u93 Z1293 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2303 45),(R Z7635 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3684⟩,⟨⟨(R Z511 u76 76),(R (R Z5111 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1503 29),(R Z6080 u116 116),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2512 113),(R Z3979 u72 72)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z5422,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨Z1749,(R Z6580 u116 116),Z1749,Z1749⟩,(R Z2809 u56 56),(R Z4340 u103 103)⟩⟩,⟨⟨⟨Z87,(R Z4623 u103 103),Z87,Z87⟩,⟨Z1147,(R (R Z5604 u56 56) u120 120),Z1147,Z1147⟩,⟨Z2045,(R Z7149 u122 122),Z2045,Z2045⟩,Z3452⟩,⟨⟨Z322,(R (R Z4818 u72 72) u103 103),Z322,Z322⟩,⟨Z1360,(R (R Z5812 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2329,(R Z7770 u116 116),Z2329,Z2329⟩,Z3756⟩,⟨⟨Z558,(R Z5166 u103 103),Z558,Z558⟩,⟨(R u93 Z1535 93),Z6216,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2532 49),(R (R (R Z4033 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z930 u84 84),(R (R Z5460 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1814 u103 103),Z6723,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2964,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4659 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,(R (R Z5676 u56 56) u120 120),Z1186,Z1186⟩,⟨Z2133,Z7489,Z2133,Z2133⟩,Z3536⟩,⟨⟨Z365,(R Z4850 u72 72),Z365,Z365⟩,⟨Z1414,(R (R Z5848 u56 56) u120 120),Z1414,Z1414⟩,(R u109 Z2365 109),Z3799⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5222,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),Z6416,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2617 113),Z4163⟩,⟨⟨(R u20 Z991 20),Z5508,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1848,(R Z6812 u116 116),Z1848,Z1848⟩,(R u109 (R u93 Z3151 93) 109),(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4527,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5542,Z1042,Z1042⟩,⟨Z1946,Z6893,Z1946,Z1946⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z244,(R (R Z4718 u56 56) u120 120),Z244,Z244⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5731 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2241 u123 123),(R Z7533 u116 116),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3635⟩,⟨⟨Z478,Z5061,Z478,Z478⟩,⟨(R u93 Z1486 93),Z5993,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2459 u16 16) u64 64),Z3876⟩,⟨⟨(R Z746 u16 16),(R (R Z5294 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6512 u92 92) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2780,(R Z4235 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4583,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5572 u112 112),Z1128,Z1128⟩,⟨Z1996,(R Z7084 u92 92),Z1996,Z1996⟩,Z3375⟩,⟨⟨Z293,(R Z4800 u72 72),Z293,Z293⟩,⟨Z1323,(R (R Z5775 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2313 109),(R Z7661 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3691⟩,⟨⟨(R u12 Z517 12),(R (R Z5123 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1507 29),(R Z6128 u92 92),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2516 113),(R Z3996 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5430,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z6605 u116 116),Z1756,Z1756⟩,(R (R Z2834 u103 103) u120 120),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4630 u103 103) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1160,Z1160⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z7209 u116 116),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3458⟩,⟨⟨Z343,(R Z4827 u72 72),Z343,Z343⟩,⟨Z1376,(R Z5821 u103 103),Z1376,Z1376⟩,(R u45 Z2333 45),Z3761⟩,⟨⟨(R Z562 u76 76),(R (R Z5174 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),Z6256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2574 u116 116) u122 122),(R Z4043 u72 72)⟩,⟨⟨Z934,Z5479,Z934,Z934⟩,⟨Z1819,(R Z6753 u92 92),Z1819,Z1819⟩,Z3012,(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4676 u112 112),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1195,(R (R Z5689 u56 56) u120 120),Z1195,Z1195⟩,⟨(R Z2158 u44 44),Z7493,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3564⟩,⟨⟨(R Z375 u16 16),(R Z4857 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5855 u112 112),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R u45 Z2384 45),Z3821⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5231 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z6432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2708 113),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u20 Z995 20),Z5519,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u108 Z1855 108),(R Z6829 u92 92),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z3181 u64 64),(R (R Z4456 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4536 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R Z5551 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R Z6948 u92 92),Z1962,Z1962⟩,Z3325⟩,⟨⟨Z261,(R Z4753 u72 72),Z261,Z261⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5742,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7552 u116 116),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3645⟩,⟨⟨Z502,Z5091,Z502,Z502⟩,⟨(R u93 Z1492 93),Z6012,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2499 49),Z3880⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5303 u56 56) u112 112) u120 120),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2784 u120 120),Z4247⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4603 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z5579 u112 112),Z1137,Z1137⟩,⟨Z2003,(R Z7089 u116 116),Z2003,Z2003⟩,Z3393⟩,⟨⟨(R Z297 u72 72),(R (R Z4805 u72 72) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2319 109),(R (R Z7691 u92 92) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3716⟩,⟨⟨(R u12 Z522 12),Z5136,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),(R Z6148 u116 116),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2521 113),(R Z4016 u72 72)⟩,⟨⟨Z883,Z5442,Z883,Z883⟩,⟨Z1762,(R Z6656 u116 116),Z1762,Z1762⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4643 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1170,(R (R Z5648 u56 56) u120 120),Z1170,Z1170⟩,⟨Z2083,Z7308,Z2083,Z2083⟩,Z3464⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4838 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1400,(R Z5827 u103 103),Z1400,Z1400⟩,(R u45 Z2337 45),Z3765⟩,⟨⟨(R u12 Z573 12),Z5182,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1565 29),Z6352,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2578 49),Z4130⟩,⟨⟨Z979,(R Z5487 u103 103),Z979,Z979⟩,⟨Z1828,Z6793,Z1828,Z1828⟩,(R Z3021 u60 60),Z4426⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4694 u56 56) u112 112) u120 120),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1201,(R (R Z5703 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2180,Z7502,Z2180,Z2180⟩,Z3575⟩,⟨⟨Z406,(R Z4869 u72 72),Z406,Z406⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,(R u45 Z2394 45),Z3845⟩,⟨⟨(R Z692 u16 16),Z5246,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1627 u16 16),(R Z6449 u92 92),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2731,Z4187⟩,⟨⟨(R u20 Z999 20),Z5526,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1871,(R Z6835 u92 92),Z1871,Z1871⟩,Z3211,Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4540 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,Z5558,Z1091,Z1091⟩,⟨Z1972,(R Z6971 u92 92),Z1972,Z1972⟩,Z3333⟩,⟨⟨Z269,(R (R (R Z4764 u56 56) u72 72) u120 120),Z269,Z269⟩,⟨(R u93 Z1281 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2299 45),Z7570,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3665⟩,⟨⟨(R Z506 u76 76),Z5103,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1497 93),Z6056,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2508 113),Z3884⟩,⟨⟨(R u80 Z806 80),Z5312,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1712,Z6552,Z1712,Z1712⟩,Z2801,Z4326⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4607 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,Z5586,Z1143,Z1143⟩,⟨Z2035,Z7110,Z2035,Z2035⟩,Z3403⟩,⟨⟨Z308,(R Z4814 u72 72),Z308,Z308⟩,⟨(R (R Z1356 u92 92) u122 122),Z5800,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2324 109),(R Z7708 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3724⟩,⟨⟨Z554,Z5156,Z554,Z554⟩,⟨(R u93 Z1531 93),(R Z6160 u122 122),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2525 49),(R Z4024 u72 72)⟩,⟨⟨Z926,Z5452,Z926,Z926⟩,⟨Z1788,Z6676,Z1788,Z1788⟩,(R (R Z2942 u122 122) u123 123),Z4367⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1179,(R Z5658 u112 112),Z1179,Z1179⟩,⟨(R u109 Z2110 109),(R Z7332 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3512⟩,⟨⟨Z357,(R (R (R Z4845 u56 56) u72 72) u120 120),Z357,Z357⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R (R Z5834 u56 56) u103 103) u120 120),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,(R u109 Z2361 109),Z3773⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5189 u56 56) u120 120),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1569 29),Z6384,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2589 49),Z4151⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5499 u56 56) u112 112) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1837,(R Z6800 u116 116),Z1837,Z1837⟩,(R u45 (R u29 Z3121 29) 45),Z4443⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4703 u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1206 20),(R Z5717 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2209,(R Z7512 u92 92),Z2209,Z2209⟩,Z3614⟩,⟨⟨(R u65 Z446 65),(R (R Z4882 u72 72) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z5956,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2398 45),Z3854⟩,⟨⟨(R u80 Z708 80),(R (R Z5264 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6460,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2754,Z4207⟩,⟨⟨(R u20 Z1003 20),Z5531,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1905 109),Z6840,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3234 u64 64),(R Z4494 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4515,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z1008 20),(R (R Z5538 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1937,(R Z6861 u123 123),Z1937,Z1937⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z4715 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1215,(R (R Z5727 u103 103) u112 112),Z1215,Z1215⟩,⟨(R u108 Z2220 108),Z7523,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3619⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1483 29),(R Z5988 u92 92),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R Z2456 u44 44) u64 64),Z3873⟩,⟨⟨Z722,(R (R Z5287 u103 103) u112 112),Z722,Z722⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z6500 u92 92),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2777,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4567,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,(R Z5565 u103 103),Z1116,Z1116⟩,⟨Z1983,(R Z7057 u92 92),Z1983,Z1983⟩,Z3363⟩,⟨⟨Z290,(R Z4782 u72 72),Z290,Z290⟩,⟨Z1304,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1304,Z1304⟩,⟨(R u45 Z2304 45),(R (R Z7637 u92 92) u116 116),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3688⟩,⟨⟨Z512,Z5113,Z512,Z512⟩,⟨(R u29 Z1504 29),Z6084,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2513 113),(R Z3980 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5423 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z6584,Z1750,Z1750⟩,(R Z2810 u56 56),Z4343⟩⟩,⟨⟨⟨Z88,(R Z4624 u103 103),Z88,Z88⟩,⟨Z1148,Z5606,Z1148,Z1148⟩,⟨Z2048,(R Z7150 u123 123),Z2048,Z2048⟩,Z3454⟩,⟨⟨Z323,(R (R (R Z4822 u56 56) u72 72) u120 120),Z323,Z323⟩,⟨Z1370,(R (R Z5813 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2330 45),(R Z7803 u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3758⟩,⟨⟨(R Z559 u76 76),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),Z6220,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2554 113),(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z931 u84 84),Z5462,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1815,Z6736,Z1815,Z1815⟩,Z2965,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4660 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z5679,Z1187,Z1187⟩,⟨Z2136,(R Z7490 u92 92),Z2136,Z2136⟩,Z3540⟩,⟨⟨Z366,(R (R Z4851 u72 72) u103 103),Z366,Z366⟩,⟨(R u12 Z1416 12),(R (R Z5849 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R Z2381 u112 112),Z3811⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5225,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),Z6417,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2626 u116 116) u123 123),Z4164⟩,⟨⟨(R u20 Z992 20),Z5512,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u108 Z1849 108),(R Z6818 u92 92),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3158,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z5543 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6920,Z1948,Z1948⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z247,(R (R Z4719 u56 56) u120 120),Z247,Z247⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5734 u56 56) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u108 Z2270 108),Z7535,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3639⟩,⟨⟨Z491,Z5064,Z491,Z491⟩,⟨(R u93 Z1488 93),Z5996,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3877⟩,⟨⟨(R Z747 u16 16),Z5296,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6516 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2781 u120 120),(R (R Z4237 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4592 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R (R Z5573 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1998,Z7085,Z1998,Z1998⟩,Z3382⟩,⟨⟨(R Z294 u72 72),(R Z4801 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,(R (R (R Z5779 u56 56) u112 112) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z7662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3703⟩,⟨⟨(R u12 Z518 12),Z5128,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1508 29),Z6132,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2517 113),(R Z3999 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5434,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R Z6608 u116 116),Z1759,Z1759⟩,(R Z2835 u120 120),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1161,(R (R Z5639 u56 56) u120 120),Z1161,Z1161⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z7227 u92 92),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,Z3460⟩,⟨⟨(R Z347 u72 72),(R (R Z4830 u72 72) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1380,(R Z5822 u103 103),Z1380,Z1380⟩,(R u45 Z2334 45),Z3762⟩,⟨⟨(R Z563 u76 76),Z5176,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),(R Z6272 u116 116),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2575,(R Z4044 u72 72)⟩,⟨⟨Z936,Z5480,Z936,Z936⟩,⟨Z1821,Z6756,Z1821,Z1821⟩,Z3016,Z4418⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4679 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1196,(R (R Z5694 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2159 u44 44),(R Z7495 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3566⟩,⟨⟨(R Z377 u16 16),(R Z4858 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1424 20),(R (R Z5858 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2385 45),Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5233,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z6436,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2714 113),Z4183⟩,⟨⟨(R u20 Z996 20),Z5520,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u108 Z1859 108),(R Z6830 u92 92),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3182 u64 64),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4537 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z5552,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z6949,Z1963,Z1963⟩,Z3326⟩,⟨⟨Z262,(R Z4754 u72 72),Z262,Z262⟩,⟨Z1254,(R (R (R Z5743 u56 56) u112 112) u120 120),Z1254,Z1254⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),(R Z7553 u116 116),(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,Z3649⟩,⟨⟨Z503,(R (R Z5098 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1493 93),Z6016,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2505 49),Z3881⟩,⟨⟨(R u80 Z758 80),(R Z5306 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2785,Z4251⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4604 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z5580 u112 112),Z1139,Z1139⟩,⟨Z2030,Z7091,Z2030,Z2030⟩,Z3395⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4809 u56 56) u72 72) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1350,(R Z5794 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R Z7697 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3718⟩,⟨⟨Z531,Z5139,Z531,Z531⟩,⟨(R u93 Z1528 93),Z6152,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2522,(R (R Z4019 u72 72) u103 103)⟩,⟨⟨(R u20 Z894 20),Z5445,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1763,(R Z6660 u116 116),Z1763,Z1763⟩,Z2893,Z4363⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4644 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1172,(R (R Z5649 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u45 Z2084 45),Z7312,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3465⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4839 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1403,(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),Z1403,Z1403⟩,(R u45 Z2338 45),Z3767⟩,⟨⟨(R u12 Z579 12),(R (R (R Z5183 u56 56) u112 112) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1566 29),Z6356,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2579 49),Z4134⟩,⟨⟨Z980,(R (R Z5490 u56 56) u120 120),Z980,Z980⟩,⟨Z1830,Z6794,Z1830,Z1830⟩,(R Z3023 u60 60),Z4427⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4695 u56 56) u112 112) u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1202 20),(R (R Z5704 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2187 u122 122),Z7503,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3589⟩,⟨⟨Z429,(R (R (R Z4872 u56 56) u72 72) u120 120),Z429,Z429⟩,⟨(R u29 Z1468 29),(R Z5868 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2395 45),Z3848⟩,⟨⟨(R Z693 u16 16),(R Z5253 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1628 u64 64),(R Z6451 u92 92),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2734,Z4195⟩,⟨⟨(R u20 Z1000 20),(R Z5527 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 Z1873 45),(R (R Z6836 u92 92) u122 122),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3228,Z4475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z5559 u103 103),Z1095,Z1095⟩,⟨Z1973,Z6974,Z1973,Z1973⟩,Z3335⟩,⟨⟨Z270,(R Z4766 u72 72),Z270,Z270⟩,⟨(R u93 Z1286 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2300 45),(R Z7572 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3672⟩,⟨⟨(R Z507 u76 76),Z5106,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1499 93),(R Z6060 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2509 113),Z3885⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z5418,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1733,Z6556,Z1733,Z1733⟩,Z2802,Z4327⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4608 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,(R (R Z5594 u56 56) u120 120),Z1144,Z1144⟩,⟨Z2037,(R Z7112 u116 116),Z2037,Z2037⟩,Z3432⟩,⟨⟨Z309,(R Z4815 u72 72),Z309,Z309⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5803 u56 56) u120 120),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2325 109),(R (R Z7710 u92 92) u123 123),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3733⟩,⟨⟨Z555,(R (R Z5161 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1532 93),(R Z6164 u123 123),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2527 49),(R Z4027 u72 72)⟩,⟨⟨Z927,Z5453,Z927,Z927⟩,⟨Z1789,(R Z6680 u122 122),Z1789,Z1789⟩,Z2952,Z4378⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4655 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R (R Z5659 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u109 Z2115 109),(R Z7345 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3527⟩,⟨⟨Z359,(R Z4847 u72 72),Z359,Z359⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z5837 u103 103),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,(R u109 Z2362 109),Z3774⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5192,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1580 93),Z6404,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2591 49),Z4152⟩,⟨⟨(R Z986 u84 84),(R Z5501 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1840 u44 44),Z6806,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u109 (R u93 Z3141 93) 109),Z4444⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4704 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1207 20),(R (R Z5721 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z2211 u44 44),(R Z7513 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3615⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1473 29),Z5960,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2420 109),Z3855⟩,⟨⟨(R u80 Z710 80),(R Z5277 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6464,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R Z2755 u56 56),Z4210⟩,⟨⟨(R u20 Z1004 20),Z5532,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1906 109),(R Z6842 u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3235 u64 64),(R (R Z4498 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4521 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1009 20),Z5540,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1940,Z6887,Z1940,Z1940⟩,(R u128 Z3294 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z4716 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1218 20),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u108 Z2222 108),(R Z7525 u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3620⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1484 93),Z5989,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2457 u16 16) u44 44),Z3874⟩,⟨⟨Z724,(R (R (R Z5288 u56 56) u103 103) u120 120),Z724,Z724⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z6501 u92 92),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,Z2778,Z4227⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4573 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,(R (R Z5568 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1984,Z7082,Z1984,Z1984⟩,Z3366⟩,⟨⟨Z291,(R Z4783 u72 72),Z291,Z291⟩,⟨Z1307,(R Z5767 u103 103),Z1307,Z1307⟩,⟨(R u45 Z2305 45),Z7644,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3689⟩,⟨⟨(R u12 Z513 12),Z5114,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1505 29),Z6116,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2514 113),(R Z3983 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5427 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1752,Z6588,Z1752,Z1752⟩,Z2828,Z4344⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4627 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z5613 u56 56) u120 120),Z1154,Z1154⟩,⟨(R Z2053 u56 56),Z7180,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3455⟩,⟨⟨Z325,(R Z4824 u72 72),Z325,Z325⟩,⟨Z1374,Z5816,Z1374,Z1374⟩,⟨(R u45 Z2331 45),(R (R Z7806 u116 116) u123 123),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3759⟩,⟨⟨(R Z560 u76 76),(R Z5170 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,(R u113 Z2555 113),(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z932 u84 84),Z5463,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1817 u103 103),(R Z6737 u92 92),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2970 u60 60),(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z4667,Z141,Z141⟩,⟨Z1190,(R (R Z5682 u103 103) u112 112),Z1190,Z1190⟩,⟨Z2156,Z7491,Z2156,Z2156⟩,Z3542⟩,⟨⟨Z369,(R Z4852 u72 72),Z369,Z369⟩,⟨(R u20 Z1418 20),Z5852,(R u20 Z1418 20),(R u20 Z1418 20)⟩,Z2382,Z3818⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5226,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1591 93),Z6420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2649 u56 56) u60 60),(R Z4171 u112 112)⟩,⟨⟨(R u20 Z993 20),(R Z5513 u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1851,Z6821,Z1851,Z1851⟩,Z3175,(R (R Z4454 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4534 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1949,Z6946,Z1949,Z1949⟩,Z3318⟩,⟨⟨Z250,(R (R Z4720 u56 56) u120 120),Z250,Z250⟩,⟨(R (R Z1251 u72 72) u120 120),Z5736,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7540 u116 116),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3642⟩,⟨⟨Z492,Z5071,Z492,Z492⟩,⟨(R u93 Z1489 93),Z6000,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3878⟩,⟨⟨(R Z748 u16 16),Z5297,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6520 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2782 u120 120),(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z5575,Z1133,Z1133⟩,⟨Z1999,Z7086,Z1999,Z1999⟩,Z3385⟩,⟨⟨(R Z295 u72 72),(R Z4802 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1328,(R (R Z5784 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u109 Z2315 109),Z7663,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3708⟩,⟨⟨(R u12 Z519 12),(R Z5130 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1509 29),Z6136,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2518 113),(R Z4003 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,Z6612,Z1760,Z1760⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z5642,Z1167,Z1167⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R Z7240 u92 92),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,Z3462⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4834 u56 56) u72 72) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1381,(R (R Z5823 u103 103) u112 112),Z1381,Z1381⟩,(R u45 Z2335 45),Z3763⟩,⟨⟨(R u12 Z567 12),Z5177,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1557 29),Z6276,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2576 49),(R Z4047 u72 72)⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1822,(R Z6768 u92 92),Z1822,Z1822⟩,Z3017,Z4420⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4680 u56 56) u120 120),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1198,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1198,Z1198⟩,⟨Z2171,Z7497,Z2171,Z2171⟩,Z3570⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4864 u56 56) u72 72) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u12 Z1425 12),(R (R Z5859 u56 56) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2386 45),Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5238,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),(R Z6440 u122 122),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2719 113),Z4184⟩,⟨⟨(R u20 Z997 20),Z5523,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u108 Z1862 108),(R Z6831 u92 92),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u128 Z3198 128),Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4538 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,Z6950,Z1969,Z1969⟩,Z3327⟩,⟨⟨Z263,(R Z4756 u72 72),Z263,Z263⟩,⟨(R u29 Z1255 29),(R Z5745 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),(R (R Z7554 u116 116) u122 122),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3651⟩,⟨⟨Z504,Z5100,Z504,Z504⟩,⟨(R u93 Z1494 93),(R Z6020 u122 122),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2506 113),Z3882⟩,⟨⟨(R u80 Z759 80),(R (R Z5308 u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6540,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2786 u120 120),Z4252⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4605 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R (R Z5582 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2032,Z7095,Z2032,Z2032⟩,Z3397⟩,⟨⟨Z300,(R Z4811 u72 72),Z300,Z300⟩,⟨(R Z1354 u92 92),(R Z5795 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z7706 u92 92) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3719⟩,⟨⟨Z550,(R Z5140 u103 103),Z550,Z550⟩,⟨(R u93 Z1529 93),Z6154,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2523 49),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z900,(R Z5449 u112 112),Z900,Z900⟩,⟨Z1765,(R (R Z6664 u116 116) u122 122),Z1765,Z1765⟩,(R u49 Z2895 49),Z4364⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4646 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1173,Z5652,Z1173,Z1173⟩,⟨(R u45 Z2090 45),(R Z7314 u116 116),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3467⟩,⟨⟨Z354,(R Z4840 u72 72),Z354,Z354⟩,⟨(R Z1407 u92 92),(R (R Z5830 u103 103) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2339 45),Z3769⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5185 u112 112),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1567 29),Z6368,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2586 49),Z4146⟩,⟨⟨(R Z983 u84 84),Z5493,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1831,(R Z6795 u92 92),Z1831,Z1831⟩,Z3105,Z4431⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4696 u56 56) u112 112) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1203,Z5707,Z1203,Z1203⟩,⟨Z2189,Z7504,Z2189,Z2189⟩,Z3591⟩,⟨⟨(R u65 Z434 65),(R Z4874 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2396 45),Z3850⟩,⟨⟨(R Z694 u16 16),(R (R Z5254 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6452 u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2743,Z4200⟩,⟨⟨(R u20 Z1001 20),(R (R Z5528 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u45 Z1886 45),(R (R Z6837 u92 92) u123 123),(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z3229,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z5561 u103 103) u112 112),Z1101,Z1101⟩,⟨Z1974,(R Z6984 u92 92),Z1974,Z1974⟩,Z3337⟩,⟨⟨Z281,(R Z4767 u72 72),Z281,Z281⟩,⟨(R u93 Z1287 93),Z5752,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2301 45),(R Z7580 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3675⟩,⟨⟨(R Z508 u76 76),Z5109,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1501 29),Z6068,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2510 113),Z3886⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z5419,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1735,(R Z6560 u122 122),Z1735,Z1735⟩,Z2804,Z4336⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,Z5597,Z1145,Z1145⟩,⟨Z2039,(R Z7120 u92 92),Z2039,Z2039⟩,Z3434⟩,⟨⟨Z310,(R Z4816 u72 72),Z310,Z310⟩,⟨(R Z1358 u122 122),(R (R (R Z5807 u56 56) u112 112) u120 120),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2326 109),Z7733,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3735⟩,⟨⟨Z556,Z5163,Z556,Z556⟩,⟨(R u93 Z1533 93),Z6193,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2528 49),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z928,(R Z5456 u103 103),Z928,Z928⟩,⟨Z1811,Z6713,Z1811,Z1811⟩,Z2953,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4656 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z5661,Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R (R Z7347 u92 92) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3528⟩,⟨⟨Z360,(R Z4848 u72 72),Z360,Z360⟩,⟨(R (R Z1411 u92 92) u123 123),(R (R Z5839 u56 56) u120 120),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,(R u109 Z2363 109),Z3793⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5212,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1581 93),(R Z6408 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2613 113),(R Z4158 u103 103)⟩,⟨⟨Z988,(R (R Z5504 u56 56) u120 120),Z988,Z988⟩,⟨Z1845,(R Z6807 u92 92),Z1845,Z1845⟩,(R u109 (R u93 Z3147 93) 109),Z4447⟩⟩,⟨⟨⟨Z218,(R Z4706 u112 112),Z218,Z218⟩,⟨Z1209,Z5723,Z1209,Z1209⟩,⟨(R Z2212 u44 44),(R Z7514 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3616⟩,⟨⟨Z455,(R Z4888 u72 72),Z455,Z455⟩,⟨(R u29 Z1474 29),Z5968,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨(R u80 Z711 80),Z5278,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1640 80),(R Z6472 u116 116),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2768,Z4215⟩,⟨⟨(R u20 Z1005 20),Z5533,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1920 u103 103),Z6848,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u128 Z3245 128),(R (R Z4500 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4522 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1010 20),Z5541,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1943,Z6889,Z1943,Z1943⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u65 Z233 65),(R (R Z4717 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,(R Z5730 u103 103),Z1229,Z1229⟩,⟨(R u108 Z2224 108),Z7531,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3633⟩,⟨⟨(R u12 Z475 12),(R Z4903 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1485 93),Z5992,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3875⟩,⟨⟨(R Z745 u16 16),(R Z5291 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1659,(R Z6504 u92 92),Z1659,Z1659⟩,Z2779,Z4231⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4576 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z5570,Z1119,Z1119⟩,⟨Z1987,Z7083,Z1987,Z1987⟩,Z3373⟩,⟨⟨Z292,(R Z4799 u72 72),Z292,Z292⟩,⟨Z1322,(R (R Z5770 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2312 45),Z7652,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3690⟩,⟨⟨(R u12 Z515 12),Z5118,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1506 29),Z6120,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2515 113),(R Z3984 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5429,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z6596 u123 123),Z1755,Z1755⟩,Z2831,Z4347⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4628 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R (R Z5621 u56 56) u120 120),Z1155,Z1155⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z7207,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3456⟩,⟨⟨Z340,(R Z4825 u72 72),Z340,Z340⟩,⟨Z1375,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1375,Z1375⟩,(R u45 Z2332 45),Z3760⟩,⟨⟨(R Z561 u76 76),(R Z5171 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),Z6253,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2558 113),(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z933 u84 84),(R (R Z5477 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1818,Z6740,Z1818,Z1818⟩,Z3011,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4671,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1193,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1193,Z1193⟩,⟨(R Z2157 u44 44),Z7492,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3543⟩,⟨⟨Z372,(R (R (R Z4855 u56 56) u72 72) u120 120),Z372,Z372⟩,⟨(R u12 Z1419 12),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u45 Z2383 45),Z3820⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5230 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),(R Z6428 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2682 49),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R u20 Z994 20),(R (R Z5517 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u108 Z1853 108),(R Z6823 u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3176,(R (R Z4455 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4535 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z5549,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,Z6947,Z1960,Z1960⟩,Z3321⟩,⟨⟨Z259,Z4731,Z259,Z259⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5739 u56 56) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z7542,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3644⟩,⟨⟨Z495,Z5090,Z495,Z495⟩,⟨(R u93 Z1490 93),(R Z6008 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2490 49),Z3879⟩,⟨⟨(R u80 Z755 80),(R (R Z5299 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6528 u92 92) u123 123),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2783 u120 120),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4599,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R (R Z5577 u56 56) u112 112) u120 120),Z1134,Z1134⟩,⟨Z2001,Z7087,Z2001,Z2001⟩,Z3392⟩,⟨⟨(R Z296 u72 72),(R Z4804 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,(R (R Z5785 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R Z7689 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3710⟩,⟨⟨(R u12 Z520 12),(R (R Z5134 u56 56) u120 120),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1510 29),Z6140,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2519 113),(R Z4007 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5441,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,Z6616,Z1761,Z1761⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4355 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1169,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1169,Z1169⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z7307,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,Z3463⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4837 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1383,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1383,Z1383⟩,(R u45 Z2336 45),Z3764⟩,⟨⟨(R u12 Z568 12),(R (R Z5179 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1564 29),(R Z6284 u122 122),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2577 49),Z4123⟩,⟨⟨Z962,(R Z5486 u103 103),Z962,Z962⟩,⟨Z1824,Z6771,Z1824,Z1824⟩,Z3018,Z4422⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4693 u56 56) u112 112) u120 120),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1200,(R Z5700 u112 112),Z1200,Z1200⟩,⟨(R u108 Z2177 108),(R Z7501 u92 92),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3572⟩,⟨⟨(R Z379 u16 16),(R (R Z4868 u72 72) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R u45 Z2393 45),Z3842⟩,⟨⟨Z671,(R (R Z5243 u56 56) u120 120),Z671,Z671⟩,⟨Z1606,(R Z6444 u123 123),Z1606,Z1606⟩,(R u113 Z2720 113),Z4186⟩,⟨⟨(R u20 Z998 20),(R Z5524 u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1867 u116 116),(R (R Z6833 u92 92) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z3209 u122 122),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4539 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z5557,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1971,(R Z6953 u116 116),Z1971,Z1971⟩,Z3331⟩,⟨⟨Z267,(R Z4757 u72 72),Z267,Z267⟩,⟨(R u29 Z1266 29),(R Z5746 u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2298 45),(R Z7567 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3656⟩,⟨⟨Z505,Z5101,Z505,Z505⟩,⟨(R u93 Z1495 93),(R Z6024 u123 123),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2507 113),Z3883⟩,⟨⟨Z776,(R (R Z5309 u56 56) u120 120),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6548 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2787,Z4314⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4606 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R (R Z5583 u56 56) u120 120),Z1142,Z1142⟩,⟨Z2034,(R Z7107 u92 92),Z2034,Z2034⟩,Z3399⟩,⟨⟨Z302,(R Z4812 u72 72),Z302,Z302⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5798 u56 56) u120 120),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2323 109),(R Z7707 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3722⟩,⟨⟨Z551,Z5146,Z551,Z551⟩,⟨(R u93 Z1530 93),Z6156,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2524 49),(R Z4023 u72 72)⟩,⟨⟨Z901,(R (R Z5450 u56 56) u120 120),Z901,Z901⟩,⟨Z1770,(R (R Z6668 u116 116) u123 123),Z1770,Z1770⟩,(R u113 Z2939 113),Z4366⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4648 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1175,(R Z5655 u103 103),Z1175,Z1175⟩,⟨Z2107,(R Z7321 u92 92),Z2107,Z2107⟩,Z3506⟩,⟨⟨Z356,(R (R Z4841 u72 72) u103 103),Z356,Z356⟩,⟨(R (R Z1408 u92 92) u123 123),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,(R u109 Z2360 109),Z3771⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5188 u56 56) u120 120),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1568 29),(R Z6380 u116 116),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2587 49),Z4147⟩,⟨⟨(R Z984 u84 84),(R (R Z5495 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,Z6798,Z1834,Z1834⟩,(R u45 (R u29 Z3115 29) 45),(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4702 u112 112),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1204,(R (R Z5713 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2203,(R Z7506 u116 116),Z2203,Z2203⟩,Z3613⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),(R Z5930 u116 116),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2397 45),Z3852⟩,⟨⟨(R Z695 u16 16),Z5259,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6456,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2752,Z4203⟩,⟨⟨(R u20 Z1002 20),Z5530,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1894,Z6839,Z1894,Z1894⟩,(R Z3233 u64 64),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4551,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1111,Z1111⟩,⟨Z1975,(R Z7014 u123 123),Z1975,Z1975⟩,Z3339⟩,⟨⟨Z282,(R Z4769 u72 72),Z282,Z282⟩,⟨(R u93 Z1292 93),(R Z5753 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2302 45),(R (R Z7582 u92 92) u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3680⟩,⟨⟨(R Z509 u76 76),(R Z5110 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1502 29),Z6072,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2511 113),(R (R Z3958 u56 56) u120 120)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z5420,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨Z1736,Z6572,Z1736,Z1736⟩,Z2807,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5599,Z1146,Z1146⟩,⟨Z2041,Z7129,Z2041,Z2041⟩,Z3451⟩,⟨⟨Z320,(R Z4817 u72 72),Z320,Z320⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z5809 u112 112),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 Z2328 109),(R Z7742 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3737⟩,⟨⟨Z557,Z5164,Z557,Z557⟩,⟨(R u93 Z1534 93),(R Z6212 u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2530 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z929,(R Z5459 u112 112),Z929,Z929⟩,⟨(R Z1812 u103 103),Z6719,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2963,Z4400⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4658 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,(R (R Z5668 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u109 Z2122 109),Z7373,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3531⟩,⟨⟨Z363,(R Z4849 u72 72),Z363,Z363⟩,⟨(R Z1412 u123 123),(R (R (R Z5843 u56 56) u112 112) u120 120),(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R u109 Z2364 109),Z3794⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5218 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),Z6412,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2614 113),(R Z4159 u103 103)⟩,⟨⟨(R u20 Z990 20),(R (R Z5505 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z1846 108),Z6810,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4707 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1212 20),Z5724,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u108 Z2217 108),(R (R Z7516 u92 92) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3617⟩,⟨⟨Z459,(R (R (R Z4890 u56 56) u72 72) u120 120),Z459,Z459⟩,⟨(R u29 Z1475 29),Z5980,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2424 109),Z3866⟩,⟨⟨(R u80 Z712 80),(R (R Z5281 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6476,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2769,Z4219⟩,⟨⟨(R u20 Z1006 20),(R Z5534 u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1924,(R Z6850 u116 116),Z1924,Z1924⟩,(R u128 Z3246 128),Z4507⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20686 ok20686)
