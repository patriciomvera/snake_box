import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 8781388846397831544844) (lf 57349)) (node (lf 1286173) (lf 900819985864613942) (lf 1099008063262589036) (lf 1286173)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 10403086356) (lf 8523604055) (lf 8523604055))) (node (node (lf 11208417415) (lf 3342681) (lf 9003056024455457079316) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 6641530511643681980440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 9371756731943835041836) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 15973179502) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 734172511369134104) (lf 15570698344) (lf 96217938911367)) (node (lf 105015240155303) (lf 139648178307096) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 7822284277342989189172) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317522370664) (lf 1130538758749208632) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 30238247673875) (lf 1144003926154002462) (lf 1044925280483475492) (lf 30238247673875)) (node (lf 31339772796967) (lf 109961632350236) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 698136016694919176) (lf 65426781003799) (lf 65426781003799)) (node (lf 1720444884563640382) (lf 90169080578056) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335431) (lf 3277107) (lf 792724803412082702) (lf 1335431)) (node (lf 10551960982613777399830) (lf 12886237248) (lf 9076870042139403075640) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 11677319208) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 1130534358286712852) (lf 15101321425) (lf 15101321425))) (node (node (lf 110511187370117) (lf 3228003) (lf 792723704437309462) (lf 110511187370117)) (node (lf 3020251147) (lf 7895918115857467949080) (lf 3020251147) (lf 3020251147)) (node (lf 14295801989) (lf 9371846803936382615596) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 137999715860516) (lf 16040911047) (lf 16040911047))) (node (node (lf 114361021612168) (lf 10201096216) (lf 13154058308) (lf 114361021612168)) (node (lf 106114751783085) (lf 7895918118056491204636) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906513037) (lf 9371954894725486215220) (lf 15906513037) (lf 15906513037)) (node (lf 13724904574675183108148) (lf 108862053744710) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834823) (lf 123151745089571) (lf 1098975077242667046) (lf 100615582834823)) (node (lf 135802102669479) (lf 864777994169024542) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 891797947497889800) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 8560027915313891016712) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 108861583835156) (lf 4630683653)) (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 900825483422728232) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 137998776336406) (lf 1925351) (lf 1925351))) (node (node (lf 1206980094170578948) (lf 3178869) (lf 7674674279463350894614) (lf 1206980094170578948)) (node (lf 11068532865973856059404) (lf 8264916047727113371672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575395639430) (lf 100067235512366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 1044926383417786406) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944596496389) (lf 810737553593761820) (lf 16375513176) (lf 15944596496389)) (node (lf 31339638579237) (lf 7084324429206577840156) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 8265105215404137693238) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 138004682096728) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 1008900885470511148) (lf 9076689888258703278118) (lf 1253401)) (node (lf 35737953558553) (lf 9371720695450234617886) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 10403020812) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 1062946278210371592) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 6789149498030877360148) (lf 1543577607)) (node (lf 1368103) (lf 963886874261880867) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1008923970718318632) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 13153894427) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3391869) (lf 130852890460196) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 7896026202248525037592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 117659421818926) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735143) (lf 138005085290612) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516339658901) (lf 1144021518205829148) (lf 891809494249029668) (lf 99516339658901)) (node (lf 103916265447589) (lf 98966515908636) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 117661166649416) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577798329) (lf 1130538762775740532) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462601) (lf 900818892459933748) (lf 1071957878195994680) (lf 101715094462601)) (node (lf 12416622745) (lf 7084369466302363254814) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 10403037198) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 891787498916200456) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 9076897039547911536652) (lf 548871)) (node (lf 85837127663780156267462668) (lf 13087719478) (lf 9002893914660080746552) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 8265096195010743402526) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 138000521658388) (lf 17114603743) (lf 17114603743))) (node (node (lf 1122313) (lf 3490139) (lf 91269531746326) (lf 1122313)) (node (lf 31338833174537) (lf 85772107743256) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 7896026213243641315372) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 16510050422) (lf 7986864231) (lf 7986864231))) (node (node (lf 14026924173) (lf 774708756306296856) (lf 16510222454) (lf 14026924173)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 109963242962996) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986913395) (lf 107762542116932) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 98960543219752) (lf 8707908128071660404772) (lf 30238650327059)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783983) (lf 107761266884616) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1107982274886811662) (lf 1335443)) (node (lf 855771350710796430) (lf 954868679756505152) (lf 936856480538820676) (lf 855771350710796430)) (node (lf 499757) (lf 864790088797028392) (lf 499757) (lf 499757)) (node (lf 942181) (lf 1130538756333289492) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3424615) (lf 792724803948953622) (lf 1006739467)) (node (lf 11611234443) (lf 810731499300388888) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 139649520484396) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 1130534359360454692) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 954870333587488792) (lf 114362497499206) (lf 3422724115)) (node (lf 105564995961004) (lf 810733698323644444) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062963874826322060) (lf 8265006136212335362102) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443547829) (lf 1130533262130511942) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171532435) (lf 139646432993320) (lf 828753596807315494) (lf 118208171532435)) (node (lf 135801968320663) (lf 963857187447570462) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 137997836812296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326211) (lf 6789149491433807593480) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 129752305074196) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 14228414548) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 1008911876090232872) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1071941933532561430) (lf 1990891) (lf 1990891))) (node (node (lf 10537246859) (lf 3309941) (lf 8560181045397803286550) (lf 10537246859)) (node (lf 130304007577771) (lf 95667712540696) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 9371765740242601426990) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 1130537658029604902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 864780749122306076) (lf 134156257230956) (lf 29139004465157)) (node (lf 31339638464533) (lf 7895981168451274506268) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 7896107289032050409536) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 138005219033176) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 819750800632234030) (lf 1098969576328855590) (lf 31337759301641)) (node (lf 31339638497305) (lf 95668115193886) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 3326221) (lf 7674674271766769500168) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 9002758786880050085908) (lf 2617368583)) (node (lf 30239321546759) (lf 1008922875703066708) (lf 30239321546759) (lf 30239321546759)) (node (lf 1441187619047702584) (lf 7084333445201925619756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 13288824902) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3506557) (lf 101166210285606) (lf 1171471)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 8265096203806836424750) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538450182190) (lf 891813891691561016) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117110136316053) (lf 864777994370547742) (lf 1071953479344177188) (lf 117110136316053)) (node (lf 134702591025301) (lf 9371756723147742019612) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 9371900862525073948744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1908921) (lf 792714907404632072) (lf 1908921) (lf 1908921))) (node (node (lf 101165338640532) (lf 954862087988478004) (lf 107763951403076) (lf 101165338640532)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 828747553117241358) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 1044909887320686600) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 90169483231246) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 963870386754863158) (lf 936849883469054008) (lf 990895282651873428)) (node (lf 2056363) (lf 9371954882630858309662) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 1130511268542185492) (lf 17114587295) (lf 17114587295))) (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 108861718052886) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 9371648634557661675544) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953868501719538221060) (lf 105564659515436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798631) (lf 138000521789476) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879424137) (lf 819744752580083736) (lf 12348751928) (lf 11879424137)) (node (lf 131403384938639) (lf 6346391615862070296604) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 116560312827956) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 1130533261996294212) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 109955995164712) (lf 828759099599945766) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 7896161312436369653788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 1130493675550572552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089153) (lf 127552476479496) (lf 2089153) (lf 2089153)))) (node (node (node (lf 872488965) (lf 3277113) (lf 82473304375316) (lf 872488965)) (node (lf 8191210140077751713934) (lf 13422362659) (lf 936857580050448454) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 963869282075574312) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 1130493676490096662) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3309929) (lf 828759098526203926) (lf 9597722763)) (node (lf 15771984011) (lf 1008889885857480728) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504384708614) (lf 8265105209906579554348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282128667113555558440) (lf 1130538757407031332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 130855172161606) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 10469310492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 69826975260759) (lf 1107994370387132486) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 864785690951942188) (lf 9002839861568947552294) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 6641602572536254922782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691760790363645214744) (lf 1071941932593037320) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3449251) (lf 8707610875103090622472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 6125057704176870785044) (lf 11074117765)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 963880277192015912) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 11007123492) (lf 1990819) (lf 1990819))) (node (node (lf 10537246859) (lf 3252619) (lf 11812503588) (lf 10537246859)) (node (lf 130304007577765) (lf 7084360455804573614104) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 7896071250339426730030) (lf 44535120453641) (lf 44535120453641)) (node (lf 892973) (lf 138001864065092) (lf 892973) (lf 892973))) (node (node (lf 83418980840614172431630340) (lf 13087506460) (lf 792724804888477732) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 123158187999296) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 1130537662458789992) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48929945329673) (lf 1008901980485435427) (lf 9003056034351061729318) (lf 48929945329673)) (node (lf 106115288719541) (lf 9371729702649489375262) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 137998105247756) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 8781478916191355863048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 7231952420594004721684) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1144030866671910996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028280) (lf 8264925065921484406828) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 720923) (lf 15638241445) (lf 15638241445))) (node (node (lf 1215997189164187654) (lf 3408255) (lf 127554489745446) (lf 1215997189164187654)) (node (lf 11142112669538808283150) (lf 9371810764144247308312) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 9371954891426951331886) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983726) (lf 1044936279022436408) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283269) (lf 13087522846) (lf 8560118002699601379364) (lf 117110136283269)) (node (lf 134702322458773) (lf 7896026204447548293148) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 123159664394326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 9002677715489687502856) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1107994371796418630) (lf 1269787)) (node (lf 516123) (lf 7822284265248361283614) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 85221681332238) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 9003056017858387312648) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 9530179598) (lf 1335429)) (node (lf 34636696838159) (lf 1144014369366499382) (lf 1098979471933505592) (lf 34636696838159)) (node (lf 4362575925) (lf 11543085096) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 137998642118676) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490004103) (lf 3514795) (lf 129752439291926) (lf 13490004103)) (node (lf 10920940896786378440712) (lf 7084261376612771282968) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15369576645) (lf 9371810775139363586092) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 1130511269615927332) (lf 16577798375) (lf 16577798375))) (node (node (lf 96766553849992) (lf 864780748853870616) (lf 134152767569976) (lf 96766553849992)) (node (lf 8781442908838841073806) (lf 7084261378811794538524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13624713357) (lf 7896161325630509187124) (lf 13624713357) (lf 13624713357)) (node (lf 7852679253) (lf 1130537660042870852) (lf 7852679253) (lf 7852679253))) (node (node (lf 118207768879251) (lf 116561319460904) (lf 96768164036646) (lf 118207768879251)) (node (lf 101717107957927) (lf 9371954881531346681884) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 828747552714588168) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 91269397528596) (lf 1409392645)) (node (lf 352291) (lf 954873077803057187) (lf 1044949469739286608) (lf 352291)) (node (lf 864795044384964764) (lf 900819985864507432) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925349) (lf 882790749182656534) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 1062946279149895702) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7379472332187444281368) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575462789314) (lf 7822230230848925761582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925227) (lf 1130504672680280102) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 1144021517937393688) (lf 135253889826896) (lf 1220629)) (node (lf 12282388627) (lf 1144000075715117084) (lf 12282388627) (lf 12282388627)) (node (lf 1712329) (lf 139650191573046) (lf 1712329) (lf 1712329)) (node (lf 13798732086116386258998) (lf 127553751547992) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7896026205551489900690) (lf 954870334929666092) (lf 891803991590617126) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 94568603549726) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 1107970729612066824) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 891809492369981448) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 7305649324896429572116) (lf 13221798021)) (node (lf 1026919682631049378) (lf 17046683683) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 14362001448) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1441947) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155205) (lf 3449251) (lf 114360215797796) (lf 1155205)) (node (lf 130303739076749) (lf 7084369463003828371480) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 7822320302841473335342) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307833233580) (lf 138004279984232) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 8560036937906308562980) (lf 99516339626131)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 9371900858127027437632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023669) (lf 1130537662727225452) (lf 2023669) (lf 2023669))) (node (node (lf 10330573028832560988180) (lf 864790088797028387) (lf 936849889374634040) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 7822230222052832739358) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 1130537656284774412) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 7674728314962298044424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3178841) (lf 8781478922788425629716) (lf 13355786375)) (node (lf 819750800901554310) (lf 1144037463741677664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953526449) (lf 7379508371979579588652) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 16846225512) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3539327) (lf 12349472824) (lf 10671480967)) (node (lf 11142328850567594819598) (lf 9371846792941266337816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 7896026217641687826484) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976937) (lf 1130534360702631992) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230218758660702340) (lf 963857187447529502) (lf 891802892078989348) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 7822284264148849655836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 9371909876321398472788) (lf 48934106587159) (lf 48934106587159)) (node (lf 208914457788476) (lf 6789077433839769534472) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1286299) (lf 1144013272338382900) (lf 127555160834136) (lf 1286299)) (node (lf 1548467) (lf 7822320294045380313118) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1098963530759962638) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 108861046964236) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 747674509863337996) (lf 90117)) (node (lf 10478020865789331144716) (lf 12214255651) (lf 1099009162774216814) (lf 10478020865789331144716)) (node (lf 1564843) (lf 123155906297886) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 16845537300) (lf 6376054815) (lf 6376054815))) (node (node (lf 13355901063) (lf 3359067) (lf 9076870022348193775636) (lf 13355901063)) (node (lf 31338833174565) (lf 6715317487938654404632) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 16846274670) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 734173610880778264) (lf 15839133804) (lf 783713206178758790)) (node (lf 97318524477583) (lf 7896161310237346398232) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747652) (lf 7896071253637961613364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317522370640) (lf 891820488761327684) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 30238650343447) (lf 1144001175226966046) (lf 1071946878650351652) (lf 30238650343447)) (node (lf 34638441930791) (lf 7896107269240841109532) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426780905495) (lf 698139315229851656) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563509310) (lf 91268592222216) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597575) (lf 3391797) (lf 6789149494732342476814) (lf 1597575)) (node (lf 10551960982613777399822) (lf 12885450816) (lf 9076897063737167347768) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 963865983540641832) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 1098963531162615828) (lf 15101305041) (lf 15101305041))) (node (node (lf 13490135177) (lf 3260771) (lf 7305649325995941199894) (lf 13490135177)) (node (lf 3154468875) (lf 8264852997332330070040) (lf 3154468875) (lf 3154468875)) (node (lf 8412670170696942895236) (lf 116559775957036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1044925283906158628) (lf 16040911015) (lf 16040911015))) (node (node (lf 114361021595784) (lf 13087473688) (lf 127556503011396) (lf 114361021595784)) (node (lf 11879702701) (lf 8264852999531353325596) (lf 11879702701) (lf 11879702701)) (node (lf 15906414733) (lf 105565330604086) (lf 15906414733) (lf 15906414733)) (node (lf 16443662549) (lf 138001997561926) (lf 16443662549) (lf 16443662549))) (node (node (lf 118207768879239) (lf 123156241842216) (lf 1107982276497424422) (lf 118207768879239)) (node (lf 135802102669463) (lf 900806791724859422) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 1130512367248523272) (lf 48934106505241) (lf 48934106505241)) (node (lf 3285391) (lf 8707601867903835865096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 114359142055956) (lf 4630814725)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 12885426216) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1044920335768289302) (lf 1990887) (lf 1990887))) (node (node (lf 1206988890263601156) (lf 3195253) (lf 828744800714293270) (lf 1206988890263601156)) (node (lf 11068532865973856010252) (lf 9371720692151699734552) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 7822239238048180518958) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 1130531060959739942) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 16509747288) (lf 29139004497941)) (node (lf 64325255864371) (lf 7379472334386467536924) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309199059) (lf 9371954895824997842998) (lf 16309199059) (lf 16309199059)) (node (lf 17114783959) (lf 134150821412952) (lf 17114783959) (lf 17114783959))) (node (node (lf 13745439023113) (lf 1008913530458210348) (lf 8560226090190170095654) (lf 13745439023113)) (node (lf 31339772715033) (lf 6715398556030482104350) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 1098975075229401096) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 7231871355800711905300) (lf 2617319431)) (node (lf 30239724216359) (lf 963886879429279828) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 1144031961552699432) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 13154607172) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537246853) (lf 3416479) (lf 134151425392676) (lf 10537246853)) (node (lf 8707709976289488486540) (lf 8264961083723387158552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 138005219508342) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525703317) (lf 810737553727979550) (lf 96768029818916) (lf 117108525703317)) (node (lf 103916265447573) (lf 7822230220953321111580) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 123158724870216) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007273) (lf 5534689829625983565832) (lf 2007273) (lf 2007273))) (node (node (lf 101715094446217) (lf 900818886352986164) (lf 1098979475960266808) (lf 101715094446217)) (node (lf 12953526425) (lf 100066161770526) (lf 12953526425) (lf 12953526425)) (node (lf 794717) (lf 738675560569667598) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 8560181037701221892104) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 9076464695083194810382) (lf 548875)) (node (lf 103914386137229) (lf 954863187500105782) (lf 9076680890955053170744) (lf 103914386137229)) (node (lf 1466523) (lf 9371900839435329765406) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 828747553519894548) (lf 15101321375) (lf 15101321375))) (node (node (lf 40134926082057) (lf 3539291) (lf 11812388886) (lf 40134926082057)) (node (lf 57728185999399) (lf 7822122132363240767512) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 16846340214) (lf 7449927751) (lf 7449927751))) (node (node (lf 11879440521) (lf 774702703288090648) (lf 107764488110136) (lf 11879440521)) (node (lf 131403384971431) (lf 9371909843336049639448) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249731208) (lf 7822320306140008218676) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7852679219) (lf 138001863344196) (lf 7852679219) (lf 7852679219))) (node (node (lf 47830836371475) (lf 100066497314856) (lf 9003056033251550101540) (lf 47830836371475)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 10402988040) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718431) (lf 108860778528776) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1597587) (lf 3424567) (lf 9002839848374808018958) (lf 1597587)) (node (lf 999886538786652302) (lf 963875879145463872) (lf 8560226106682844512324) (lf 999886538786652302)) (node (lf 499741) (lf 900818886352863272) (lf 499741) (lf 499741)) (node (lf 827459) (lf 10403102742) (lf 827459) (lf 827459))) (node (node (lf 2885787659) (lf 3178857) (lf 6789149499130388987926) (lf 2885787659)) (node (lf 15772000427) (lf 864774695634141208) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 7896161321232462676012) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 1098968479434702884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82814444134824463330082835) (lf 963859940656201752) (lf 13288276038) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 819740897712603164) (lf 1466419) (lf 1466419)) (node (lf 1062970472298791052) (lf 9371810780636921724982) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16443416757) (lf 1071965573368102982) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145171) (lf 139651063988264) (lf 8560118003799113007142) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1008893184392364062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 1044920334828765192) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 130851816718356) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 14227767363) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1144019866924613672) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1098963531296833558) (lf 1925315) (lf 1925315))) (node (node (lf 11610988683) (lf 3342709) (lf 936831191771381782) (lf 11610988683)) (node (lf 130303739125925) (lf 7822203197156533583896) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1130538757541249062) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 900827138327379996) (lf 135255768875116) (lf 46731190509573)) (node (lf 64325255864357) (lf 8264916049926136627228) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 9371846814931498893376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 1130533264412213352) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 11678277678) (lf 1107976775717814310) (lf 48929945346057)) (node (lf 35737953443865) (lf 7822203200455068467230) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827027) (lf 891797947766325260) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 828737104132898824) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 9076545763175022510100) (lf 4764852231)) (node (lf 56628003266567) (lf 1008922877850550356) (lf 56628003266567) (lf 56628003266567)) (node (lf 1441187619047702584) (lf 7379481350381815316524) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 16845946950) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3539325) (lf 108862791794726) (lf 25840603750411)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745161) (lf 9371900848231422787630) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485231) (lf 1130512370469748792) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626117) (lf 900806791725080606) (lf 1107982276363206692) (lf 99516339626117)) (node (lf 103915996881045) (lf 7084369465202851627036) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 117661971955796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135256306679992) (lf 6789068426640514777096) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 828746454143238280) (lf 954862082686738484) (lf 108863463030854) (lf 828746454143238280)) (node (lf 499739) (lf 9371765731446508404766) (lf 499739) (lf 499739)) (node (lf 761885) (lf 882790748645785614) (lf 761885) (lf 761885)) (node (lf 3490077) (lf 1098953083654438920) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 11812323342) (lf 1106053)) (node (lf 990895282651873420) (lf 963877534855512118) (lf 9076734934150581715000) (lf 990895282651873420)) (node (lf 2056347) (lf 810742494416699432) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 891797948303196180) (lf 1843297) (lf 1843297))) (node (node (lf 9740205152083657170950) (lf 3440993) (lf 114359276273686) (lf 9740205152083657170950)) (node (lf 57727112224777) (lf 6346391613663047041048) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 7822284272944942678060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 828752501791981604) (lf 6912794663) (lf 6912794663))) (node (node (lf 14026907785) (lf 819738699561877528) (lf 127555697705016) (lf 14026907785)) (node (lf 131404458745999) (lf 6420178592157042720796) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663115) (lf 117659824472116) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 1071964473856475204) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 109964249595944) (lf 882802295128490022) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 8265096193911231774748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 747682759421771784) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1843393) (lf 129751499767816) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 6789077440436839301140) (lf 1409359877)) (node (lf 1335331) (lf 13423108168) (lf 8560226107782356140102) (lf 1335331)) (node (lf 12685058221) (lf 1008905279020367912) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 747682760361295894) (lf 942147) (lf 942147))) (node (node (lf 13624254603) (lf 3342697) (lf 891809493309505558) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 1143997876691861528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 9371909854331165917228) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 96768163627035) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 1143997876691820568) (lf 135253218738246) (lf 12013723795)) (node (lf 12282405043) (lf 954848888546983964) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 116560447045686) (lf 6510223433) (lf 6510223433)) (node (lf 69826975162455) (lf 1130538759688732742) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145159) (lf 11544059948) (lf 9076626837863919976486) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 6715389548831227346974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210304249880) (lf 1130534357481406472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3482023) (lf 9002758780282980319240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 792723704303091732) (lf 13221601413)) (node (lf 125906229502117) (lf 15033720928) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1008916274136809512) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 16845668388) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3277175) (lf 101166076067876) (lf 11610988683)) (node (lf 103915728511117) (lf 98966247473176) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745223) (lf 8265006131814288850990) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 138001998282822) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321931657363) (lf 954852741669879836) (lf 6789149506826970382372) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 7379481341585722294300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 139650862661696) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323383) (lf 1108013062084804712) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092846101) (lf 1144021519413788718) (lf 9076897053841562697766) (lf 48932092846101)) (node (lf 101717107974297) (lf 7084360459103108497438) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 9002839845076273135624) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 7305739396888977145876) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 1144031964036055126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223011896) (lf 9371729710346070769708) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 1269848) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 130853024677926) (lf 9961448981879698046982)) (node (lf 11142328850567594852390) (lf 109961363914776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 7084369478396991160372) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407344877742) (lf 1130531062167699512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6641530511650192507012) (lf 954852741804097566) (lf 8707691955289546227748) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 8264961085922410414108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 139652339056726) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994790492) (lf 9076464691784659927048) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 237595) (lf 1008905279020367907) (lf 1044949474571255888) (lf 237595)) (node (lf 417835) (lf 7896071241543333707806) (lf 417835) (lf 417835)) (node (lf 1810645) (lf 1044920335231418382) (lf 1810645) (lf 1810645)) (node (lf 3440927) (lf 9076897037348888281096) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 135249460641806) (lf 1597573)) (node (lf 52228882882575) (lf 1144021519950659638) (lf 1107986671322464312) (lf 52228882882575)) (node (lf 4362575917) (lf 1008900880973791272) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1044920335634071572) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370119) (lf 3539297) (lf 130851950936086) (lf 110511187370119)) (node (lf 10920940896786378424328) (lf 7379409281792660979736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13490495621) (lf 109962706092076) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 891802896575283236) (lf 15638257863) (lf 15638257863))) (node (node (lf 114358739894408) (lf 864774695835664408) (lf 135252279214136) (lf 114358739894408)) (node (lf 8781505959783715651726) (lf 7379409283991684235292) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832771269) (lf 8265096207105371308084) (lf 14832771269) (lf 14832771269)) (node (lf 7852679221) (lf 1107993270875504708) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301511) (lf 117658683621416) (lf 1044931881714122790) (lf 87421443301511)) (node (lf 105015777091751) (lf 774706000279437342) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 1130504670667014152) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 792723703497785352) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 11812372500) (lf 2483134469)) (node (lf 417827) (lf 954873077803057219) (lf 1108019656671527000) (lf 417827)) (node (lf 1564735) (lf 12214255656) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3408241) (lf 1071953478404653078) (lf 1155085)) (node (lf 59926403915789) (lf 94568200896536) (lf 59926403915789) (lf 59926403915789)) (node (lf 963880284776317062) (lf 8264952088618760306734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 1130511269750145062) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496403) (lf 878288799225069596) (lf 15570108504) (lf 15944596496403)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 1843409) (lf 7896161326730020814902) (lf 1843409) (lf 1843409)) (node (lf 13798700558169410289718) (lf 138004279394392) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026202252887867526) (lf 963864884028997667) (lf 8707755006783841157158) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 7822194193255813709854) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 936845488643768328) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 9002749779680795328532) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 17046986878) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 15033172008) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 2056368) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611119757) (lf 3187075) (lf 11006574628) (lf 11611119757)) (node (lf 130304812884109) (lf 7379517368183718068248) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874309) (lf 7896107279136445759534) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 138004548419692) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 1008913529384468508) (lf 8707610890496253411364) (lf 117108525670547)) (node (lf 101716973740181) (lf 8264925057125391384604) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 8265105220901695832128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896681) (lf 1130537662861443182) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330573028832560988168) (lf 864790095440904244) (lf 101166881636408) (lf 10330573028832560988168)) (node (lf 12416639129) (lf 7896017198347805163550) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 1107970729880502284) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 882780299661443080) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3211609) (lf 9002839851673342902292) (lf 10134610055)) (node (lf 1035927981531652258) (lf 5829873772398985314328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 98967589650476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 15838576667) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 98966985793588) (lf 13288996934) (lf 11745222791)) (node (lf 97318524510375) (lf 116558433779736) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 8264961099116549947444) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976913) (lf 1098979474550980664) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230220957683957892) (lf 963859941058854942) (lf 8560181053094384680996) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 7896071240443822080028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 9371954912317672259668) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711431637323710524) (lf 7305586267904576503816) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1302683) (lf 1144013269854871604) (lf 129754184122456) (lf 1302683)) (node (lf 1548459) (lf 7896107270340352737310) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1107970730014720014) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 129751768203276) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 96766419206156) (lf 548869)) (node (lf 10478164998020038606868) (lf 12215148598) (lf 1108019660563857524) (lf 10478164998020038606868)) (node (lf 1564827) (lf 139648580960286) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 1130493676355878932) (lf 8523603999) (lf 8523603999))) (node (node (lf 13356032135) (lf 3391835) (lf 9076897043945958047764) (lf 13356032135)) (node (lf 22542605918217) (lf 7084252369413516525592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 100067101294636) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 16846323828) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722761) (lf 711652308504789016) (lf 15973351534) (lf 9597722761)) (node (lf 131403519221927) (lf 8265096191712208519192) (lf 131403519221927) (lf 131403519221927)) (node (lf 936859236700815496) (lf 8265006135112823734324) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317522337872) (lf 1130512371275055172) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 47830836387863) (lf 98959536488483) (lf 1098968476817227812) (lf 47830836387863)) (node (lf 31339772698647) (lf 8265042150715703230492) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 1130484879457419272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1720444884026638398) (lf 11812274184) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1204363) (lf 3424565) (lf 828759097989333006) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 13087801408) (lf 7674737355146901635140) (lf 86441664369572064459407374)) (node (lf 499765) (lf 1008901980485435432) (lf 499765) (lf 499765)) (node (lf 123709958095056) (lf 1130537656821645332) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 900803497552822404) (lf 3309923) (lf 738672808166719510) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 9371657641756916432920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 117659287601196) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130533259848810532) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 954852741401444376) (lf 130855037943876) (lf 1204243)) (node (lf 12953460911) (lf 9371657643955939688476) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472298791108) (lf 7822284278442500816950) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16443662517) (lf 1044943975603830854) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782161559) (lf 123158389325864) (lf 7231952430489609371686) (lf 118209782161559)) (node (lf 100617327796375) (lf 10603528222) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 1130517864806744072) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 9002749773083725561864) (lf 3293443) (lf 3293443)))) (node (node (node (lf 78582687194285503361908741) (lf 3473729) (lf 9932832788) (lf 78582687194285503361908741)) (node (lf 1351717) (lf 1144024264971190339) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 954868679756480552) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1130531059885998102) (lf 1892547) (lf 1892547))) (node (node (lf 1206988891270258698) (lf 3228021) (lf 9076626829067826954262) (lf 1206988891270258698)) (node (lf 97318390292645) (lf 7084333434206809341976) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 7896026214343152943150) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 819740898585133084) (lf 130857453863016) (lf 46731190542357)) (node (lf 64324987412517) (lf 94568469331996) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 109964048269376) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 138005084799064) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301653) (lf 1144008874291871788) (lf 1062940778773020710) (lf 31337759301653)) (node (lf 35737953542185) (lf 7084333437505344225310) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 138000521592844) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 1107982274484158472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 7305658332095684329492) (lf 4764803079)) (node (lf 25841275035655) (lf 963886874261880899) (lf 25841275035655) (lf 25841275035655)) (node (lf 9371810785588483047582) (lf 1144037459110920232) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 16845930564) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988677) (lf 3441021) (lf 135250937036836) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 9371765728147973521432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 139649654702126) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523735087) (lf 882806692436803640) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516071190661) (lf 810734798842003486) (lf 1044931881579905060) (lf 99516071190661)) (node (lf 101716973625493) (lf 7896017197248293535772) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 139651399532616) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007225) (lf 81372987424776) (lf 2007225) (lf 2007225))) (node (node (lf 828746454143238280) (lf 12080930868) (lf 1107986675215024184) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 7822239229252087496734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321693) (lf 1130493675953225742) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 936823495189987336) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 82472901722126) (lf 286739)) (node (lf 846763051944411276) (lf 954863182198366262) (lf 891813887195267128) (lf 846763051944411276)) (node (lf 2056371) (lf 8265105202209998159902) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 101165136543766) (lf 9740205143286557491204)) (node (lf 57727112241161) (lf 7895909108658213191704) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 747687708499165220) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026924169) (lf 810737553325326360) (lf 108863999754296) (lf 14026924169)) (node (lf 131403384971407) (lf 9371954879332323426328) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 7896107282434980642868) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 1044942876092203076) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 105564055535656) (lf 9003083054849314373668) (lf 30238650327047)) (node (lf 65424633258007) (lf 123155772080156) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 16845438984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9408965512754617893054) (lf 114358336749576) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 9076626824669780443150) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 1144019866924638272) (lf 1044942872669519940) (lf 999903581552459926)) (node (lf 12953559221) (lf 12080021544) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 16845553686) (lf 827427) (lf 827427))) (node (node (lf 2885804043) (lf 3211625) (lf 7305658333195195957270) (lf 2885804043)) (node (lf 11745452171) (lf 900803493189976088) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 8265096202707324796972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 1130537657895387172) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 127556637229126) (lf 10134659219)) (node (lf 3691421747) (lf 864776894657396764) (lf 3691421747) (lf 3691421747)) (node (lf 1062970471896088716) (lf 109963377180726) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1103514964915290292) (lf 1130534361642156102) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488007) (lf 810742494416699427) (lf 8707691956389057855526) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 1144001175226744862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 1130531058946473992) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3375365) (lf 747672310840082440) (lf 3375365) (lf 3375365)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 134150351650836) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 14228676692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 13422362664) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1130537656955863062) (lf 1925283) (lf 1925283))) (node (node (lf 1155211) (lf 3162487) (lf 9076843001849941131286) (lf 1155211)) (node (lf 103915728511141) (lf 7895990173451506008088) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852103) (lf 105564793733166) (lf 48933703852103) (lf 48933703852103)) (node (lf 893035) (lf 101166882185272) (lf 893035) (lf 893035))) (node (node (lf 46732801187861) (lf 10940022812) (lf 135255903092846) (lf 46732801187861)) (node (lf 64325255864341) (lf 9371720694350722990108) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 116561118134336) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 1071984265065775208) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48932092846103) (lf 13087653934) (lf 8707908129171172032550) (lf 48932092846103)) (node (lf 11511025036863824265240) (lf 7895990176750040891422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827019) (lf 1130512367516958732) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 8560117987306438590472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 828759098391986196) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 1144030864524427348) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 95669054717996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 13959913552) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750407) (lf 3359103) (lf 114360350015526) (lf 25840603750407)) (node (lf 61026049810447) (lf 7896071238244798824472) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485861384) (lf 8265105211006091182126) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452463) (lf 101165472350264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 10940039198) (lf 7305739405685070168100) (lf 117108525670533)) (node (lf 134702859460773) (lf 100066027552796) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364884) (lf 123159530176596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 7231790284410349322248) (lf 2089211) (lf 2089211))) (node (node (lf 101165338640520) (lf 963869287243235380) (lf 1044943977013116998) (lf 101165338640520)) (node (lf 516147) (lf 7379562407478526738462) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 891797947900542990) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 1107960283043397640) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 101164599672846) (lf 1138821)) (node (lf 8117414155484147122316) (lf 1008913531129298998) (lf 1062950674377670712) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 864785690750451752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 1130512368053829652) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205152083657170948) (lf 3473761) (lf 10067050518) (lf 9740205152083657170948)) (node (lf 57728185999369) (lf 6420178589958019465240) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118569510) (lf 1130504672546062372) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 14027202701) (lf 878301993096364056) (lf 129754720993336) (lf 14027202701)) (node (lf 7010555477762724118670) (lf 6641539521041959993372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415749) (lf 123157382692916) (lf 14027415749) (lf 14027415749)) (node (lf 9224480056519836713138) (lf 1130534361507938372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 1335336) (lf 891809494383247398) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 9371900838335818137628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 1130494775062216712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17047486656) (lf 130851011411976) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 675621313871790100) (lf 2483101701)) (node (lf 303139) (lf 13422362691) (lf 1044943972181147718) (lf 303139)) (node (lf 12685058205) (lf 1144013269854748712) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 138000521674774) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3244399) (lf 936845489583292438) (lf 11476787339)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 9371954890327439704108) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 138000521805862) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161207443) (lf 1144003925751349272) (lf 13959364688) (lf 14161207443)) (node (lf 12148170899) (lf 963856087935942684) (lf 12148170899) (lf 12148170899)) (node (lf 184724396580936) (lf 117659958689846) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826975031351) (lf 138002668650576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 954857689941966892) (lf 882796792335859750) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7084324430306089467934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1098963530357309448) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 828759097586679816) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 6789140490831622602772) (lf 11074183301)) (node (lf 125905692565637) (lf 15033172035) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 1144024264971190312) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 11141341222) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3309943) (lf 107763145932836) (lf 10537246853)) (node (lf 130304812916909) (lf 7896017195049270280216) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964745) (lf 9371810776238875213870) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 138002669371472) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 954870333855924252) (lf 7231871364596804927524) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 95667980976156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 7896161332227578953792) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310192311) (lf 1130538761970434152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846089) (lf 819754099167117364) (lf 882806693846089784) (lf 48932092846089)) (node (lf 12416639157) (lf 7379508364282998194206) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 9076626821371245559816) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 828743701202665492) (lf 10134560903)) (node (lf 100617059360903) (lf 1144031961552699459) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575601) (lf 6715425585324827770924) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 2056280) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 3473791) (lf 134151559610406) (lf 10671480971)) (node (lf 11142328842320922066958) (lf 7822320290746845429784) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035271) (lf 100067638165556) (lf 128107132035271) (lf 128107132035271)) (node (lf 139654017663150) (lf 1130533261190987832) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822122132367603810436) (lf 954849988058832926) (lf 9002839860469435924516) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 9371765730346996776988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 139653010145376) (lf 1761367) (lf 1761367)) (node (lf 208914994790460) (lf 82472499068936) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 253979) (lf 1008905283517022260) (lf 1098992670099800144) (lf 253979)) (node (lf 11584834534455200006170) (lf 8265006123018195828766) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832803997) (lf 1071941932995690510) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 82472767504396) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 792723703900438542) (lf 1138823)) (node (lf 10551816850382935736334) (lf 900825483422752832) (lf 9003074058645175894072) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 819750793317302312) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 1130531059751780372) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10268778629) (lf 3162467) (lf 134150485868566) (lf 10268778629)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1130512369127571492) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489046913160) (lf 900803493190197272) (lf 108864805060676) (lf 936845489046913160)) (node (lf 8781505959783715618958) (lf 86871887822876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906513093) (lf 9371900851529957670964) (lf 15906513093) (lf 15906513093)) (node (lf 7852564533) (lf 1130538759554515012) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985504407) (lf 117653516083240) (lf 1062946280223637542) (lf 100615985504407)) (node (lf 105015777091735) (lf 783713199668396062) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 882790748243132424) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 6789140484234552836104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 101165002326036) (lf 4630618117)) (node (lf 1351843) (lf 954873085252239432) (lf 9076870068527682142312) (lf 1351843)) (node (lf 4362592311) (lf 954863182198259752) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 3457393) (lf 1107982275423682582) (lf 24740957888523)) (node (lf 11068532865973856059428) (lf 7822194189957278826520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035937878814244998) (lf 7084369475098456277038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742763) (lf 1130512369261789222) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004465171) (lf 107212853018652) (lf 15838576728) (lf 29139004465171)) (node (lf 8929043885775664726162) (lf 6641602571436743295004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 8265096208204882935862) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086115580952630) (lf 138004547862616) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026205551489900678) (lf 963864884029186092) (lf 8781541983078813581350) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 7895981169550786134046) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 698139315498287116) (lf 778267) (lf 778267)) (node (lf 3260681) (lf 96766150770696) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3227975) (lf 9076536755975767752724) (lf 1105927)) (node (lf 1026919682161262724) (lf 17046683715) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325175) (lf 17046683688) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 12349300792) (lf 7047258149) (lf 7047258149))) (node (node (lf 1286285) (lf 3219847) (lf 127554355527716) (lf 1286285)) (node (lf 6936768500368374268044) (lf 100065759117336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 9371846805035894243374) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735147) (lf 130853695766555) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283283) (lf 1144003926019784732) (lf 9002758795676143108132) (lf 117110136283283)) (node (lf 99517816152213) (lf 9371729701549977747484) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 9371909865326282195008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023657) (lf 1108016360619688046) (lf 2023657) (lf 2023657))) (node (node (lf 84122774184073) (lf 864790088998453300) (lf 1044936280431722552) (lf 84122774184073)) (node (lf 106115288703129) (lf 8264952079822667284510) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 698139315632504846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 9076626827968315326484) (lf 11208351879)) (node (lf 1035923583015338118) (lf 702645107438092312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 7822230229749414133804) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 15838961772) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 1335363) (lf 13960085584) (lf 11745353871)) (node (lf 97318524510351) (lf 117657945423896) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 9371765743541136310324) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944145) (lf 1130537659237564472) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822230220957885309060) (lf 963857187447791646) (lf 9002902910864219226148) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 8265006121918684200988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 698134917183275016) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 7674521149379438624776) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 864791188510081078) (lf 135251742343256) (lf 1269907)) (node (lf 1548443) (lf 9371846796239801221150) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 698140415546802196) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 135249326424076) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 9002839847275296391180) (lf 155655)) (node (lf 10478164998020038606860) (lf 12214362166) (lf 882806687940509752) (lf 10478164998020038606860)) (node (lf 2056383) (lf 7896161313535881281566) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1130494775867523092) (lf 15101321431) (lf 15101321431))) (node (node (lf 7305658333200028598407) (lf 3440987) (lf 90170020102166) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 7379400274593406222360) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 7822239236948668891180) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 16509747227) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879440525) (lf 89620398538776) (lf 16376004724) (lf 11879440525)) (node (lf 105015240155279) (lf 9371900836136794882072) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044945627757707400) (lf 9371810779537410097204) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317388120144) (lf 1130517868833275972) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 47832447000599) (lf 98966985670696) (lf 1107975676206186532) (lf 47832447000599)) (node (lf 65424767508519) (lf 9371846795140289593372) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 698140414741495816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884494345342271550) (lf 101164197019656) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1044931880103510030) (lf 1597579)) (node (lf 105014031999119) (lf 954868679756480547) (lf 891820484265033796) (lf 105014031999119)) (node (lf 4094009373) (lf 819754091852234792) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1107970730417373204) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3342691) (lf 9076536757075279380502) (lf 1138699)) (node (lf 11745468587) (lf 774702701744554008) (lf 11745468587) (lf 11745468587)) (node (lf 56630687883271) (lf 123156845821996) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 1071946881670430756) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 135253084520516) (lf 1543675923)) (node (lf 12953460909) (lf 783712100156768284) (lf 12953460909) (lf 12953460909)) (node (lf 990906280788394124) (lf 7896071254737473241142) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443547861) (lf 1130531063107223622) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615985488019) (lf 139648916504616) (lf 7305739406784581795878) (lf 100615985488019)) (node (lf 105015642742935) (lf 954849988058611742) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 85221278679048) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 792724803009429512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 127553281785876) (lf 9463472261)) (node (lf 29140078370853) (lf 14227767331) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 963875879145439272) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1130533258909286422) (lf 1892515) (lf 1892515))) (node (node (lf 1206988891270258692) (lf 3277173) (lf 891795195497594902) (lf 1206988891270258692)) (node (lf 97318390292621) (lf 7379481339386699038744) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964805) (lf 8264961095818015064110) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 1130534359494672422) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 878301993364799516) (lf 135255500439656) (lf 46732801155093)) (node (lf 64324987412501) (lf 7822194192156302082076) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 7822320312737077985344) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 135250333057112) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 819750793317302307) (lf 1071947978161979430) (lf 48929945346069)) (node (lf 35737953542169) (lf 7379481342685233922078) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 828747552983023628) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 7305739390291907379208) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3244363) (lf 747678907909849108) (lf 1543626759)) (node (lf 56628003282983) (lf 963886881576763476) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581121) (lf 6715398563727063498796) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 13288128539) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119757) (lf 3473789) (lf 11812519974) (lf 11611119757)) (node (lf 8707709976289488437388) (lf 7379562404179991855128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852041) (lf 7896161322331974303790) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324271) (lf 1130511270958104632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108257235077) (lf 819744752982736926) (lf 1062946280089419812) (lf 117108257235077)) (node (lf 134702591025317) (lf 8264952078723155656732) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 7896161336625625464904) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580601) (lf 6124985639985762959368) (lf 16443580601) (lf 16443580601))) (node (node (lf 84122707067016) (lf 12080144436) (lf 891820490170613828) (lf 84122707067016)) (node (lf 516157) (lf 7896026205547059920926) (lf 516157) (lf 516157)) (node (lf 761941) (lf 138000521609230) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3375401) (lf 792716007318929422) (lf 548883)) (node (lf 990878240020267148) (lf 954870335600754742) (lf 9002902921859335503928) (lf 990878240020267148)) (node (lf 1400987) (lf 9371909846634584522782) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 882790749048438804) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205152082650513412) (lf 3375457) (lf 107762206408726) (lf 9740205152082650513412)) (node (lf 31338833158153) (lf 8264843990133075312664) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910847266882) (lf 7379562415175108132908) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798663) (lf 1130494776941264932) (lf 7986798663) (lf 7986798663))) (node (node (lf 14027202703) (lf 810731500307120152) (lf 114361557975096) (lf 14027202703)) (node (lf 131404458746023) (lf 711654505716105244) (lf 131404458746023) (lf 131404458746023)) (node (lf 1486246156182241290) (lf 9371846808334429126708) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16443662547) (lf 1130531062973005892) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 109962102112296) (lf 9076897052742051069988) (lf 47830836371463)) (node (lf 65424633159703) (lf 139648446742556) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 738675560167014408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089185) (lf 9127526408) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1089541) (lf 3211577) (lf 9076897040647423164430) (lf 1089541)) (node (lf 999903581552459918) (lf 1144021520621748288) (lf 9003083072441500418116) (lf 999903581552459918)) (node (lf 12953559213) (lf 954862082686615592) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 738675561106538518) (lf 942183) (lf 942183))) (node (node (lf 5033287691) (lf 3260777) (lf 747680007421476886) (lf 5033287691)) (node (lf 15772016811) (lf 10200875032) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 9371900847131911159852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047028777) (lf 1107975678689460260) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 129755660517446) (lf 12013707411)) (node (lf 3691405331) (lf 900805692213231644) (lf 3691405331) (lf 3691405331)) (node (lf 1062970472298741900) (lf 7896107283534492270646) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2023543) (lf 1130537660177088582) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 878300894926897196) (lf 8781478932684030279718) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 6420241643651337650206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565912) (lf 1130533257969762312) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3416479) (lf 8560036922513145774088) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 135249863294996) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 14362001475) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 954873077803057192) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 1107970730551590934) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3211639) (lf 91270471270436) (lf 95118293049483)) (node (lf 97318390243469) (lf 8264925054926368129048) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 7822284274044454305838) (lf 57729796874311) (lf 57729796874311)) (node (lf 893029) (lf 138001058758712) (lf 893029) (lf 893029))) (node (node (lf 83418980732527781374738436) (lf 10469531676) (lf 135256305746036) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610195) (lf 117660629778496) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421687) (lf 1130534363923857512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759285257) (lf 954858784151683107) (lf 8781695105466144456742) (lf 31337759285257)) (node (lf 11511056563710483300376) (lf 8264925058224903012382) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056415) (lf 85221547114508) (lf 2056415) (lf 2056415)) (node (lf 3490067) (lf 8707691939896383438856) (lf 3490067) (lf 3490067)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 1107982275289464852) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 1144030862041055299) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028284) (lf 7822203208151649861676) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 16846028880) (lf 15638241477) (lf 15638241477))) (node (node (lf 1215988393071165446) (lf 3383707) (lf 11140792358) (lf 1215988393071165446)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 9371909855430677545006) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017663206) (lf 138001058037816) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136348821) (lf 10603749406) (lf 828752497295687716) (lf 117110136348821)) (node (lf 134702859460757) (lf 7822239228152575868956) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 139652204838996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 666607517547266056) (lf 2056435) (lf 2056435))) (node (node (lf 101165338624136) (lf 963869282075697204) (lf 1062958375522631750) (lf 101165338624136)) (node (lf 516139) (lf 105563719991326) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 1130512367651176462) (lf 1843421) (lf 1843421)) (node (lf 3359007) (lf 8707908112678497615880) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 108861181181966) (lf 1204357)) (node (lf 1302559) (lf 1144014371850010678) (lf 1071957873766629432) (lf 1302559)) (node (lf 1548349) (lf 900814488306286632) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 85222083985428) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268778631) (lf 3490145) (lf 127553416003606) (lf 10268778631)) (node (lf 10920724715757726105608) (lf 6715326495137909162008) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14295834821) (lf 8265006130714777223212) (lf 14295834821) (lf 14295834821)) (node (lf 16040927463) (lf 882795697320525860) (lf 16040927463) (lf 16040927463))) (node (node (lf 14027202697) (lf 864774695634100248) (lf 130854232637496) (lf 14027202697)) (node (lf 8781505959783715651750) (lf 6715326497336932417564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906463941) (lf 139650057355316) (lf 15906463941) (lf 15906463941)) (node (lf 2007157) (lf 1098986071620747332) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 116559171977256) (lf 936845490657034278) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 8265105201110486532124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 138000521560072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 135249057988616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 90169885884436) (lf 4630585349)) (node (lf 319523) (lf 13423370312) (lf 9076843028238220197958) (lf 319523)) (node (lf 12684992669) (lf 864791188308672552) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 828747553654112278) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3285391) (lf 96767090294806) (lf 13624270987)) (node (lf 24741897609229) (lf 7084324427007554584600) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 98967723868206) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542600) (lf 828753601303609382) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 1143997876692082712) (lf 127557308317776) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 1008892084880736284) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 123157516910646) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386390102) (lf 1130538760359821392) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7895918115861830975622) (lf 954857684640227372) (lf 7674737338654227218470) (lf 7895918115861830975622)) (node (lf 1515577) (lf 7379472335485979164702) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1130537656016338952) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 882802293115224072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 7231862348601457147924) (lf 13221666949)) (node (lf 810742502000967812) (lf 15033983072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114341567) (lf 14227767336) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 16845684774) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3342711) (lf 108862657576996) (lf 11610988677)) (node (lf 130304812884133) (lf 8264952076524132401176) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 109962840309806) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 16845766744) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 963856087935901724) (lf 747687704002871332) (lf 117108257235091)) (node (lf 93091568025198314593222676) (lf 7822203199355556839452) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 1130534364192292972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330428896601853558792) (lf 819754092724666420) (lf 891813893100847160) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 98966650126366) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 1098963530625744908) (lf 1728667) (lf 1728667)) (node (lf 3326229) (lf 7305793433487435923464) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 8707691946493453205524) (lf 11208302727)) (node (lf 127005875364007) (lf 1144031966183538774) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559217) (lf 7084360466799689891884) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 15570526312) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 3506559) (lf 135251071254566) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 7896107267041817853976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614601) (lf 7822239241346715402292) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654017630382) (lf 1071957876786708536) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957885309074) (lf 954870333990141982) (lf 882795692824231972) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 105563585773596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 8265105231896812109908) (lf 48934106587207) (lf 48934106587207)) (node (lf 208914994659388) (lf 792716006916276232) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 221203) (lf 1008913530995081268) (lf 1107999869354557520) (lf 221203)) (node (lf 1564861) (lf 109961766567966) (lf 1564861) (lf 1564861)) (node (lf 1810589) (lf 1130534357884059662) (lf 1810589) (lf 1810589)) (node (lf 3490079) (lf 90169349013516) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 738668410120208398) (lf 1204359)) (node (lf 10551960965571011592206) (lf 12885426211) (lf 9003083065844430651448) (lf 10551960965571011592206)) (node (lf 532541) (lf 900815587817930792) (lf 532541) (lf 532541)) (node (lf 1585320401323098192) (lf 1071941933398343700) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13490004101) (lf 3195235) (lf 135249997512726) (lf 13490004101)) (node (lf 3154485291) (lf 7822131139562495524888) (lf 3154485291) (lf 3154485291)) (node (lf 15369674949) (lf 7896107278036934131756) (lf 15369674949) (lf 15369674949)) (node (lf 16577847527) (lf 90170356072484) (lf 16577847527) (lf 16577847527))) (node (node (lf 114361021612172) (lf 10939990040) (lf 114362363281476) (lf 114361021612172)) (node (lf 8781505959233624260750) (lf 7822131141761518780444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027366541) (lf 8265105214304626065460) (lf 14027366541) (lf 14027366541)) (node (lf 7852433461) (lf 1130517868967493702) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 117660831105064) (lf 1071953479478394918) (lf 118208171548823)) (node (lf 101717107859607) (lf 819741997224230942) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 1130511267736879112) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 738665111585325064) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 107762072190996) (lf 2483200005)) (node (lf 1368227) (lf 963880277192015939) (lf 9076897093423981297774) (lf 1368227)) (node (lf 4362592303) (lf 1008906378532012072) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 85222218203158) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888517) (lf 3482023) (lf 7305739397988488773654) (lf 24740957888517)) (node (lf 11068532857727317475340) (lf 7895981166252251250712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 7379517380278345973806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 137999850078246) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 878296495806578716) (lf 15972810840) (lf 46731190509587)) (node (lf 1482805) (lf 6715389547731715719196) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9371900852629469298742) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 130852286480472) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 1008900880973791267) (lf 9002902911963730853926) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 8264916051025648255006) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765570287955020955674) (lf 1130484879725854732) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293449) (lf 1044931879700856840) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 792724803814735892) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 17047249022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1008922871206674472) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 16845832248) (lf 7852630117) (lf 7852630117))) (node (node (lf 1417357) (lf 3375485) (lf 129753378816036) (lf 1417357)) (node (lf 8707709976289488486564) (lf 7822239225953552613400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 116559910174766) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960495) (lf 138004682637422) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321931657349) (lf 1144000075715338268) (lf 828759099465728036) (lf 86321931657349)) (node (lf 134702322573461) (lf 6715425576528734748700) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 116561655005256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023609) (lf 1130538762373087342) (lf 2023609) (lf 2023609))) (node (node (lf 101715094462613) (lf 878307492533633076) (lf 1062950678941237304) (lf 101715094462613)) (node (lf 12953526453) (lf 9371756724247253647390) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 698140415144149006) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 7674737322161552801800) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3293529) (lf 9076680871163843870740) (lf 13355835527)) (node (lf 1035927981061849222) (lf 6346382606463792283672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 8264952087519248678956) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 16846258284) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 116559171977283) (lf 1441880) (lf 96217938911371)) (node (lf 131403519221931) (lf 123155503644696) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595131529) (lf 105565196386356) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726417) (lf 1107986673805738040) (lf 7315726417) (lf 7315726417))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 9076689887159191650340) (lf 1237015)) (node (lf 1499191) (lf 9371810766343270563868) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1130480481410842632) (lf 65426915254295) (lf 65426915254295)) (node (lf 1720444884563640414) (lf 675614716802023432) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269899) (lf 878307492667850806) (lf 1062977067220303976) (lf 1269899)) (node (lf 2056381) (lf 116558836432926) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 3260709) (lf 738667310608580620) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p38276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20243e6c8d10f994f1600b801303694f0e00981b6a78308dc144826f26de02429dfc68700da09c225cc48709711f6e45b87daa77b01fc25e437d8e861d140dc437986fa0fe41bc53bb8bda4ee63038624a587021496153b7833e183c2c853b582c617d42b648cf8c6a1cdc44f88dd119d4ece20f842918ed06f60de903d03a244420dec1cf03aa41120dcc1bd003e06e29d8d3b1276643741479112a7670a4c14a90d2a7633e447c382911f014ebe11e805104ad4eb622085ff26652b661e483bb078a2b629d5d3ab208a44440e29094a7574eac81e81cd20614eae0e981c721194ea60968172a74f17b431253a5804a034493953a391ce206e45f881aa7431a14358539f8cfa097a9cec2bb18f94e6e22c83aaa72704b40db5263a4c60bda459c83d116520669c98818a73319d4476424b846a00ec15d824aa72f04b40bc539582de0dda9acc3f526b2237a9c9c8e311e14e2e0ad938a85031a9c140539191f220ee1fa884b10754e3e1ca938d91e620ae46c882aa71717d4239421383f2084a9c4c60b0c494e1e42d88c391ba230a9c2c35b02e54e0e3c486eea7030904154802ca6c701949b1537f870e09c29bec45308f54dee0108652a6f31a4c256c47f09594dde23f8071095d231e45b88c6a6eb0ccc20a537380ae05d29b8c23f0d46194a9b7c6f70f714db63c586f4a6d7023c3fec7fd26d323743dd53678dee22aa9b2d34f10d54d8e23f84ad011e216642c88db0f714d8677e83491c494d7e2ac935d91ca21be46c886ea6b7013425147138ca61dbc38985dca6b323bc41948e1887e11aa3d7c8e10f5e4d5e4488618a6ab10742365353883e1dd2249c47d09254d4623f84a8a69f236c42c534da1a2440414390e6a69717242ed8526a6930e1c61c5347846a092a9a2c4250ee91c3e3b7870ea68711f432d84db09251c3e38785dca6830d2432e803f04994cfe32d84df0d6120161e6880511b620b299ec12d02e949b622d926ca6674ccc30c533b8be6125c293533983ea111c0c18220a66f10fc98453358c364cce2379331912e2264423422d83f608b2997c5e10b4a1852996c7b10fe505f60f986190aaa08120bbc177002e05f2995c23d009619ec1b3825c8f3b1eec3cdc0110f3a1e6a990c08326414ca630d93278f0a4c96928888ea6470c8494a47e391b21f8a97ac00900024bd2990c4870b161a94260531f88c21e3298ec6710d6d4c6e97987bca63319741255317847e09f22b2c23f0ac94c5611f86a904f915961cf827e8ac315842b285dca62708fc34e827ca5ef002400092f6a62317cc295530f8e561daa986c33307594c2e02b8178a613107c237487da5fe20ba3d1c7a310fa16c2983c12d03751e363b6878c906322dc4184279847e09e2982c485047a016401653038a8217726fbc4f125f5209e98186b0800f001c00088268fa723743e947a78f4e23226facdf71bea1772981d2ff11594c064468854904f054441385b0a5ff23743fe52fd8aea16c297dc69b25e14be62a98af4900704bc20a47ab8f56200a3ebc7ab0fad02e60ff80b885f70c0417d8414a5ef196c35892ab09294bd62d892b309294bce45b887c8977121c25d52f1890e12f2972c48725c94b662ff8ca68fdf4b643f752ef8db60c6a976c88f0c354bae01281b4a5d31afc37752e78eda0a0435186a70f194b9635484bca5c71a9c13f52e1847e0a0296fc13303694b7609681b4a5b714dc31252d991de223a96bc16d02b600b296ac15702ce00b2108c5f504214b4e2f9856aa5a3121c26052cf90ea186a966c4870d52130295ec1f925794b2e11f86a905014b262f785370a4d1f1e46887c6a57707e495d52c790a61f5645b87d4a56317bc2934827a5621f4a3dbc7b7104d4b1646e884ea5871aa413f487191de21c2960c7e711214afe471881890eb49644484873913221d23d8c7b110e54af62fb92bb8862084a95cc855111a200295bc42f25154ad62d892b3909e4ac646e887aa55f17dc3f552ad8d624aae42788dd11594aa61239164a54f4a7c476c6bf0db11c0e4768702a54b209446c88e4a5470a9c18b52a18c861924377529f8c6e18e4377529d8f6a23a294dc0bb0d964a2a94cc8e10da21ebc45d870691db23b447788b8917b05c425085728f671ecc45e5281884e4a0294bd25111bd4a56217847aa5270f749255291876a102418f528f81c6084a946c24104861052945c2a705c54a2642087e791c61f9a409d27708d51e663cc88130549208e4718822a50f122424585dca50b14fc2c3528382721c5c2b652818bd649fe3688778a4fb0ccc93dc2a70866105293cc1f30bd6081293bd259108149d621a816108e549ce109820f086a05e2938c5eb0eed49be0b481eea4db07ec0ce822ca4d719e425152698ff61bde46d88048deb1bd432086f6a4cf23e4932c46b10931edc424489d8f32227431a5263a4be1e12930c1a103d9497e47a881f917e207a40ec8ef10394976096802c845f07ec117525b8a8215b292cc8e311c1495e41f925591de1fba929c8f70fef22643fb525191de23b2927c0bb05c549361fc83aca49710b423d524988de491e47688ef107d1fae0fc80e7086e084a3dac7b50fd508460fc8163042111ce0fc821088e311cc1f38470a48b07cc2f2841d0409490e0fa85ff0882088230fc5110a49187630f85b50c3949061e0843d08e1) (ReplayFast.packedGroup 6 0x1a2c9f8480580c62012450c071285d0b4e14582d2913308fc973489789a6517a446c6970d6d222e1c3943a8c4f01b4313470d890a1c32444c12f2709221e11a9318910b17cc45e420583e6081210ec1f50439088e0fa8222910717dc9474249846a0922127c235049d093611a824c840f07cc103420983e60822101c1f30405123e23e848e892311f4248422583ea0892110c1f50441087e0fa821e84e708dc13944af88fe12ba137c23704dd09b611b826c896311fc258484b89be52023fcc84b0ff11fb642587ec90432264410412b913204aa41ec899112d1ea641e87a88f9320f43e447c1907a1f023d2c88d0f4921fe446887e90c322344304865917e2192408c8bf10211a5646c8694904b2364412481591c620523d0c8e30f4120d64778834905323bc4144331916e0cc2434c8b711a51f3e46887ce854b234415247c591ba1f123cbc8db0f2d1a5645486948c6b229431a4867914618d241cc8a10c6916fe44585be906f221c2df4835910616fa410c8890b7d205644285be8a1f21a428747cf90ce143a1fac83907e91eb641b83f48f4320d41fa433190420cc2152c815054904ae3e7812a808b1eb402240118f4200423cfc79f00211e5e3cb80108f4b1e9400847a98f520042a14c1f92851523e35084b8a82301aca08548d8be24e229fbc07127ed0ece24383b2a81b1354a0653bd890e4ef29cfc23d273d092e331824aa6f301c49bc534185224d02991c453264515960408564a9171a7498e413783fa04da38ac76f0e290ace12082b284f708fc13d420d83f20832107c1f9041d08560fc821484bf08f412f425d847a097212cc23d04b1096e11e825a8d931dc436444bf890e12fa19ec2430679152e245854a84af08f412b422b83f608aa118c1fb046108a60fd8228a4e310ac93852e381024b8a2c5c6a50b154fd604093f4a82b01f4a0a52cb810a4b2aa44c40908060eb2254c68508fe4f5c2545487832a00b29f0c0f500594aae26f92aa84e31a1c11b936704e10b9e09693e085c30b841fd82e6a90b13cc97853d189be4f42a41c6a525e1130624384c0a90301049e8547f80f251f635092f0a4fb116493e547b809a0292a3cc33f02f151de03b83a0901b20f4406541b8516506aa3ac39908295026306931ea557010499f92ab27a11f76a0487dca8e701dc0525471851602549b3d3670d614b8e11f83a925c509fe3cd885a84fb08fc13f827d07320bea9d2c5f727490e8611f83a090db238c43653d188fa196c9e848b380c61ac44599464a8df4a24234546388fe518aa36c085259951ae2be8d60892b11f424a5469846e09c2a0dc2370d0e506aa33c68509594fc611b941105de4fc29ecc68527b10a06040823f07520a02961c23f2585519601981d10121518e2be84aea5870e7c961546181661772a2fc65927410e8635383a0a7071afc9c148b391661f02a2ed3690121516e09381c7032550ce0f19432914f203431a883d114d162e24380830b1612faa2cc5f30ad912f634d848700f212f2a1dc28900c61a44a1d53298bfa4ca2a2bc6650aae1c82402c289070e201404a47cb91b61f2a45ac8d1116951560128102a8a70ab418a483391de20cc1fa5451824e071c2a9804102a1513e0e885550b610b1e163811aa89b50aca08544ba88a0232a17c57d285d512641e87dca88f1c2442a54458f8220f443184ab88fe12aa324c6490de550be23f82890d2650bc1c293f6909f11f40e9884ea88711f44275441890e1a6c27c84bca87f08fc961543d901203c2a1dc0950e121ceca04880ca8731d2c1d8457383ba02922b7c56f0b8615ca427c553008216c443d887f11ba223442788d5092a18a439d541980e25062a1bc7a70e4150d60938553032616c43ee883d110150ce02480a4a8631d2c2c944a3890a128aa17d3df095d50b617784ad285703c43e6885ca85317d410754278c721bcaa12c5d30b9a1632a11c409062950861fd8314a83f01042a98127092a064c42687d991b61f62a0ec3890e75189e316862728370e14138485590c2215439d435b86c60d6c20a5419a7de4f7c04a42db85b61b6204ac2370129505e427855311ba21ec2d9541586064c4aa09c6450c8e00b29efd3df10c1504634584aca81f06940f6540d80ca4fbaa05c4f10d6d502641e88d6913f237444f863490ab223446a47a78f4e2152a03c8c1119b236c46644c18e9613029bfd36901190256348937e8127024c000809487430e8413f540588fa00dc24a54038d7e1bca983c1df260d500634b86f2a7ff1f9c3f853fd855e10529b4d369109d1cf6105817a8e731cf43178738a7f700dc9ad53f9846e1a441c78270a7ef08dc3498270a7eb1a742b253f3847e09fa9f8c86127be09ba9f7c47f0d1e15ec25753ed860a4c4a9f5c46327d3184411653e78e121cea9f2c8b10d614efe40293be85a71a1c1c293bf26ce4f6a163c2d3058e10529f1d2c510b54f861b48178a7bf223440553dd8b9a14929edc6570d614f663e0883d10c612b29ebc6b1269e22aa9adc47d0cca154424a4595890e13cc9ad45938b26172c2ca53d580ae0792972c08525c94f4e2a085908e1b1c3433c8652a7a3154c24a526b890a49aa9e7d3a100ca4f3645893cb81221efe44687bea79301d405243b38d4a01e425f43b1876210041d95341846a4d029dfc237277d4f1e17486f49013)) (q (ReplayFast.packedGroup 6 0x19a4a0d55518c1e08baaa7c01304b95536388833c8e7b013c39e554b8cfa0164a73554980aa19ec1b8825c8b131624968554788a24a4aaa2c2b308291b1e36382b2aa8700dc04855418062017c047553f825a0d940bc553d86ce0972a9dc05909454f963df93e4aa730164a74526b80ae49aaa9bc67106ca0972a9ac0851bed54c61a59530aa67020c97d55238d36548aa98c667049954be3348492aa571a2ca95552d89f61adaa95c03126c51b2628886c8aa531a6c35b552786660eba43ec87d079954961d8838518714dbe346806305de023c9b7826eaa4713d49de5521810253a2a8fd51d04fa18dc12e825b06b20b1417d8415073609e2a8ec2cd06c2095aa8dc2c5082954660189514aa2f1a2c03280312a2612b2a8ac05f2822544e42c808caa231e5c3e180c2aa1f01041a4824caa1b01b41c29468a9f3010c26494f90499542ea3c88acaa130ccc22c83aeaa0f17042c8550588664a2aa81c0df0a5154060cc8136a9ff01d40f080a4a9fb012c03b94e8a9f719c412d54f9a5fe22b49d054f78b961892a7ac0430cd253cc1a488570f560932a79c553092953c6395856ea9df0d249a0887d079d53b694b8784a9d715f426684aea9d31a7433894e7a7e64c5c12e927d04b5539633e825ca9c710bc23d94e188060b8aa6fd3910f01537633e825aa9b70b3c12d54d9838e535e9f3857d0f471e8c42f427f824e02a401c847f04fe4f9aa6ac04b04ad209e9a0865d104d534e020847d024e236ca2848dd8d1a2372a3cd2ff0499518e03c9440a8bf0584a2dc435287b17dc239541b80861254126854d28f14f86343828d04dd14be031828d28c914a629485c50a5d429e09693e12725238e18888e2a14b42942be90a68fb71f6c9a853e780de518a808c70926b61cec434885281df03bc808517f87ae11ea871c619102a224286bc6a7262d236615786528c534f8ca0840efa1b6236407790d7094a438c246850300ee1a749f9837f262e0ba426186290eba4392314c06b0d1e4fbc2bd885b10ba217c96287cd10d203c439d80030c52124a871d0e311b2435427f90dca1c703bc03b90d90dfa438447790d0a14745fc85150d7a1ae03bc03b92cc9fff1cac2b440efa1a203bc8084ff7a6f24d9429a40efa19e03bc7ff90db11b208dc03484c326f24f9c871885b0f8a4b1423f809f02223fdca0d80a9007a03043cd8491040204942a68174a1c7130c86d937910be4bcc42d92c521c550ee020943ca1c70704a1d81dd210e15f42d8855121c550ee81b804126b6438e3b190e2a83740dca2f8ff6a7cf13fc86a517b867e0f927ffc8d901de13e486b489788ba1052077d0db01de40423edd2f310bd03be8678fff22f6225c46c84c30fb603bc46c84c321ae5284843937910be21a49f354178fce49129f3c75f0eca43949f390e281df01d408890d708fe4de442d885d0f9a01a411b8ff7015203bc10b81b727260494a1d9036a6870fec10947db91b207840f180690986435c81b94a1210e4de442f87db28b60e3c3af90e4912f43747ff88d90986435c869937905164d3ca0c88ab21ca225c3ac90e29fff433c7ff9010a2ef01b4a0d4fff9ffe43648bb811121ba01a47fb80a9268600f442688510f961f1c07880c305d20ad498cc47906510da61b48568a2ef236427990d49fff43748bb8ffea30320d43f251778516434a800d41710953ffe46c84f3098643640889001230245dc7ff86872631400608890d521ba01a403c8687267e22b445592c50dee4d0c13782ef2002534635092d0a99f1d7c8b554cd909a4d3c9bc53d78d0a12b432d93d6a997118ca64c611045d531e959848ea98b17bc29254c38cb609c2a60d2c5115a4cfaa5fc15d026d52f632c86b0a68700f49a153e7871e4f9aa5dc665092952e68b1857f22d552de4188010a94f529c078517b8d0e1a4c8bd54b586660dd2a59c34d1a1152c62188472a95f115411450a78b06461a852d0a50af6429aa56c335026d52ae6708191198152a619c8136a4e749cc8af54a78f9a1e7aa52c56b0ba6149aa51c5cd0c49520603b88eea2ff15f42bf917e91b350d446c94811ac2528686b90db0afa421a935c56724d550d603c84ba91a701e446948d991b201e4a1a549f8c2208c246cc8d911a650d6a1a90d891b34364a4f807911b1527e86c84bb11b1527628980b89d373a6c74e85dca5231164948549b870a0e1c8535499a58a1242a4ac66b0d6d5206a4a80752902005c0dd81b708b60134023822f0b82525e2e68526a92b0274a40c075290202940f090d2a92749541105491a6f24f7c9fb5481a1b2520403a84bb21b64044a1a90d700d635842bd90e50d324b8c867937910ba43443e681111fee02a407882e905de4384a13888ca90301d425d88d921b6435c86e8d61189a15ec14590e525c6433aa38c36f0ad1517e01c943d8aa61242a1dc0390f3550d686d84cd21ad50be34b86b70f1e4a7aa0fc0c900594fc647893cfa4b24a029e0c60b045d4e162f8843504254c6601e865b255a4d0a973c37f0ead4a3e2f8820e901303c4404826e91b323648bc84cf230149ce8b2828b22a123be18288e38d464c5a46ec2ef287a09ca46dc7d50021236627284cd22f512fe35484be91a71a6c25f48d1838e507a0bec5e502f922fe0e39434917b018c9e048b789ae4f3a454c1f924e5229634394709147) (q (ReplayFast.packedGroup 6 0x39da6e0d67d1ce639b473484cd1b815ac6b008e58ad5f14cc66b56ad822e3962b55ce012d56398ab00c2d12c015aae2be8553038e2c0aa9ec67b2a7959a62b39668a4d349a49a344ad899612b2b54c2871899502e350940aad4f07f40ff823f010a00b29b5d36b268d5a9614a81c901255a6e181969aad470a1404756a1a7ea1a742e885d7010a0e842c892d0901302041cf82788d1b0bbc3468808ad3f1814111569d8026040ab4dc1ff03f601f408156998bd610ac3bc4de1a4ae11b26e0cde11b8239a47408e55285b02a4345806b28594c560429314ad2f21042345695857a206c4224f4d9d4e0a4c7a65693828a337aa95c4d12a5559f601080230d2e59f246dc8db02a159fe35f86a3080a102c335967f26e21d041d756918e861632450c4d511415a3e0e5857d2add596eb2d8e62ad1b1a74a4a568b87b65a260d2874b075d500635f9400ad0f07f40ff8485009a00b2b38c6bf2ce15a163e280c2ad074fd47245681a58a1e6c09f8490acff08fcb3e5651aca23a4ab3ec66b0816175c35f86530ece1d8438a567b8d36502a6e5cdc91b96373c6ed8dbd00ca59e62a987a2acef52ec9fd8e16aceb1a2c9b1564f87fa102caba964f00aa0ddab39c0350062370ab38c66b0db10c7602a831cacdf13ac2718f08a7071a7c9c1566d80ae4ea2b35c065095d59a61b8817aaccf1afc9b85665873e06fc961858c86d307f40fc85c90bae05d41b48172acc71a0c358566184a20b72a09c065051e504ab2fc28928270754048480b83fa07fca0944b190162184258565d870e309aab1d5630495596e73484c91ced596633786b69d571d8c7555657acae01640268d8eacaf36740258e96acab0e7c9e256538bfe0fa2b28c1d51d3d593e0fe81ff04b608f431e802cac9b110423647a38af61e8c9f7554b8d520214aa5564b86ce0962b24c48b090e163ab23c6750ce615a2b22c60f0e9606c42c85643887a0e44236882b9056210ab20c7710d8a1772b1fc241047e0c5205bc5f5016e02c42ee83ff042553c62f2958e82e305c4a78563d835206bc016563b8bfa07cc2f28814863b0dc418e5639890a1224292563788b6183c0d8822cac6b142c282869b25a158ce22d819d045158c6307819f045558be307819f045958b622d81ad045158ae0718214ac53174c2e6859087d3088c161c7ef0c310afe16183e9057d589e074811ea54b05841bc51899f464624146915a86af4a941ab431d8cf6097a18cc31d08060c62b12c1632851580e21a9602ac4702ec08d55d3aba61de2b04c7552c1158860b1856aac3f068c0f6561d8be249d2b0dd2470f05586606e820eac2f114c18b56158d4e09eab09c549026d584603e8278ac1f0a7c13182f2ac1b162c25f83ac8abb1574472560b8dca581ab04c1a5075d581e22786050f095816229832508f5580e0b0820cac0319dc12d55ff8bd61b44af98778ab5b04e4ad655ef88a657baaacc29f2ab157f61cf808125b94bbe07492eeabf720cc40b82bcabf3020413c55f78cee0962afac26305e157ce14f88df11ce207440d87b305e60af41438700abe3037495e55ef864a4a4aaf6c29f058157ae3af8592a7371c7c1aa455d90de15723d2c275273518d63d28634abd3027409155e788861e0a8bfc45122fd21ce212871f0eed161e4398586aafb10dc06d820d02a6057cabe85c5012e00b49c095b7021602e2af2c53b2bbb17bc31240d781ae5772af1c3c508d55786a7b856cabbf1b943c255dd819600b2aedc33306ed57662e6852aabaf149caeac6750945574e41088e8aba311acae7d2770ef157362b695cb8ba614aaae4d38d0f05571e0b4856c86ab10941aa87768fe720ac3f955c58d4609eaadec4372b79570e3048624ab83151409b55bf850a466aadec5f12af956ee1f1847aab6f036c10695b705c556e6ada82dcab6f0b740af95b58cee0972ad9c42b0bd656c63658778ab5f15042c755ad8e2e0ddaad5c263072556a6a51852aab4f04e41bc55a582d20dda381c6e50e05568e0398102ab4323a441e8614ab3f0d9402a825c8e071c0c3c2559d88a20f6423d559b8c1649b2accc6d12502565e9d182bc8f5b0cb413187ad103e0bca9c8c735065a4e429e0c45f2781565622787832b27494c11155918d4a12e2ac7c14304090d569528354ab1b05bc239558b904223da9c8d3910f0d5626192958788a60c6aac2c7350f05560e2e585688413053410453c181fa4f02ac0c0fd063555fe34e827aaaf755ec0eb487390e623daabec0db042555ee3f387e0a49711441e8924aaaf3015412b557782fe1cbc1d755758ce20962ab9c25904ae18dc0099316aae3020c25d556f80c61354349809110b212baab6c1dd27254ad60e9855300824ad424a556b8ce255a6025825aaacf234c27c81a50149234e27c88d2aacb073ca8795638ffa024aab0c0432a624ae49ad525d80f64972aaec13100595156349826ea7c301eca2a81be910f197401a87bb0f724bfc37b8887049a4f84210829f2ab9557e307822caabb1a1c03193e128d20cb422282f7103e1eb2a32c07f28f9517601b81d528ba4d6a9e8c03328ca4da49e854bb8aae52ea471c07d11c5556e34386b08e7b013c39e817b251a507aaacc833102e0b02324c6430c91555e01984e129e55556028825aaaa719ec12c540b8cde502aa9dc67d2a7554de02a9536a837) (ReplayFast.packedGroup 6 0x17441bf869d04f60c149f980132c025a34261821910161014397878d0d3a0dfc9f9808100ba004ca1f86b90e6a0ff4717828f0ed238da1fec5d10bae163c0fe83fd03f2102c1c489570ed23bb40e587a30ec62bf42a6837502f607aa35cc5d10bae163c35c88be92af1da477446b98d723c842bf8d72917f17442eb858f1c7e38f42bd8d728d73160c6b942198ed2086434e968d0986202cb4d8da70ba2175c35c8d8701024b8c9f693f31b7236c41bf8689117e15d42c6848709e25a9c6ce802f20221d8c6da48bf9b021a749688da10af64fb46d886891b4201ac9f7885f10d21cec3b187091b691ae64058d9904321a746d383fd0ba2102c2eb817f0d720dfc1dd8389287e4fcc6dc8da10b1e004c3ad857d2c020dd468946b982fe08644058da70ba2175c35c943f1b42163c2be8d348d7305fc202840b0eba0eba10cc80b1b4e10142e4840b0bae364c10c8d870d72360c0e388bf1b3238041d581eb05060e14b00884b2cae15ac2a98ade917f361c6c18da7038e364c2e884050816175c3b08591076a36e41c7857f03ce2b8235cc80b0432361c6c98da70ba2101420585d706d238043b08591076a36e41c7857f1a6908664058d930d720864700836980aa580210cc80b1b4e07f40fd87612a6e077c6dc8d8f0d2222fc1bf89571b3a0da410c8043002606dc2ba8767202236d24abc1fd03f2015c1ea8172917f17442eb81fb25ba06e4041858c8d73202c35c884b0ed23802425c0592c011ae64058d831b4e367410c86b90ece3804b0080130eb636646c981fd080a102c0fd83ad1b7206fc1c386910aea213a35cc2191016369c6c1804108fa364c11b866b1b6a19949ad884d10a6231c42587611b721a443849457113a0d3c35c8e6d1b1d212e40583fd081638041bb83a185a255d210cc80b1b4e130c26395291b4107c673e880b03fa07ec42588bf048a19dcb0082d100aa592c009802f04b20cfc0f882192cae36ac6d38d831b6a196c26f94f30aa6214c3ea92f3118e5144a2b8d870e1236e41d181b5037e070497e42199cee0a3472a41f19cfa22fc33b82d104b20cfc425964b2c02016402a856f005e004c0288245101617442eb8dc12d360e842c88a6112ae07c46f98df11bba37e46f5966f04324fea4abce431c7237f471f8e4f1c96196caab85530e1250da0f8c05f03e23ce47848e171e8659bc0e1937f2ced07c60f8857f1ea63c6c713865b2aae0866963945083e307c40fc81fb1afa08e411d89bb12ae25e421382192bf535f66c58e271afa376a6c5c05f0ade07ec6c58e1b1c46383c6de966f0d064fec2a8901108fa02a442b8c0703121ea26c5cd7d1ba6375c6e4966f27f61c243d34d7d8396017c05494d31e1a3c5cb37944f26360232530c5d10bae164401796571b4e360c6be8d871b0236e423e94510aa6049c05480670afe1f445308796917f202c6c5884b1016377c6e08e81117e3ce470580851e4a135403e8e931d4600d40e595151d1a3d32705c84b1016377c6e08e81117e3a8c01a8f39039601842e885d707423d4c2c88e0b0f72023426184d5097e3c92705d34f281a4b347924dc183fa17442eb81fb01024b8cb3248bf85263942425c80b1096370445f8e2a9b8336646e08daa9097202cb00805500a200bc02c934b021e362c724805f10963ce47788f0d1c3613840ea808d0f82215ca1d484b80be59bc14a8e0b1dca3bb40e8937f109539266f982951bd138067248d8f1b260a0c6cc4ddf9c02377c6d54eb7809e046a3d3c7a728ad3a4e6f982931bc53a36351830528053a0672182931c5d39b616886d89c93392414782891d19392675b82851d2538ae77882931d2522fe14a88be9c03380476082851d45380614682931d19377e6c982871b1d370614882951b1d22fe6d5828f1d450b6633b82d904b5202e72c8dc1101601d40fe81fb117e08fc971869d29025a1c74493f3292a3a04731868906fe130c27c96ad1ce639a40db956d0af60704a218e009017370472c8ddf101638ac45fc8bf1ca938aeb59804903fa0ff40fc84050b92102c2eb823f00ee1a74b4393f3075e1d6c1ba856902f5377e4058dc11c5622fc72a823f00ee1a74b43949509f207a4b5548bf9016397414188be9b83202c72e8e77052222fe72896b31cb1202e2e885d71b8207040f181e11bbe392411f83a12d0e1644736880b097e596c7158e691ce638047318e8900de59e2405c23f2d0e07840f181fd03fe130c050880b005a4fcc243837f1c5639a4700806f1cc639cc2be88be9cdb1a741ed93f29c931da47244ddf9b820784039807700f2377c724ce591cda5acc7284ddf8ba2175c2c7840f080a102cb3e8761063e0ed46ef8e551c9237b47988f2b1e420bbc1c7857f1989392674081fb1c6637c46fd857d071e34d2719c2ef29562f226efc5d1081e101418f85d70b1e38fc6ef8e331c7a3924727857b05de33826e0ce592d6637040fe81fb1c5601d40db81b507460e7c72896b11cd95ace0259600ad6317442eb96ad2a521632b56c5d10bae13e42c655298cd654a2b55c5d10bae05fc2c785c90ad639a4b558e729b8337040238e59009a176c2e481170a4d37060bf85db0b925ab4b588e590216370405281110a4e17442eb84ff2d0e13cc2c7823f2d65370603c80771cb2042cb5896ad022237047368e50ad6703bc736ce55050e)))) (q (q (ReplayFast.packedGroup 6 0x3faa5dc16b2c5540968129611232152ae94e9270a93f1c243d354998c2249b2a2bc15902d600b2a2ad28908dd514692b846ea89b0de4709856ea72b10d49ca5443887e11045e74899913201f4a6454378d46506e0409316a827098c1df9190881f10241fd840f11b1502620483fb06e903fe07f802ca7f7055401653d795c635040c28be8a7a30cdc38a47a78f4e38aa9e5c37506ee4e9602a825a938710f423749c19382270c329539f8e8650229bfc33500594dee394876a9dff17cc24b8eff0ad13cc638b837a8ea71d4c798534b82b200b29a3d13721b20a1c876534580a6142a46cd28d11b2105298dc441087a2fa297ec05129f54b3621f92cca5f301f49f952cfa51211c2966c43d198d4b1e20a928d0556194a95cc25305c14a166f09338a4ff10cc1ac951aa02300940dd50019f0a439c7aec07704f13d4e1f982f29e9b0d6420a4f478c22118c3c648c78e42231c4334f438bce49fa10ac16f04293cfe21985f701ce08541b282e09e731bb43294f318e9e194a700c5f51c011b2615586c89e5710f44094f258c06088a790c44104453c6e37586c89e2f116c20a4f1382fe07a2786c45f063d3c2602894da9c3f10d470f4f038322180c1104eff8ba6149277dc43302de039c10a4ef782d215ba778c16f1ddb125c2b74ee9879611c2772c6531d8209dc1d64ec18e821d243294eaf877e098c8d44eab886a11ca753c44d0e053a8e21595989d3f3774abe4da1899236826c1c6931b05175e27085d68d1b01a434640b783f202da74bc0632cbd3a4e26a94129d1b137c9e84e8180d6513273ec66929f139de26f90009b17137c6c54e7389924f5a736c015274939a622695de9bc717d46f14dc18bf6370272ac6592cc512b603284ac9ca31174b044e4f8c0a5652725c4232b1d14be275852e9c931344a8b4e438cde54b271fc06f29d538f601d952e83ef0104a79412b83ee04aa198c23b06611e6611c8798854b08e415247cf89021f3a287c4810a1d37e63028df89be311246f84db5885636d271cc0432a5d38de038945490e7179c4394e2f89c24fea715c0412975162635085889c4f077cafe4e2380ea55b270fc5f52b19386e4099344910707e44414d99886208421afc35f1b31385e24396a69c270164a6e44bf810a12fa707c059273d382e22a962e9c0311cc10980b125ad37f60b682149bf7212499b4df9889e1e0a6fac42b0bd61f9c92c82052b5a49c26f9c5e7028a10ac1024df18c0256126f6c41b08d137ae302925524a208841c487829bd317f430c4de382de377e395856c9bbb036cb014ddb911e18626ebc0dd2c49374e3a283ae9ba317ec2f286189b9f37446e785dc8b7b49443c287810b7a0e2c4194dcb877e11c246dc0a90072236a6e4c603030a08826e3c5a10c39370e30c93250f0537062cc92849b7b1cacae34db9833a116c1d54db58bd6081a6d8c5f7042536ae231949e9b4f19ccb334da1806e196c45b86850cb64e8401b88ad11564b149a784950b3a59aa6cec0350cba22da6ccc12f2a99364e96292ff2835363e27f84bc9b170a2ca614d8780ea04b40ee81ba9b074f9c9ef950c9b031a843774d7d8dba1cda530c6130f2926ee1c2827092f301ec08149579cc639cc2638e688ec319a40218760914701c445148bf8d3a130ca4a480b80464dea3b0c49325724d1a35cc40b039e4f2c40045d783a24be2260c6692ac9102e334950e85b3196c2494219a59e1de2017c02f1cb107c61ea83e10371045602882d8805f39f40f88219005e045472882851ca9045633582d1022a0ff632086d8822b58044258051292a14e49a5402f8432176c2e4968d005e13041fe8115090e13c427a96a72d423bdc1478ea700a2149a1fec4c1005e086439787610eb61ae4b0082d10026593a08ac02f09823cac405968d022a3cfc2ed969b0b9217442eb8df5098608641fe96731d4e102c14781cb2d063bda260c69d11de0c1401180812cfe09ea205c05f1eba544c9f743fd8cd61a74b4684c32d36176c2e885c90bae580416880551096004c12c93ed27e60f546fa8f3f1e563d7470f8f131dee017c0ea9678805f0ff4335869d2d1a130cb4d821903fa1744202840b0bae07ec260960105a20154028884b002600bc12c93f307aa4d2cb2784f50eb616341d781b70382372c45f8de91bf637c46f68deb1bba1a242bd884e917f017ca8c808d1e42384c78187bb0aa65262260c69d2d1a5a6c10c897925c61d8445f8085098250fa45fc4c31016176c2e885c90bae045445f828f1bc659444ab49798db60ff4b4684c32d36086440585db0ba210142e485d70f1a25e474f8de31d5e017c4dd858d022a3a6c6e1857b015235cc372944c93773abc3448e9f09861a74243808509e24b44b538e970aea00bc8088eaa92f317441fe869d2d1a130c10c85d703f60a3c01a8979090e0214a1f84f125a25a9c2ba8591034a595477f8eed1dca1a2480887631df525e610c828f2d1a130cb4d880b03fa17442eb81fb0b1a04544bc808127ea06dc6f48ee91b8e0704a8c497990165a3408a8219051e130cb4d8769117d045608a85230a090ff6b4684c30d3a5a6c10c837f287e4fcc13d801301020c14b0083fd0d721d747a38eaf1bf6393c79881cb006a54524abce9b2a32370a45fce371bd23ba47768dc70396546235ccea71eba0a3c3b08ef687fb) (q (ReplayFast.packedGroup 6 0x23e4bccd75f24c95e5ebaf8840acf35d7cb3c42f387e60cac17955bb88aa56eabcacd750dca338abc9c6370de15e4619c83aeaedb5db441f578f887a110c6a141d9830a0762bc5d25524a25a7cb0380e92f155e3626a869311795e2e36d831eaf1358cc558566f88ba59babc3c69b0ca55e161fc83aeadeb116cb7a5783a4ae3c0abc0cf03172d5dfe38b925aaefb111c414925507220874bbdc26101d20c52736ce6d0fd15de614f843f05e21e84130832b1b715d7e215975e8a8715142a1833c861b105405ac30d01694e4622286e50c024e42179c3ad04c20bcabbbc4490e6a4e3c6f85775907623ac3ba556dac660674ab68db8aee70b74bb8c6772ed55dbe338825caedb4954b4f576b80960972bb4d25524a255dc20492ee85f30a9c94d88f10fe24bba17ac2f907de0bd2bb3c74b034a50e498a8592aecb19c417057638df61de2bb0d7250ba64ceabafc7e724b249e4baec34d24e15d6e39387231e714be634e92f8aeb30d3c9385757884617a40a68204aeab17ac0a6939aa53710ac2f587e724b24a6a977c44f25dd5d4eafb91de9e07111c781529b9b6a4a6c3bc57518fce0812ba7c05929c95d363f4882506a10e560c88603072a1fcc110574bae9633ec1e28d28ae970eec1df8d04ae9323a43da8e4aae8f1c9c329477b8bd610ac3bd8db4add75bac8895745891612142b457438b9a08bab81d703107d5d0620d82bc9e731bac79c41ad835a36aab9fc6a30ddd5cf60098174ae770ddc02a8374ae7318142278220ad3f113cb4f573787be1e52b9ac5f30a5a174c2b85555886a5552b99d70b00960dcaaaac1612aaa580ab98c46d24ae5a1ab3ed67d1a522bbc1e18c48ae5f0ab4068949cae5b10f423455a78e2e569ab95c6710cda0de2b94c18703063032b93c5412e4b125c96957238ce61b62b90d2670f094e8e9d18774ae3f1fcc1c85593ac0e113c3029592ae170dccb85825aae3b19dc36c47878e6a1e1a9fec77127f95c6e2a085f3092e15a2b8cd2512e321b6cb035719888e07d492a92512d3e0e340748833053a0c6ab8bc1ad034e00b2b8ad30301020c52b89c5f324b50e3622486051bf20e341104051809e01441bc530386360c547c1c6a327e53e062f993028d8f3e447c182871f0102d605a86c6ae235c448d154bb8bee10d4a5d5711871a20cab87c5490bb94d2e20d846e9cdb1f8c0ec48839c3e10d40fc85f728be220c736934b1d555c360fc85f7250d4e56395939482df1cac2fa816eaaab5c2caaa8372aaef1814227925524a255dab85c3730cf60ddab84c45b07593c5e1998f1682df05bc92d57079c2614b2b82c3750cee4f2ab81d2511bf15bdeb7b8778aa9b113440e954cae03110c23756ff8c1e08c2b7ed27708dd5bee93b927085ef113437282f6adf317cc29256f78b6a1e12b7ac60f036208c2b79c445089a350ab78c7b511ed1e763ce8090addb0a448cd477b8fda1deaab6d56d075d3ebe225844d18213e667d48f9905223ebab68c5d50b8e15aab64d6c91f0e43a41469112aca31a5cb6855bf8bd25bb28b2d65118bd3e6e7cd91652b7e3efa7cdcf9b051a0a4c8a856ef8bd21074b76c14504095bae14390e8ad9f0914b6747a583421e92b6fc43306b25b7a7cdcf9b050e3e9ab74c6a30de15b9e21592788a8f151c39f872527a15b96152879eadc71d7c7a355fd889e1814afe9606a4a7113c929558d88565632b70c33307555afe05d96be8ef723ac3bd56df85961052b6ec22d00f608bab6dc8df2db349446f85013a1ce404c1779104adaf1fc411056d59b2e3b3c14a8ed8ada73b3c75a82891b2d5b4634c878ca9bf0e04a6f4efb8bea3beaab6c6a72ad95b3e09c8372ad9b180c2278df1032257f2b65d6cb051e0a2486756cb9f060a0c7c056c9ad920a2c1448f90ad9343c414a8f82ad8f44f489f86f9227555ee215957b24f15b161ae8414a9bf11141c382eb29bd5b0e09c81eaad830a4486756bf8f6a36d2b5ec3c321d15aee19996b98e8a0eb2b5bc07503755ad604088eea4a70a9c18a92a301d21b6c929969ead6301dc86b56ad86360c5435196ab80ee4fca929d2532c0d5a9e2aa8776ad4312342ad569b8c0239a210ac5f504295a1e3029338ac2b585496582790102164ab2fc3332aae49f43b7965e9e6304e47985683ac6e2c22ae6c5f32b9959fe17883f3072159f6b3e83cb078230fab3ecae3077e2ac2b3cc841266d59de19a812d06e559ce20f8776acdf1d543c65665883a106c5a5565f866649f422c87711dc9596e395816906f1595e34f8756a63f1bb498f565581760b92b28cce904c634f244cc4630c222262b27d1912afe4772b25c07300f6079ab15c1a3096a164ab04c17f075557f69298220aaef37e4abb8220abbf170c2e9852cabb3210423755c784864dfaad8c77d0f2954be221952ea5df581c977969eab5b396cabe5599a4b256c2acad29d1b69563e3a2817f075d563692c87e70bd636d43bc80bb0d965412ac2c5c12bb155f672c927caadb01f498b55658ee20aac20a55578866094c3948374aa9b16f4179552f91be23ac6f5cdeb24c9521e0cd9486aa5b1b4414f82bcaa2f039c106550fa8aa49e2a7cc1952b8153ce92b8220a9d715049da54dd81764c42a6dc5eb0ef1534e1958832a99349643bc54c383fa0cd493d54ab8bd610aca55820482031ad49bd40ff8202) (ReplayFast.packedGroup 6 0x2272b65d6cb21a643a41428f86849f010c12746e18dc22272c3fc8f130fb4964b4c550f883e543ac3dd4552489586e2cc8dd0a35b110c300961b303545ce3f396e6a2b73edc2638fb89f9f174c2e285689f47456c7d18fcf05063ec28add173051e0a248ad5173a2e60a148d65879851e459aa63d4c70b6161de2f98568b0eb01dc98b5873897e1d2ca1f573d803e5cf230bd2c10c2d386e20c86d11c3561c60c18447058561be2f6925ab0db005400980a12f5961aeb7393ffa7fe0882c34ce4b27fe3722c33c41f0da2573c9a55865a64a1872c31c6b30a051576439871f0ab961862118204b0bf01f4989585d889e0892c24c44d1b85553e13d82790c6e553abf6c25704b2004c31b93f2ad770f54b5d56218bea58826cec2931b393bc63958ef09d2700d474954f9888e5fb278dc15729f10abe1578f1aa9e3108ca78458981061622443c28d110d5a0623e96808b7b11242de55d3883e574aadbc4372b6d09fe035827ea14f01ec85348d188fa234210cc5e304315836041960c9a8f61246a385a715cd61262d585a515d5557620e9848a64f29f42d08b349fff17f4993861882e31cacba281711ffe55742b7585b95f2167c5855859888610fc21e8cc8b0af19bc27884a2b0ab3f6c26d8fe8b0a749ac1b9585188521ddac27c427040d61360d29430b09717f42ff8bac947b612c52085991479532620f94c8acb70f84b2d584b8b3e16945335849a8de081aa80c1552a01611e7db919305124752c22c5fd0bfe17ec607584388823722c20c0812725493e6fa8db50812493a9aac44126a960fe2328414b07b16646a447ef8fde186ac1dc6a90ca560e6abb88de99432b0c2d58ca0a3870a4c14291c2a3ef107499a51f58ba617142b64fbba3b23eec8cb91f7111647d2c1bc40107ee0dd2c1ac16103dd60ce2fe8443266960c69988470b05f3e6c7a68ed91b2e0a3475a537d885a4df2c16c017066a0574b854215886a0852a5fc545297d60ae2a281beb0533e14880828d21cd609e27192289e2f07ec78b5825aa760b3c294582383aa2ab2c10c0bb303f1074103581d8b161daac0dc41f2e0154062a49500b03319b43388374ab9319bc2514397889257241cb4d55b0322bac2d08d54b033169c2cc8aecb02f110cb7e5815a186486c1c791a89b8717f46e1581387c207bac08c5f70a49603e20f964c81b3036401654bf866a52fac06c6772ad1540619a9500b017110423756ebadd6434ac04cf4708c6162c116580788660dda963c433258d60161fb878cb00744ec877828b22214fee02793faacef48c491c84d71fc946ae02493fb014945c6b3b81369f43064416147ef8fde0882161c5ff058608827a6c3611e99225e3b68333112d3e762fd86189f333e847e68f9d050e0a4c7cc4fcd9f420a541458f989f3b3e7414691529f433e847e68283051e3e627e6d1ab050a3f327d0d17122b20a247d0580188120fec1bd4fbf9f7e46448cd82951f4d3efec008fbf05163ed2c00c28d05124772bffc19f0b1d5ff614190d0aff710d40fc937fa51a4dfc20a57f980f20482bfbd27708e15bf620f96fd2ce536c606e8db0a00b401415d9162afeb186c3f78222afe7170c09b43e98bfe11041f457f1a3b63ed40e8906ca023007480852efa4a24954153832308b24bbabf7c01f002605ea10ec44b03ea0872bf6c60303220892ba3c7232e8d5faeaf688191cd15ede21f860508320a7c73488f111f24afcbdb88492e820d0423557e9889637223d6c44908421eb2bf3c2e300aa56d2b8fd6870fea207c37282631ea65c7abf2c6e52c1d5f8e36895faabff1b9421395feaf5b4b540f7571f889e060cb8f54db88561f9c92c8db529b602ecbd6571fae3e5a1a10ed255105220cc10e82eb07215f8694b8778ae9317acba49280afbf0cb4bdb53d7834209d41d8482b90564f5a35cc0370d715f762fa8212afb70204970425f9c1e097c33b8524ae975d2c61f8c3307723122ad5c0e102be0832a13c697284d0e56196844707294e361e28baa8f0f112439a8787271a56aa104c42304115f661238c48841317a410457d784f23d7404081e4afab07cc0fa8b2281c717dc0af80e2a4cf499c6f857d3883e0ee4439927711c1569639595a4afa35b6c94057cf83225ddabe6c8df25011fce3f98224aa2f10dca8b577d83065df217cc42f08a60c8417c57cb90e635b26fec5f5086e03846fe57c98bd64b3abe3c2871fcd5f162248786af87183c9e9576988b25da2be0d5532bee4ebc70795792e695dd621082b706960d04bba48a7848e43423d6c6e5053e1eb2071c0e3041d09b611b88a704d95efe65d83b9198d5ef620f8778af773ef47df84d31f711c4e3528712af73111c2278d42af6f0a7c21087a0af6b4afc3d0834505795ca6368842924b25ca42dc8778af2723b435f9792ae530a7c21492bf0f420d04a9652cf878e4b3c725482bae522bfa1c9c32d087a5cb44158392aeb30ee46f05279aeb249e2bd9c4a100b55ec63a193d2af5f1d143c657ad8d960b82ba6c42302865d3472557ab8eaa4f4abd4d29b10815cc6227973086a70cb41a9572188865c82b21c32d2c855e9ebcd8784ac870ee4b2157a58c8e193437757a3a4aa494497757a18e3e179c0a383548f0f18043c3577fa4f249c409c977eaf3f5d5c94e8872af3710acbcd579d878e51bc725579b91e2))) (q (ReplayFast.packedGroup 6 0x5c673a868531b605c47ac8daf1c5e12b442641719cea17542e38569004e636c252850731c2638c3898c9d02e236da64ec10d0bb2171c2a886d11eae3272389ce7f0e2662cec598db28e271be473f875f0e25638eb6a8d9b2e3a0a347108eb90df239fc77c58e18d0a009c73a98db021a17642e383b7052a0a2cb6a8d952e3a638433d8f090a5963866cf83b71b6e1544a6b8d8925c61daa003c1d30af6001c3d158df80960ffc2e381dd267a044c10958dd9cae0a2c72f58db822e396a97ac57b25ea1e8aa6bc1cd29ad63661bf85751b0d1dfe62a8c530bc617f430a888f1122494492c87830efe0f9c37c8778b1a70a5462a8c51235a3102bebc6a705123b0ab9fc0650066073c0484993a69e1dc43b789930ca61a9c9bc8ebaadd3313c38f8c2a895b4d3c2565349875a0a249a44f5b8ee21db4b9f4f57859e14b273fc7710eda0c14b7448c5918a36ba710cef5052a36ba405c0271cf10c5eb8e8e7e82e30a347644027862e379c71085cf094a1754397858d0ce21dc43b785c7047a1acc329880b004e006cbb781711da23b5c2bd8a670aa6154470495491dc138866f3875d1dc51c4e0868f151e823d5c7af80370cc2503442d92c526b607dc7ad95491c410c5e38997d71bce19c44468089021a1044203876d29160c5cc4f98c78ed25b4ac4fcc550dca307abebc671111a3a0a719c6e51ac91c4e389971d1cb52316b8e8d968e2723143898dae918b55ac3adc41107fe2312389cd9f0cc21c4c3ad875d1b751d6e6db8d9f0ce2129408687710ede173c2e385d5047a1cbc2b48da90b1a15442bd8d6714ce1acc32947139b3e0434aa48d851b521d9c3ad8d9b1b7615ec95a410d821a1c4c7358d8d1bdf135473a4de78bb2171cb8e92fd0a5936962ec85c70a4e045429248c58226045c171410d8e2604346d298d5118936960868da51daa133476b4da58e263b4a092ce350b9e101c20883150eda1bd4118840d0baa3b646f38eb51dbe1a641da85971c650436389841107fe044c08b8e6b021a13247328e130a3a0b8a086c713021a01cc03b80750226045c735841100460ffc0928e452ad60b8c28e8e3b098e3902092ce571bce101c2088315080e173c11887710ede10342ea823d1cf219c432986990d2e0ed42cb8e331d05043638984c3021a121431e864531521adc79d8f27098e3c3a086c4110bb20494c4f8113021a02e2092c04b098602940e0871308220ffc203840d0baa08f401681251b4a627c089810d318e0cfc8d5813703c2065cb99930305c65f5c28e8ed731a63af46e68def1e0a385411b806908fa154c46d58d3898e3b42c4fc4c30096029438985c70baa2314ba78dbd2a753c1e7918f3b099e627a6d2c5d90b8e634a462c8c51b4a3c8c2628f349b4b13642638f1e918b3c1478384cd1e151c4e2ec85c70e26369446298d3ad66634608b81110a55231626187131b4a012c03c80a5090e10442ec823d118a044c08680b9005a631ca809434b18f10441ff825704ba19dc17148c5b1a23994c6698a30d426292389d8d13196121c3b885d90826173c2e3823d318e3c3c33e974f30761c4c7618f5531ae212cc6a8f4b118a197c7a898d31e75635ec658ed8b1ab17642e3884b310214aa462d8c73196634478798a30d423d3c2e78487047a171c3b885d9082619f43898f5530763b0c33f8e13056a130ca9d974f0a3a147c7a58dd50d763cecc6988c51ea1634e19f954906ce387477981d11009231601882370a9a0cfc384872100172304462889d0f8e002c06158c7b1a213a427598d331461a847a086f9318e212c79e58d3b16a3c5437c8f112e3a3b426d2d8d11b3e628c3508db3319636b437e8da531461a846d98e13319636b420883ff0a3a147cc5982e2b1a3633427184df09b636a479a81171dad633e4068272b19b39e4c65c23d0ce25e1ac49c709312560ee3b8876f090e60eac64c57b26a1631e76d851d1da9631637e8edeb1871dbc3b686a707521d5aa9fc0552a7d63066d284e51b51501632d84e3280906060c0879aaf0f1dc43b784872f0d62fe0ea81cf1c3162f632b88b6b17700c40198dbeacd30164b3458b99ebe1be48a558b78062023a9e3c67f0eda5c7477a86f91df24f6c45586f7278e09bab8ec7712e3962d63b8876d1b0162ce3b886f91b5e5c76168971caa87138caa158b19e76135c6d458afb15e36a479184cb1e1562bec578d9f09aa3c12c57c4c709c2368ac56c7470b1962ae73584d31ce962a6c5484c909a63c2ac54cf2309be3c12c53ceeb00e23ae2c52cedf0dfa3b52c51c7710ede08f4242867d0ca5628634286871d79627e79e851d1e69627632d86591e31626e29b953aa8cf01aca33589988620832c4bc5510cca1c82c4ac57b0d1e1ceac49c34d0f4d433e3638293051a433a75bc0491d6d62462208419065a11a410e883e9cdb051473695bea6531b94994588f888217fc99a588d88521b4410c588b9082211cc44c7e724b220f4b0dc17d24e1360e0a296e72582586a417c2831b0520b6219927b2aca1bca2b9c075009215ca3fed2ff2a6118be3fe95308c4f0e141e6882d0c5e1bdc313462f905e20b446186f70c5d621e06e8528b10b14442955883931626341dc8986ad4700d4b515881859e384aa86c1cb0afa16c297ec2cf25f94dde34993768c5f1c84317950c9c6f0ba471b468b8d16) (q (ReplayFast.packedGroup 6 0x178c2d383ce90a716742cc81ef15611dce631859918c90f3e2fe861b302e22441e7925910621dcc45793da900b049401388052e9d1bc601386f12a7613ec73c46f1804e5d3c39581248caf1d24013974f024a0d9caa498a3021a38343ad8d9b0de2074477998cb0d321a7427d86571e02629c405d53b0a9a1e8a3adc0271c2614743ad46f1804e5d3c09283670de23bac27788058e5654ea378c1252a92009cba783671c1a366c019874903a219f4242810d0ee21dbc03288051e02503443187c10a5e024428e8eb91c424dc4378480580ca0494013974f06ce628c08686a71d720a349e38ece8eff009cba781250e56626a3a4c0272e9e049439580272e9e04941b38eef2a9254ec27e84fb09de147c28e8da91e763c8c79e98bb317e0a54c5e4125804e5d3c092867d2b3e171c2ea856d31360f7c3b68794824b009c09285392a75104e353876a824b009c24b80272e9e0ffc206837702d2628c709810d0822147428f82e3022e104c0928749261e009c709851d08220ffc28f82e3022e023cc51810d100a1db439787470efd201601398a30d3e384c28e841107fe147cc5982e28eff0a54c698aad0f2607543bf4749822e049477a930f0d3e1bc637c8ef88827009cba783ff081a0ddc0b48e130a3a104428f82e3022e1534c51867f067e0434c6586970d321a742098d9b1dd63bd47778ef91e023ae423f86bb281a08dc42d8efd0cbe1c2444f4413881a101c34c869d075a1db43a486f1082630e4556989f07820c8462047498b9e17542c68d951b76368c6d483870af634ba209c69d0d32195c14480651d7e3b2c0ea87a2824b0ffc206837702d23bcc79d8dad03aa2ab4beb930e811f049440280273146023c42986a70e92104c4258c4e8e93009c047880b100a5d3c3b6840d1b0231643a4939518ba30ec598987f1be11d2601398a30e92214a6c0c02731461d1c429c08f101604943568853004d327621588132d31313e75a828b1d9d104e762828b1de9023e405808f0826009a51cc4f32869264e1ea930e9017049429880270cfa12143b8876f31aa202c9b898c4918b18943ca48bd9da63b8c2bd8ed6901714c401398d5024a6314298802731aa3b5c013867d31461a7c29898d5024a1ab440588c51c125524acf876a9017009c33e808f0b2a628c34f853131aa0494ba7833f021a202c45e48c5804e19f404785950a626354092810d0aaa3b84405d32b1da63b3c75a880b1dc522f677086591da63ad477180710e271c249f793870e4104960478027024a13fc73c4125811e6334298802731465d3c02c953b31aa1c4c45e81690ae602940398077024922f61ff840d0e560dda389c0272a76023c209c67d0baa0c5e99584ac811f2014013808f062e1c4cc6598d710963d2a18bc027011e201418b8f2910963b4a18bc531004e635401398a30d426312047c531004e63542528531004e628cba7867d090a1dc43b785c70baa023c34e9371062e1424a9d88bd2daa0d9c20948bdb18a20147a58f4f022a54ac6ea43178ee2009c242876f0cfa023c9b898a30d3a63146d6408f9b2e0194402802731465d3c086876d1db63ad408a8dc5006222f476c98c5062e023c3dc86f71c6e1bd245ec6971dbe631ca9548a59ac2359469696cd17ed214e987974e90170a2ca0c4805804e628c37f88050df63b6434b8ede900b14c4c6a80268de31a5c34c869d1ebe3d0477c8ec703aa2012256d59f28b1104eacf856c862f02242088413080e60bcb6a4027804e14c46d24027862e009c2568f27004e379c76946579dd6101c20686990d3a3ccc9a48ebc895b632c73c8317804e202c18b8f05316a3c5218bc80b1cde0c5c0138e6b0ee21db42568d811b6512b627b947f1d050c5e405802710a63cb401b83170cae009c08687710eda3b4c73f8ebd31420a3403184ad1dd62294799869f0de20ba445e81d51e4512b6013810d095a3cbc33d8f2290a7202cc5a8e8290171be418b44ad8ede12b2389cf292e3a3b4a18bc3171cb519eea60935a8baf1dc420884070eda1bbc37a86a30629009e0138da48a0f38cc66b4171807a124a013c10d1cea05c44058685004e5524732933f255622ac9a793e71bfe141c71492e326f2381a283c6853191009e405868502e239d401384a5021a1dbc2e3876d0baa08f42b4989d0bae3c6435888ab115e4d3c41893e71c7619ec2aa8e1131be141c6cf96e9281a59ac19f83651e3a15d42ce8ee713260f3431b92e68cf717542e38569021a313cc6d85068baf202c0b88e751b4217542e385690d0a04342eb85510aa636dc71298df267e3934455934f27cd175e4058171021a1a1497b8e7282e339d401384a5021a1dbcc6d850702e23c3c6d680650e2619ecaa496d11c3a1cb42eb81d10aa60d9c0f587a31de63d5414492e31d851c4e01381711e1e636c6d680371cea04347a885511c5e21344298857269e4bcc3e0940d2a1a3d5472292e31d863a5c3af8ef282e3636c0b88d9f051a3aec7688e7f2e3a3c5437c8f1082e3638401398db0ede638c0b884ad8cf655241b396d10e5905c60138e7531b6129428398e131c6171c2ea856902e21b2c33b971d2b3e23143b68e090bae07441f18a611ced05c673a85d50b8e15a401398db094a141c34298e131c611fc08681711dc23b6c2a88a391b2e196c71786cd109a1d7c44e87091dc5) (ReplayFast.packedGroup 6 0x382c4b8493b8c7a006c19f825d038239bc243848506961c7438f90d5133225dc1dd8a0f298e0674a504931a28244441a590da90eb113c2fe85e310ea24a4447889124aa494492c82211bf221cc2bf8a6690eb113c2fe848710ea495492882211bf205fc397859290eb237c4398a4c8c971914512855707c6192c16d89f71482256a325c5570c9618f424484851c8a21d429889511d8a604243ac55712a2517c957988d135d1916322841f05b61224242848b10ea27dc2f185571e22250c4f896210bf624a444892590ef21b2c36889af0bee039c296487590ea107c2ab8931127a0f14b96846d2c9a251c221893b293225824cfc89112b349644394875883e191449889590bc63c44242848b2c4225fc4cf89990bf621cc43a892892ff0f14238495985b627dc4d283c52e5a11b4b268a15088625fca4c8a789263191416d84850916210492c8957126227dcb10887314d524c64ab8847107a210492c86451e22122c2f196730e2e4ed449485fb14ce21cc4f849299cde24c424384850c32186c29889290a091916788855705b612144e9895b12b2178c2fd86451082211c92c883d2ce6186438b85991dee2552322c9d30aae24f420f8645077e5cb2494c9291479274e1f0848b1bc629044e9871700364a9431e8ddd04b5290616d8e6f1e2a290a4e9cf11083e178cb3988e911d620f442486452e5a0efc4cf89990bf6166430c4931948228f47ce464587c23c9cc0d841f08ce155c32289612932602c49d46458666191431e8023003607e421a81612e160dcc01394e724fa3cec49889d29e771174b5d4f279e22155c16d863d003612142458a15128e284c2f1962102c217ec50785990c32224492c96730e2e4a94a8b825a9e2b028cc1a4f118ef6119c16d87949e1f05fc9214ef3a64a185276fc75d1e8d3b6e2c190c29d8f0c8495b4ec5a55e1b62761c6070b1937166e291ea946f39bc51b4eb588aa554273bc3dd26f939be7378eb509a639dc26186450c7a121435b91229d6b121473b8487223939de73784c709be121c73b912c9d03117cb174e6f890e44ac26186450c7a1adc2428e1da27613248904a5fa3d2132c8f54a518c1a17724e6d83726191dee306877a9383448489584cb1f1d1fbe2ff84470fdd255e2ab89509297117c11742db8aae0b6c2f8895085b739bc2ab89571296270470e8e810c96191431e8487090a18949c485030dde181c3ae8eb505b6453452f8a510df61b948a59109235a273436c832114493ad632586450dde121c2428505225644c4325863d090e254452886fb0e9244bc87d8e230db20b5423942db890e1214282864b0c7a2544528857b0b0644fc84a86fb1c4644f410782db08e53a062438485226a44a431285030c0e1d7489c857b14a139be29b89c192ae28da4a5c1f9129614dc2e885c90c49255e243848513823a044ab8e6e9d03121c73584c91cee39e2737ce6f090e39dc3784e6f8912122c31086230bb927064e08487090a39ba2abc557090e121473b8e81223a448c26991209d03155c73b8e81098e132489d4e818aae121c73b912d09be44aa73bc4c30c8a18f435b4e6fa23a13348904e259c4a5b9a517c23904761e82498d337145d155e2ab8a57126228da70bc32524951dee243848b2d21155e3bd85eb1cde385c24288910fce49642ab96e71b6a49c4b4c813901761c5c3659735149939be30d8e458bf23912731c5f32e89385e70b8539146d3916243848b0bf617f4528969114bd27064e084850c42188c7328e63250d38de3da8e3382725b9a70bc77b1383121488f49318a6e24c23bdc77b146d24e63f4886f0ab52456221846c8ef72454298892f0ef624c62f78e168ef714c4498864b0c8a18f432784850ef629ac6f987ed11d65a6494086cb2a062702497c531090a121c0518504922b14c4242892f122a22443f392591b6a5a6405d86cb0a5124be2fc848b090e24bc2c68531090a1d74281492f8bf6294248ac531090a121c28285eb0c3224543bd89299252299c2d380a3125d24a62cc85a1014624a248ac5eb0c3214c4243848b122a38cc70b85c10b1a14c424284870a0a1d0c53885a7014624e2719c5310ef5245629889150ef6293248ac5eb0c32169c48a842b0fce4964b0d4915890e122c4788e330e5e37e43c1844912e2183cb2497ff03622452719c531090e122c2c685c11c2d389694e96988aaf1f9c92c96e70aae49c2710c717027252aa70ec76d0c124a1a70bc489090a58e429386cb1bff02ec6f3d5952d311dee2448485091617cc2b496f90a4e1c5c36580bb0ef5375602393449b8b47f42c190b69b5b0e6ca3a4da58d7e1b0c18d4d818d3a5962627c14702862cca61ccc2f1652051455448af80ee50ca402c0611009214e032803526d5201601a81c9051e02423bfc0a91d011dce21486d10bc61de23adc66102e11bc6378913b226a133c89547498e9242442bf91328e9315f42bd909e8de31bc489b84d322511bc627284cd2259195e880829121f10f3ea668e38824b13fc337888c821b010c24a408f80b2009c70b954a804f023c7378027100a0494277810c824b1474013410d8eb61bc432b877f0e92009cba7812506ce552438b808f314619fc709867d090a04343b884110ede0ffc2e7876d0baa1cac28f82e3315a0f3c14a828b1b2a4dc4c5943cf867e315c3b9885318c2))))) (q (q (q (ReplayFast.packedGroup 6 0x103420383ad1dde3afc3b08f4899f3103420383ad1dce3aec3b08f1c9117045c292459b8bb2171c34e81112d1a1adc337852c849f39e4462802707fe10342cd8d9b1b2236a43ae87631b760dd46db834b10021a74b4686b71b5e19bc1278d9e900336ec0138d911b36101c2068d95075a1d86141965c8b3739e446280271ca6166c337967b0d6e1a743b08c4d051e0a1475c47619bde39aa370c1d52f19166e013840d07fe1d8c1ba87710b8e17542b486e10b3619aca9486d9315e0ad4b7487611e311b861478e5e8b3717543b185c70ad2009c20683ff06ea1d747718e85006a08d4203876d081a0d2c33395312dd230d44c48c2f0ff62004c578719260262d437081d51c5e166c5548f1d1862222cb44943f1d751b8679e8f410d9a1b8245ece7919f2231471a87630b8e175445e866f0ad23b5c7708e911b2e3b442a884e11a153b8e2ea85c70ad23bf477196e8917b22f432386b6917b006c3b787710eba38d43b185cf0baa5e1c329858d0d3a3a4445e96d318613b8e7778ee709c2366a71ac02707fe103471a4cf99cf2231401383ff081a33e471ac76306e933e64628e7919f21d8c1ff85c70baa38d4337804d094615b40ee8db1275138d603a8763228217542e385691cca3a1473a85511a16131c97d8e6a99f323148a0875d0baa173c2c8840d080e0ebc7678e351dae33e4771528787825cc28a0c7631d213b661a58e849d23009c7678e9106963b8267cc3890afe33e2706c0271c1a3a54756834d1c0938369b0834b069e3832741cb871a1e5e7c6b44e5b8d3a5aaa714c0271d620d247144db39c7a4da4c5b48c5918a3b626c6c2770ddd231672d88c51f8245047418d8d250e045c6d9528789d6135c2718f231e1662d47a086f90a3a3cf26d9cda909a6137c6d18d9f316a36cc37c851d1b5d363614386870d6222c43df8d8d2033018cb514e838eda23143af87651f8208d48a087692032395c7458e851cfe1c2474192870526363608b8d8ca50f1a0cb31899118aa3b5445650198b9e17549438ebf022e62c480c8f22a50f173c2ea84d309d64a1c08b90191b454a1e08b8d94a2831d9493248c59db223148a09273804e395cb548e529db31da473c4ed58dba227a462c7691daa231476c4ed5918a3b542728ed6a4cb009c32e86591d593cd6c6084e909d63cd28a0cf5b0ed22314c528ed8a1ab15ec6b048c58b9e171c3b68479118940669619018a06b1d942b650198b2212fa7e0c0271ca51eae6b986e519c1093e3848667312e232c3d586d1049d3e76a2a82069f230f1c0114f5f88120fec1b94f5780b2384ca8294e49eab091c15f40d98036033406c4f5180360354a0f4f2da11a3e1c0e1903c9d6f006c75b8c4f805a03240b94c39989e30e26aacd551e593d3e00d86772ccd3d2e00b93c29e5b355c6ad859d15dd3c9e1e995089e2b1064af14f1181fa58ca015c5e300553bde2f28de926622452779d41711213b1607e845f1d470a9c191831a9cdf10641e3846c9cc7117cac04e45883e4eb2242c5331de639a216dc60f0ef5006e16d801b0c2612143ca4915883a245235cc28f0d71378e19395ba92af03a4809448592ae4abc2424a7788a229da6e9c3d12619295e2fe8e6892c31134994493fa1ee4534177901a8aaf036c16e44858aae57c43c98a57090a006c4b044858f26295caf8893f090a290e2988a4294f3109cadf4a7787a2549a538d1df30f23f02535c44f1b91299e89f912b2032228c8774a09a4e6282414196ec949b5e8c9764485890a255a521c5fd311929060138ea11d3215447564a3d8df23cb251bc891144b49643b94a1b8f5e1de216fc41105bd285606f85269427179c29f81470ab928268c8828723b927fe07e96f493bf3784c21494b8c8a53c23bdc0fd12951226bf09606890b1224242877a933311049a542df804e0b7a4a8d8cf10c5248e21887692c091dee2fb89508b2f10c423d448b839e40d200dc957003618443b6970c890f03f4a65402b883e4cca011d84324ae593200dc01b0f22255c011841f084a277a011c9990912121406e85f70a5a149c36585310431006e00d87910056008c243802b00460f5449d877b036d121e0da8923090e122c30687430b2d25c62f19870924726644b889231412495c4ff4a09944a490450449ffa672284c22089fe94274ce46e48a12941f179420e988e93ef178c20f988e8c2f185cbab49f186665c2a4e9c24701dd26e62d08185058526be998846c93574b04adf49a5850a43624ccc5ff12e115c62f9857092ef112cc34495b804e539a4aac72b1ded0d56123915e867b0d5447583ed24c90c3619e830c92a303742934947853e3a8a327c42d0c9d250e231962e927b17dcb0c493b866611746e9493189963e42497c3e303dd204e212881310e524a605181ee90eb4a24102464f86660f441bb464b86660f4422883aa8c8b4b0430e463d889a3ffa00dc645144a006c16dc2db14ad006e3c885e3146e192c212801b0c7a17f42ab892f0c36224492c88730eee255438b8e628c7b155c4b0401b8c7a006c325833f04ba0f8c243864f090a122cb10872d126221d44d58a710e3e166488c8a770776613450d48758c960f8c31e801b067e0974327848b090a588439689310bfa21d4494871f127626648698247255e26e2494c64b09161214b1085e3084a1ddc474883d1252) (ReplayFast.packedGroup 6 0x8f4356828b095a0c5c052802d297e54040f09571221912b6b64953d09590c5e03c83172219157603c948489530154a74441388263e2c2638f888827138426a911c8503178c2fe8a1a849f14fc124c5e70ab905c600d82810e0605c42c58249047e093c35688c50ee21dbc2e785d509521dac35392e330e6194c2c7859b0cea1c342098ef90df23bd2386c76d253d12a611f85cf0baa19e43ac983b0b1a12a42cdc0271dd60a4474e44a98826435478044138522166c6b0428184924b94140440d806a0184048428180361c0c0b8858b049208fc12786ad118a009c3b885d90ede173c2e385d508263a6c342859b081a0cfc25486a70ca61c3432a8e0d2742015c455934f27ce59ac2578e311b2201740358281075204b40ee8de501fe4b72254c5d50bb2009c2e785c71d36166c74a876f0ed619e4935872d1c0a15340e987db0b6110361248703082617542ec80270b9e171c74d859b118a093c0b8858b0d5a0ffc20684a90e5e163468698530ed512a600d82490e06104c2ea85d9004e173c2e38e9b0b36093c2c5823f0ee21dbc75886a70ca61954254459b804e15d42bd857d1d62630c7184413918a05c42c5802707fe1034209926b06e630ac00d824f0cba2314124858b0ede1dc411f8171082619e4329926b0d4e1c0c2cd87610af612a23b0ceeb069238522cdce291e01104e00d824f118a09240b8823f0d5a1dc43b7859b0cea104c329459b918a093c32e82490e06162c356859b1dea3ca47ac868527420d2c45688ab25fe4d3c3b5824d27ce000472384af0aea630a2cdc027081a0ffc4628375049e1974124870302e2162c3b0859b1c1a1a149d08057115a22ac45892ff269e1efc12593e71cbe006c11f834b1d2637647268db7010204b40ee8c4e8ec3009c20683ff118a0dd42c58c2a8e0705c42c5824f118a009c1ff840d1d423bbc32e82910e063c8c9d088ad25fe4d0470c926b06ea1d8461541718b16092412788c502e23c2c97280271d423bbc148865d117a3c8a0b8c58b049e23143818fc10cba05c47738f0505221a149d088ad115622c497f934f0f7e4d049f38e931c2238ec2b98d9e82e3397c32e82912ac205c44dd8da11e5e222c41849bb8cba368c45ed3a1115a222e9628e3882e305c47354831915a598c3ac8f3282e30a44a7a865d0d0a4e8445688ab258a4d3c9f3883102e204447044831900238b20b8c1711b7d200609681dd0092364a381d2e50491162e124824f0b16093c124870325ca1ab478386f91e8239fc76b470389a613949728f1f0a3a3ca451e8e7f1da5162e97298a88493093c462802708220ffc20698dd04921c0c79a88011062162c45e8d911b5236dc26f8d9f24d6147428f83731b0a36bc6bf82e5111522f601384110bb20ffc2e785c7081a175427584e31d423d14785926b0a3a147c1b98e191e7a0b946e7888b86920aec60948319dde13ac6cd48019b2a13ac75f458b804e10341ff871706ea637420388311b2236a41a584d31002368c2c583ab1b120e146134831804e10341ff871706ea637427584d71d423c8c01a87612a62365c3fd858b0dee45dc72048178bfa237c4749251107a1e1437e861a8fff4a5c6fc4703a4e6093a2dec3b92e59092612788c50eda09247e0865d11161c0c2b98e750eb2205c7658eb91c0e1a0c9a081d325561ffc97f94ef1d764bcc4568467009a19e435887950946134c309854d1d7a16f42d748179cbe1c0c2b98fc11cea222c70186870cba4d040e9834925561ffc97f8831115a0f34aad838709ca134c3ac8f331e6e3c7428e98b531711c0e73a8e571f82222c72f8e2d0cba173c2ea838500da45dc6c589bb100e134c97f93410eb21644732926b286a38522dec5752ae1092612788c5004e17642e785c70baa49941248e951d423a3c14585bd1c1a15cc718838500da362c4dd8e9909ca134c86c8e9b316a147475486f91d4916f60138e951d1e0a2c75085bd1c6207341c293be8b7b009c7568ea1081a0ffc1ba86ad0bb2173c2e385d50ae615b470285551a16134c3b5858b1d350926462824f0d5a1c0c45e85731c1a16f43b5858b04923b242aa8e068b7b171c2ea840d0ae615b4706802707fe0dd43568d0b303a2902124c24f0d0e231438188bd11164994013840d07fe0dd43b68a412ab6343c45688ab25fe1bdc1268249007610a4368800104de09c4af6829f0dca16f440b4a41804e10341ff83750822171c2ea98a909ca134c0268f1f1e5e4f2428e81dd1e5215b470a851f0aaa3734172939c917b222c35685c70eda17547778ebf0ec21a1c3b5858b1e4601c473e8f0b009a4f240ee856d1c3257549a08f3d0ff61bdc13786f905d21bd47a04703918a093c38180790d5a520c3b54703918a1c0c127488b85220a1c75c4703b15639ac72f8e751cae20bc716424f918a39e43b1824f0e063f023b0ceef06963d12381ced91cbd166e797834b1dd5093e73c88bd049e17642e3859b31a2173c2e3866f0ee21db436c851d0c4a0c9c3ca459b881a39e445e824f0eba101c46287630b360eb401383ff06ea1dc42e785c70eda17542b487611a1630bc68e8cf70892222c365866b2a521b642c687031a32340439a83bf1e011c0e3c98d1b0a6617f438183211971222e2e385d911151d862068407075a009c1ff8375148233e46cb85511dfa3b243b08f609b2f)) (q (ReplayFast.packedGroup 6 0x51bcb774eb1888210f44b34ead844603a408e4e758bfa1e126c2c5a71b0927a62f196fc92a71db4231928c9203254c480892492a739d44a989e89b4314cc52944959d5a368424a90b09b430e3c6d091909d5b47946d090bc9d3f4084814838f201d3a562d598709cf71dcc73cc29f26b127061ef847a92bb1e1437d861a9283457c7da828523212406486814d120124663c982b7944224644f2895d0c9a18fcade86d913661e3c20f86d1056e45243ba876511d6445442483c7303624d215bc6d11cf608f486f841f06960d144e08471088220fc41982b701ba3fea48cc95d0c7e0064014865102e624643968e791d2a25044f496ef0fce1e3c420981b13f13a5674a814712a7050c4a94e95a09a1c7c3c78e94923300a44ae801902e624644f2894d0286247a48cc78f2f4a412c48c8e9f208d246611e90370bda257411f87690ec61d7481e925b209a2464754834b07622752754c23f004200a412181b72e1206ea74fc6fd0a76410a4e0c53b1d3d104e20989c09d4b17bc30592da9d4314dc9dc4e7992ba39e44924e9fa91a25b274ec5ef2b511b1e86786c721e20a1486e4e998fce4964baf927921a525764ae8793144129b683390690aa2418a4aec95d12da1e3c3058a6d0a764e9a536d3c12b36616420f846714da11ac74c95e331053a66acd89d5130f0efc4c34a6d90824964524887313c925766c4883f108249549288e9913ca496423383c52ebe21cc74e878f12ba375c5364e9d876e08fcb9c8df902fe1cbc1d898829d333a6411e90d3083e210492c87e713ca21cc93c894d1bae292274cc83f24aa0f6c74c89d51e0627b474dc6072bc93a6642087e707b63a6492c8441083e08f464e92790f1e1da486e97a50df2438274cc84124b221cc74c8dd712993a6641f925512a6282c2f88f0314c614ec9dc49c9887a10fc4e44e9592a636ec5364e918882110c4c04e8f865a5d52742c23f0486116c0d8874b076939fe22c978a9cfb21cc93b8e6e9cf32434bcf89009ceb05140a389409cd71d2489591430b064252732d0a5214645e272fc1a52871395e301823f04863c0c110960913a9394e3d096969c9b108cbce49db8c1a5ec248cc9db077a0ee448c49db921a0f044ed4e47803200a4121823d06ea0dcc39581749c831974aad8271115a0004a3c487d86924d040e9887c9c7720fc2da94929c6338c487c4e358bfe18146ba49a5934a43b2718c23f047a5ff4873439587720e52070c459054e0c6c0fc8437082a0ce419d8de5019e0384016476f86361c3418a47038cbe1c4a16fc3332afa1dbc01382df0e060dd26f0cde1044138b619983d306ed38a62f388149c33117c07e82289c2b168430c4e1181ea006a706c22f2dba1cf2704c5fb1b09381e2a481a90b211d363a8874d095938162d08dd09bd317946f44e03883e573c2374e018bfa17843d788729bcb0a9c6f24def854e3a8c1918de5862a4a2c7a782dc9bb30f840f44875883a21d448a4dcf8fce4964bbf4dcd8ada59b42b44dbfa4aa490a6ddc4431b6f10642f5979c9b5f1f9c92c96e725061dda6d4c39f1eb9369e01a828500c649a4a3442cb85960b5c20a47fbaa621c243fd88cd0e75368e30486f49b430e241c291a2892b42f41c390a88137028404d802c807b00f424a4d9f8162013c00d4d9b845e365e1fb82129b2b10b4b024d938c820f5419986430c6e1a326c8ce13301a14a26c5c3791c265cd2086c6690aa60432387c07f0975158638785610e59362620f980a9b0b178430c4d7f91be23a492a87b50446236eb7388db1b6933e629f85fb0b0933de0cb81a101b132e635183051b5a09ea00dc01b24b9313e00d986c985f006c9634c278036571a520c01b2f5928f600d937e9437006cbfd49bb80364fea46ec01b2355236600d9456918b006cba348bd80365c5a455c01b290d221e00d8f389107006cbad48318036220a07fc01b01fd1f6e00d88d8881f006c20747618036597a3a9c01b0ea51cf600d8e008e1b006cb3347038036369a346c01b1dc91a2e00d8ec08ceb006cb1e465380364b522eac01b25ad166e00d873c81af006c06b458b80363a7a28cc01b214d145e00d9380895b006c329402d803600b21b3c47f0d150c5e34380630cba0a3c01a831728d20d9c04883bd2a16556a1b3c65d27c90c5e343865d051e4d9a169c063110e4062092c5d32a765d3c09282d324de05a41b3945885a719f41698675225604947c583170a32145489484e7155a12b4091811b282a43aa18bc1d103aa4104acf910c85a7049428985150a32176c02c953b2e9e19f4169959f02d20574982831722563e2c378858b3046443218bc5150a3201fc08d42d3aa76174cba7872b28b1049600d85130a2a145c2e9953b2e9e016433e823d024a0b4c052802d297e5404ab89129225e1bfc89642d380ee01d418b807921d6424489786f105a644b2092c5db0ba654ec2f980592e9e009c6c794fd21d612b42cd80270bb6363ca7e90eb0a323fe4039901701521a3409291308b17009c7c5912d052a0a3487d910d21d6547c03e811a895b098428c85d300b254ecba7867d0b16175425686751f160a2488695372a7a516233ac01b0a225d3c33e823d0d36194c2a384b88bab17cc2cd805d00ea0c5c03c80731ff242448969017070a02a444688dd2261166e6de80a48b17006c13085130ba6) (q (ReplayFast.packedGroup 6 0xa9c18a82751bde3a4472c8415085e310c5d28459064658fc153831504ea37bc1e6958f130a1e3c62d49858882256e72b9242879b1164191963f054e0c5413a8def1d2203841e68b392aee20fcc0d43cd86461164b1f82a7062a3a8c16f82751bde1b6c4ad844106fe57f4b03957711ee5e6c3f2883f0fee26144c48db52dce2454b4f80a9024e00e40e283cd00ce52da4adc5eb0882116419182a7062a09d406f8e591d460b7c13b8c351c9a2acc08c92a1253e02743b7895b05c13a4622c8323054e0c547ad8ea29bdf11641fc83390676035c6f742df88660b7a742c41d2665397e05181ec9caf107ca284e47883a20fc42092550fce490c0e382049c831134aff4e319bba56da67cc59919f10b2e01382ca9c2310647c84e07804e552a254c0270951374e01395389b73009ca904da787b6397a6bfc60f1c0d29a62288dd292770f5449d41df83be54fa531c4cf28cd285e302985c881f100c2074a11804e53f2505c6712ed51b2636a86c893f313dca3f49f588425ed24f6c2bb2ee92796215977e93c30bbca6f49d5888a5c7a179c3ed05e51a3622c868c938b0104b4049b583ea5eda4d7c2d13049269e22297e493471064b21499b804e5b7a4cbc02724fd263e214952c8ec30f543b044c1851e13024c6c0272a3d262e3089808930f009c7a6497b876e3f32208c3e12b49103e208840e92e70cec38a4967907e39ba4b1d3e91c22532a4aad65b1c2625524a4c9af0c31241ea6488409207118420a4557886e155a1d5c7951232240c010894912c60eaa481c919047e43cc2f884732c3a387c4b383b70ed21d7c1ea8903229a44fc4d38907132e262c1c5838f2eee16a44cd8ea1131d259e19f823d21c208fc8798243222e0dd414187630eb2451489f914d070e390426184df24d644924b1c98d0ed2240a49ac32d2f9d24ae3338da6924b08f411f8e310ed24d32488c4412eb23c0a486c41d30f5242637f9144920708fc11e90f321c20a1c8a2490187b65d9a47fc6e52bf923ee2cc82c28d7b08fc11e86358d8e0d8e3b496ca856f050c1e4957a852f10ac1df846c84d3107c4a6823d1d3100a63f388911c090066134854d0042253411f824313ea18d400c888f1122226c92a92510fce496442492451d7a04e438b88ff13da17ec014890d3086258c22d829713f21d141d683b708e10a5e11f82432bce245439783b7075900a62fd88fb046607041b189630882088c92180670316236a00cc6350a9a006414b871729561af475e4019847e0064014813902e649141ed83630fca397c4b1925524a227b422092431cae37442bf845d1bf227e214bc635052e1f9492a82b711ff3a142a0925b0e96258c2e08f0f0b210a5e31a854d083a491414b86bd91f608fc11988df24aa1af40e083db06c6397c4b189ed088217fc111924300ce062c6bf46bd91be4954475890d1c0a27b4742896312060714921463593aa261c31a4297852e0ade15b89ec8c6b10f42f2841d1d765cb464e955d0e2e210442386cb01761f9c41e9245027217ccb9a84971b9e27844f683938b3e374215bcdd10b3e3bb44f042978be65dfa134c94d056e2794014801902f65e7c134829686c708fc12183db1b710a5e2f28901124a491472687e7088210f44488973141638147428a6284d35e7c1348997078a40f41e2823d21a60f141a797f71d7909a6bcf88ff0bca10740f9823f046608f41db876907b6265c505843d2e5a0cb464e8ebb2aba20fc42088451066197c38d87e724b2204415c80ab0d7a491493c8039027a09a41c99643052e456403086830c6909a613182692dc90ade31f86510e5a00a400c817b0042253411f823d13ea29a438f814d20b641a44d183c5050e41ec3b49080804325341b1802108ce0adc11e878f12f624ac21e8e911d0a285a1b1ca11004225343b2878f08ce0adc1ea85eb076e090411e890906c6285c539843d138a380caae84330d9659521b1c3b70886259c48a8eb908660d8c420986f24b24a044da49098bd6244449a843d12ce10cc4844a73afee4a02508c021129a119c15b83e1142258bc1fb83aa942308fc0108467056e0f8472f894d08ce0adc3c78eb1125708f44bd892a93031104c334903883a21243f6964d2dce240c0a1896280431e3c0104909b0ce2422010c02114b524ae2f5986712560eaa010c94d00420edc4c049df8a763a724c0c467056e08f44bdc97b0e2e0de409c96e70fce2104c0d497b8bd6605a1d5c243047a0dd471083728043253401083aa925710cc4e2402188ce0adc1f0841d047a24ac748897b14e62604301802113be05fc6f0402188ce0adc1f0802093bf08f423382b707c2107411f96e1306e1c5c75d492b88ce0adc1f0959b0043191c32887572236444423382b7004208f44bd8a730af64b4488643ab88ce0adc323823f004200a4328824312561d5c1ea8e4707ee0eac30581b692f7110c20e85eb1da1259e221897a9257119c15b8ea9129a1074495860b1d22259c49a89df1301259e236883f24a237c4488802312cd25ee20e8243047a17ac75d8f3110e924ae23382b71d52253420e8a1114e624acb98860b12f53b4675d95a710e93aa611f83d51d520ec2305c60b2bc93b2e9d385ed2b053b263f394f09cfb39f41f697a09d830cb4bd04ebf8bfe4ce275ec5e32ce53aeeb7d846c92a707ec4a94eb9883a) (ReplayFast.packedGroup 6 0x1ee497f934f092e0b4c277851f0a3a450c8998ffd22964f9c125909f03be4392169c05d093209c401982d32b3e4392169d13901120b4c37f914b0a46046a12ec05d0986097480c90e4862f072c84f812d00ae125c28f851b11524cf212ec27104ba00ca138c28d00ba130c88d831721ca09c4261809303aa450a138c68700ba130c01987b90f7e1bdc4589177297a427c8a7812d063a4abcb34424d9d2e450a11ac085046903fe884803300ae3a2407f82950526446c4c690e481ff03fc477914c81ff08d489986850112017426186ad0066015c74491430a12093488d898d21ca147c7fe80ff213e072c9f38859081903fe11f803300ae04b4713839f04f20ba407f877f2035093601981d51b3a439433e8f0906d23ff48a58031317908d602e84ef2272021c6d941819b3e3ff2043c8ef2211017602e83b70d5a00cc935876a80bb00cc88d805d04ba439202ed11b046a43dc02e8f97049a021c01980572286060484f92c31c4e1594040839f0c6e4c1c251860f0ac662b2126c1c11b3a0f6ca1f9132846b01747cb8035010e00cc935914f0cb2018c11a81c1228613ac9e6955a846b442402e8f9700c600d4043803324d6453c32c914309d6556c13888ad06fe4bfc23c917b0499060627581cb1559017611a80870066015c45794ff2866078c87b909f00ba01cc03c901b2266442423f8117022244e47fe84cf14c602a401d8aad10b60604a4840878066021c88d825d21ca0a4c1438f97115e43da12ec67d2b3d021e0198057052a0a441458f9721ca43dc554867d2a7605a412e4059a29a045c3cd403f8df24532019d109010e451c8278e89228600fc7cb84eb006644cc297911b0aba209c87280592a7a381c8a790f70cb20a344594827810e451c8848033226615748a1803f1f2e13ac827865d0526209c45990f6904f021c8a3803f1f2e0a4c8848033226614bc88d904f2286074427592c3010a079c4778aad229a13bc3cdc6fd22711576343868121ee453404288ee8a5f00cc8998087228e450c01f8f9709d6442482782950a5e439418b882710fa43dc340837f229a0c14965452f810e451c8a1803f1f2e0a54019913309d644248278e891c0e43dc343852f0f7e22c49ed914b05a2147489c86fd27324532019d04f228600fc7cb8087228e13ac032803322360a549ec973e8067021c8a38685209e450c01f8f9703a213ac01991091d12157487280592a7a453c32c8555116e5364146909f21ee02044c6455d83a2367201fd1431c92439401f9133010e451c3428ea90cba4424827855d22361e6c43088b10d620a1c87b9481229a1bf437c8ee522711e6e04391470d0a013488493e7213e53fc27e810b2272298c80d455d8522209a01fd1431c9243948278087228e44240268ea909e600fc88d8291104e19fc2ae403f80f204447fe810b203602a4052865d007e08d4a7f909f024e019c3cd828713234b9487b479b93220f6c3cd943f115a556c87b4ea9a212021c8a384e5022e44e2724d1092d66452c0438e3ba28e360437f91389b03045c884493fa5ca44ca043c0872211089e2689362810f089c8a180871f2e13ee08b901b1b1e44cc33784ff111a453489c84cd09f63ff43bf8d81127d13ee8a685230df6452a043d143044e413c01981d1010e406c3378e3b0a3e13ec446967b1ffa453489984d52a3138ee80d913909ce3b5c6e9c05f011a1ee49a793792a2a43dc9f6914c810f413c8a181d10066089c80d805f010e427c0418081226643dc26a951326f1021e827914303a200cc113808902fe079c0449143024a439451e90f7010e0a1434d84f1155a390c2739138947b406c02f808522661d2426a944a824b004c04492fd024a021c34e8e430235049697e9601094a1a6c2788e432a7604949884227a09e089c03d807300fe01f484f8f97226643dc0e18033228638ec26a8ee310b24dda113d1431d163a2475490e51bee44cc6e990f700b2413c7698f970066074426a910925fa53ecbb78ffd056a0b341628ee30f761ee43e2934f26ee1d2408791391c9245340618309014e040c1138a3c9dc7018c0464ea9a09e3aa487b8ee1a82a4422754cea9226613c4a329523229a44e437d952922953aa6884810b1f2e00fc77091390a3e3ff47718ea9050a558c772c51d22953b8e0e891429dc344240858f97050a134408390192cea3ff43dd914d25fe0c24a00824b22953b66884810b1f2e0a1401a807b00fe427c899968f22853b5e6fb913285a703a47438ed31f2e13a437e82d29da7042c8844eb189c2450a754c4d52285201ea7a914290031a4c0388801100e216ca3498d926ed13de35684f7022e140a27bc4f722723a4487b828721ca5acc37f914a9d2352046d9c6fd22991ae66d986b91ffa367c8274e3b80f601fc3a44d978a825912623c22b045217046cb4ab389c25172555c017002606ea554c04b28e50f361cf8399026d0b7e21497f70ef10386220934b1c76619a014c459064658fc153831504ea3a440708ea305be37bc36d8e59082a10bc1e693c12dea3aa4b198ab3188e00a45558aa91d622ac2623cb2d166e110c2f193271ffd00a62f58029185230cc6188443186b16847ff40298bd636ec7258c490052311a559cc35167231946318ab31da300a4a784eb1888617f4bd34ea9890e0f324c2c5fb18b10f3622c83232c7e)))) (q (q (ReplayFast.packedGroup 6 0x44cc0208031224e018482787630123453c031d4cd1c55018688d803321ee00d47cb946322661a4cab58a0b0866010401891271d1655248a7855129ae427c6c38e2329123c5a020c0351f2e00c489384c32286131c25e9132806b018c020803521ca00c489384c3099644cc34d931c808300cc87b8031224e00dc020806110ad010601a90e50062449c01b91431c5e453c0488661229601041b8943b209d02460188493224d01863e0824c80830e848844035806a01043dd805da58a00c471c9126808300cc87b8031224e00d401b824c806b00c475891268067018402e80351f2e00c48938033209e010434e9109282a406c02f80910f761ef496292ff25e603fc88d80a721ca4c7426184f5228644cc2a9950d2a2a427cb5a914c814f0a3c20540918062449c758808c80c34424019904f0062449c01a8f9722721374030911b0982439402e8041282a4bf480d8ffd00be02a404687bb258a1f1424980c10c5a2712030c0351f2e4fd484f80610062449c26e805d0066413c020808d0f764b1471580a680bb00d47cb8033209e073c0e1911b27ea427a01ac031224e00cc82780411d12284403b90e526260ba401a8ffd1dc2406c0548d8122724424a40914d00ba030c15d914b2d1a130c27c877f226501763e388510df638f445f914a806b044c082901b00ee44e401a805d288244ca02ed09f00ce00c48938e8914224394334869d2d560dfc019904f094a13148a1874911a100d60238031224e3a2450890e50cd21a74b5580770066413cab39133098a450c0fb884d269e4424a089481229900ce34e823f00623a2474580330aea024401a8f9700ee5aac02488d322864c4c22c8749025a077471183a5005a146411782ad0b9617042e684150172082c75b9471267900d604891390062449c01b84dd006a427c030805d21ca54dcaa4911b229e0724332808d0f764b14249405d806a427c048913900ba018e3b4911a80bb00c489384dd006e04ac0314035806615d434e8081006a4b4489940359d12020425490e527ea446c34e941b00ba00c4893809122721374044823f094a019435c901b0a0a00d2048c0330d3a00c489381251f2e024427a914322661d2403293f52836446c02e8ab300c504ae402828f0c5d02468a181251f2e00c489380330aea12fc89984cb0d3a52548a5823f1d121d249fa80812836446c254809100ba0754872901b2ac60602092c0330aea140446991430ae61d2207fc031224e1d9c8a18e2f229d029e3b3914e80671da40194035a27203a404481212d1a0c148a586fb229900ce770901b006a00cc7cb911b0d3a024498a941b04f644cc84f81c9014e0a3c98e90e4814f00c489384cb18a224045564091a236017449f869d0062449c01b84cb22120c1498e914d0d6e4394a08866d10b61ff48a7403580663e5c88d8e89098600d48998085262a450c254805d21ca00c4893956100c71d8c8a7405d9d123a2c14790e522120154a7d976f06020d7493d403580663e5c03284c3223600c489391430956216c43192c50f8238bc749914f2a924392019c23f00ee012498982e9006615cc09684c309f200b407b9133014e406c035942b095500ce03b93130d3a5aac22c8e891422439484f9509075e00cc26184f9226601bc01891270956222c42d4033809208fc03b869d2d560ce401693131d12284487291430062449c07b8def127e1294263859318a234341238c9e806300cc8a3914300623e5c884810b09f500ce0188f9700ba13f489c910900663a4487b403380ba00cc43088b1006a439432e84c3050e556a019c0311f2e017427e9139006644cc5318ed3203500d602e80311f2e13f489c86ff2296212c884403380623e5c6c784f300ba451a018c0ff228e024484f80312266020c6fb4031806603fc8a3803521ca54dc88d8e8900ae024484f8db921ee0a2403182372286075411e81391d0e11fc26a81252036367c00d8ffd014e00c4049879d0dc255bc3dd87b90aee1f1437b93f707060e0409580c10186109c14f83f4824b00d487280ff228e3a2401980570122427c6dc90f70d26450c26a953722360a24451914d0d2e442497e8e431ffa44e40188226812300cc07f9147228600d4872953722363a240bf80912266228487b84a900fa04948844091806603fc8a3803521ca54dc044817f03da450c88d81d50cde015c2788df72a6a49ac251801f21ee453c2a682890c4e0cfc70792af02e500d607f9147012244cc278953521ee00d476c92fa806b406c07f9147012244cc34d80351c8644e201ac0ff228e0244899953521ee0a1401a914309ce4dbca05914c812300d407f9147228613540488285051e442487b911b282a4fd480d909f039628f46e94091a286135403284a5006a077c84f87490396511404841df83be43dc07f91472286135401a93f50102446c0ea8ee12036374c88441dfa28613540ef91390a3e14747fe914b0cc60aec42941df806a1a4c11340ff83be43dc11a913300ba130c0198499049644e412e90e501fe567c03e80812236406c84f8a6310b25a9212ec1df21ee08d48998685052600d4113424b80ba130c019851f0a3a450c7fe914b04964394149956303820c5a125c51b0a3e017424c849703be43dc044803300ae03fcacf801f010207b4454817483bf017426180330d0e0a34138825d0f76) (q (ReplayFast.packedGroup 6 0x28d423b889d08b20e8438e8d08895b1acc6a244a98d66351425484ad0d2e1a643c78f470d662fdc4fb8d62895b1acc6b244a98d66351435984a90f1e3592254c6b31aca1acc6b186990d2e3d1c29886b30d36178c5fb84411cae619c043924319361b2c0bf80df0b2656146b0878d032211742064493917222ec92892592ded11e63598c4c88ef103435986990d2e1a6c23b846717ee3d1c9e0879488ef31346e5883f24aa3c0c6b08593273e05fcb9c8d6488eb15eca2393ee881b1acc696440b80e225449bc43f5869e527a02cc6730d82093200cc01900b1017600c805c879f00644b143ab8032367a04dc01901350e9e00c8cf6874b00643a643a18032364a1ccc0191c190e0e00c8f5081b3006406c401b8032006a1c0c019189d0da600c8a4086c300644dd435d803223721acc01911b10c7600c88c4862f006445e4301803222aa17bc019110d0b9e00c888285b3006441842d380321d8215dc0190ea50ace00c873c852b0064346427d80321a2a138c0190ce909a600c865284bb00642ea40d78032035a12dc0190b15096600c8518849b0064256402d803200b2125c2cb04b501b603693f8848717bc31285cd1bae0374120d5d713bd00664ca8019124908fe106820f07ee17041164233883260ca113c7431e8d06062269262826314e4091412b8be24ee2092d189024a47341428fee824b0a4c1438fb0812310d46d840198c9a0064193863f08ee11d409286d9132a1af408b811102560244946412b8c7e193436c85d90a5502462ed852a8033288400c81310f1e294c4b6844104662534043812b0d960242010d33924ae490200cc1310032294c01082272995006609884630bc60064095843d13661b4416f83b703022812095c5e330ce26ca00cc953082e118c0fd876d0c9a191c31f865104860c8c21b8c2f0de60064b718181139204aa119c5e5083a11bc42087e7040e02ec4b68a0f0bfe14c4c458a4930f604e44b68a0f1b425d845194227821e5232098ca5b1442110c11997a5047e090409886e5123e272c1918227136625b420d934b250e20fc73f8a04826304c45108a5b2f4a092c48c84350755092e2218a530bfa1e1447c82359092606a098ca5b144208ccbd280210262110c529894d123e17f42f2841d2e424ccc0e9987a82631b94529894d139610741138130846708d451041318bfa110c119846f107e210447e894d12da495492887e70bca61ec921969f1cd204c410342358496296c4a6841d049a08d4529424d8bfa08d4221894d0bca4cd46d08a33132a028c35e424b846a296c22192af083e294c23789b3047b28944204235923258740104227847e090407e8f0c83ef0a7c17b41df88322442048c241047a036c04841cf887a619a0c0c23f04865ae2098c127007200ca095c46f04d22102092c5c70b924a3207fc5e32b4221ca053c5992665024621b82e4810f178c7014077839a07247c74059918a0162030c7693051017e20f928680b317d42ea925a807f09446134037874e0e9420a4035824e019c3cb403380ce02a4a5340318066451c0189127006a137c8a14035806600c401a80410a1600d47cb80372266019401f8058806f442401991470aba442401b810f203500de8a18033228e00fc0189127006a3e5c01b867b229e196c03094050a9a4f9401a8f97007e00cc8a38031224e017c746904f2a82550c7fe81c103aa072c027911b05ce427a030c03f0066451c01891270cb64ab201fc0410066451c018803f229601847cb84f72211018603090f70066451c7448e8b052a0a4c884911b014e4392030c033228e0a341438f9700c2439201fd109008200c40199147007e43dc14684f71f2d00fe019914700ee43941498f97290200fa03bc033228e01dc477803e80ef00cc8a38031224e3a24745801d002601f403b808520363e5c89982952236547404382cf058a3ff465c80910eb5021ea8e825704b60d6431b863905f609ec1598dac808300d47cb80411d163a24019914722120a5488d828d21ee0a4c87280a722961be48a68087060a5714009931907320e6ca8e951a814f19dc168960104b20054009836106b209f417d8641056636b413c4041814e00cc8a38031224e00d47cb8037008222b2053c031224e00cc8a3865b27421ac48998033228e1a1c4c840598066451c0188e73224d00d601a90f7221200cc8a3948100b101760248573005a04c42c84035806a439402e914b00c35acc884405d806638ea01ac033228e0a1c02e88ad0069010696282d8806b00c4893865b2ab500ce0189127006643dc01a8f97008201848729109014e413c07f8125286601e408891331ffa4de49f18e3c824b00cc87b806121ca00d47cb80410062449c27c83cf226503fe053904f00c2439402080351f2e00cc87b8031224e446c141914301fe13e4899882f1002427a07fc06121ca00cc87b911b0506029c8278041006a3e5c2b99525213d029e01990f700c243940208031224e1da488d8283100d01860309142812318a48a64061806a3e5ca3191332ad608f4020803321ee00c48938091209e54dcaa48061229e15d42c986650aa24ddc03a812d10b6035c96280fe81231d8c0208031224e024488d914f0cca4ad42ba80a6812300d47cb94632266010401990f70062449c995809081ff00f47fe40a7806a3e5c01990f728c6) (ReplayFast.packedGroup 6 0x100413183bf063e0c9c66540658d321a748e4921924760a0c1448387230a01947f5400788ee11d4256847f0ec61da423c86b30d321a7434b86370cfe001c1fa85652362488c90f80710af64fbc42d885f258a21a40799175021a14bc904804d09461534a6c855c81e701c49f7885d116a1f3435692fd200e03cc7e981d10f4615342a9953b241103ce1228071046e0224b59829b02164874407902b0d764954177827f015203ccb9c86e88acb001c23b84ad0ec611e434c869d0d2e15948e9923f05060a248c78ff325fa4024085942d205d159623c87690ec611d423b800707ea12b4359869d0d2e19fc2b290f480835d3c0208e128acb15ec0e9807105060e1c9bb87a3109e217c431854d10d2203439c82730dca4634a9d922e87eb1a6434e907b20d242141418289070e416c7b88065881a282cab58041859a576a003c47708ea12b43b1876908f21acc34c869d0d2e18dc33f800700820fd4032906120fa3dac038828520aa5d3c425953b067e41dc2a6870280cb019483582891ee501962b28f6700ca0a3c0ea880b20a10fd6085804d094651642a083f50b62435483545b185061594841905d2016384c177832319ad1596038857b0e120e1c2ec43f5a1aa41f2020c00708ee11d4256847f0ec61da423c86990d3a1a5c33f856f008240e411b807107ea41f483c90710af61c249f786650ac90fd634c828307ea154482b907f141655ac1c382cd2bb610321fac28300e21acc34c83f51a16282c1e487a320b90106020906114da41ac8318f670cca075497a404180e216c42a880410baa41f47b593ef27c638ba2eac07105120f243d18f728b633db41449070808301c42d882891ee601047b645b1a0fa41c4020c6650e25001e256800700810fd61bc86b30d3a1a5cab582c5059a042caed8377081a1004131831f19b10106256804100e219fc2aa94d908ee11d43b187690d661a6434b863707ea15742d887a303a23e1a2d8c69900611576038810b009a128c8fa94590a8a15743d190c5244240b403a82ef005a335c2b1c111055a02e22aec1c1014a01d484643f580e20fd49f7885b258a38ac88543f580c6482a020c55508ee12b43b486b30d321a7402091b30e1215748d286650f4e0fd497a833f22a607445058fa88abb1a7434c91b30af619fc2aa94d92156157442f92f3289e16c47d481c100ea51ea2aec6970d3a46bc33f966b28223ea40859022808312b4003c0070d661a64020447788ea12b43b187690d321a7423b91a3234246648c8800720bd11de23a84ad0ec61da423c86b30d321a7434b867f08ee41bc8f291fd240a1554141828929b245ac7e290bd141655ac0258075086602941bb8e2d0802103423d92a304c60efc6654477895a11d43b187690d661a6434e86970cfe11dc038906d23b6478c2aa93ef0aba1e8c42d849503825fc496280751c56029402691d488ef11d425687630ed211e434b867f05060a241c3840d08ee15748b18a0b2ad60cccc03455d80e215ec9f7885f10c621a440698950e7209cc38486e5240511de7e18fbd1ed2001e2aa834d000d11d625687630ed211e435986990d3a19fc23b855d00e2158c2ea8289070e10341d885731f8611d47de45d990aa4fba2eac4770b8f1da487c45638aba11dc3b484790d32479435986990d3a0a242b18fc48abb11dc34c869d234611dc25687630ed211e435986990d3a18dc8c8855d0ac715cc1d88495081915767d380650aba46848cc81d50f4615342a8953b308d1576147915703aa1572297c237050a3f447e987090cce3b5439b4477895a1da423c86b30d321a7434d863708ee4e9429785630ae60ec42c9840d0b8e605486a946b2189171e141949a8b17162c7e5828522dd162e14182891f3d14be31b8477274a12b429785628aef455c14791a88ac71da42b184788acb216c42f889f10d235f22b1c69d2d951576032828f0f4645742a6855122aa015c251452f8d661a6434e869b0ae6164c0208d610b0615ec857451ba42e0a0c8c14519805a05cc0bc80cf2fb911de193847689fb0154bb744fb8af644d227bd173108113061dd84bf865a4e6a256c69d0d3643ac256869b08f21da4144910c895b1a6c7c5876908f21a6434e869b095a12fc26083b1081a44341c2909089831d8c3b486b30d321a6c2b9807509820de4ab592fd058a094421980a506ee042c71684010266309c05c85cd284a08bc0df44c18d6615cc3b187690d36282c260920f20e645b427ac34f1a111306141917d2966416225fc4790d361a5c34e87690ec612b435991a7237e46f425f857320ca52cc1bc96b323761bec08b91b6897f1a6c34c869d2382469c85683b107121032256c7630ed21acc34c869d0d36475c8ca91f105060e1c8b0840d141655ac1d88333086615cc1bb44a9a26215ec89f447788f21acc34e86970d3619fc35684a9095a11dc20f844308de20fc420884524a249643d984bf0c26335c22186e51cd25a6c3c087050b6a59cc29a870910d64d3c46693510e76098c8de44bf888611bc6b184bd908e20f441f9251088617f42f1895d010d11de25684a90d6611dc07480fd17ee5db4c0d4477895212b434e86970c8218dc18c8323083e1b64221846f108a1ecc42092590d2e1a7418c83230d66326c35986990cfe1ab4368877326a6452c38087070a6a1c2436e886b1462))) (q (ReplayFast.packedGroup 6 0x158224ec49d11bd15862fe85e30ac2237c43989e68ac3120c240849d906a07d44b7447782c25404b0183830346025c0f3440d88fa120c1f881f512ca25a4439871f11ca21bc2af813903de0edc409423f847e58c40af81530cc10fae2b289210b56169c52585f50bfa178c241848107d607d42278477025620540bf88f10f06288c39784312576164c51a938b096a0e0a1f5c5fd0bc6120c24083eb07ce0fc4224883511be1ddc38b840d2e3625aa206d637016628021f5c3eb0c5225ba1f5c5410bea17f42f184830902103441f884124a220d492c878307d61ddc39787170ada05b44b785410c1e5f0c20380b704e1103670f864d0166278c7378a1c8167183c70f85410bea07e4206925b08e615ac107872707ee0ffc24e8561045a02cc138440d8c1e15040ad816d080e02dc138802d096a1032203c60f0a8217d40fc822b045e366c138840728c119364b28e6f12d1191e14f81808acb15943238626847f067cb179631047e10041fb80f908e65fcc1c146478bc617f424184810c8d0d261a491108bab09c4be14565929e193452e800514aa19742f185d512de4fac32081af05b2279c2b28a4a8bab25f432085d514c918a630786288cdb15240d48159295919762ff865c8cd3065c0d083828ccb1984623462d84260fdc33082291b36066c31683008cc303e43304663ac661944330c0f5005919760fa84810906178c871465b82c60844071962507f2034478d8301005a0fdcb2582288acb179c2b2465386024faa04ac65108b617d4114822f034e17341c180950c5d194607c962c8c9b189c2fd84830902178c323ce7121c5191620480b88c8311d4a65463f8bc61862317c25d285118b62e6809488eb03e423a4629886211541cc4627800a29522edc17f2f0914beb7385eb23010016002852e8bb3532ca32898a88eb03d412e893c846b09a401684a10ad500160028475046a090e29d80e3048508d63c785ef0a7618942fc8a5d129e07cc2f5823488eb24842f784750a764ee42ec44758c1614ec2f793b908ea25ba2ecc005146a168c52745d59b62159421a89ee8b6704ac2d8c57f1bf111d623a8a4e88ef107c240848303ea20844748777088620543f888470c6618ac6e48e6f08ee501c390458f909224522c2c10b03d9159623e848310e61c7c9af455da76e163c3a393bc88eb180c23a932d3085001675280048ab311f424185e9028a24e4b774005800a25ba2a9c33307a6394215cc49705721c5c77f8fcf0d9637fc99d451b8e2e1de427ac6cb1dfd04ae0fa8483090216fc3fc8220800b1e3c28d8793000a1e3c2a9894f03ea288c27a8481090638a45258a23083e15640c2812b149d15662208de107960f1c2ac44f588821fc44208221301e07340e4847d08fe13d2095c5370255156677889888aa707d424184810bd610ac41a88150fca20fc46f87f12dce56fc7258777267204e438b85530ab206140e2964d145261bc5154559ae7208842208a2c8aa704e42a9973913f6193c50c455388fa11fc0e381c309eb448489584f31f1d13be2f88624895b15fc8d640058f260014511408d8bde4b6a002c1f50f1e001428d808c88ef1104319863111e21fc44208df904425074b26408d94ba08d42ef8ea0800b1e3c23b84ad149e130c309800f000a13bc2f385b310f622043e987c1029e02344908a4b02c6253a046c4c308fa0024002847f208240fc279808d1ec913be301844103ea120c240881511e21fc4110857f2bce2972256c441083e07d424184810bd6293c3018835102a1f9441f88f10fe25b9cb26822102720edc0bf857f03d2579c49b4477924211dc27784ad129e587452584f50c0a154a27ac5e703ea11f42418481106e279c43784f4895b12b452744ef8a5e11042f584ee8aa71e3c52e44ef88fa11fc895912109e213bc89d91350dfe380a297c7931445146e3028a5c895b11f423f912b224213bc9dd42358906120411a85be88ef248423b860303ea120c23f84810b7e20dc42487b10b0a05fc0c880a30f2607b41db83e107b6275c4fe84252c9911de301848308fe177c3c7853d014618942e585eb0bce146c2c288770ff214bc23b84ac8a5f113c11280e9023603744a7451b82fe06440f683db0eca25149da8a0c89eb1c7c2ac44ad94de11e630492da88ef375c4af4475890611fc0c28584881b183cad7440b885a4dd21fac27d2a4d0d9e221829f0836394a1a6cd7b17325e7c69042ef8902120c40a42198856086215cc5f3295649c409c88e92d7e529214dc5a710e6092447485bb04ff20f46c2410d883e3cacb3940f3a2220e2484a409587064d0c05c406585060252031c3ef05723e72020cdf30b4e1912006c57f0af642fa003c4790d661a6434e86970cfe1da43b184ad08fe11d423b800700ca00348d4921b20ea485c11b870900c6481c020837909ea45ba020d74f109654ec19f92150a9a197c35d88c6801b1da43b180650d661a6434e86970082471c8e590670e12624c1a691b501e64bf4ba78e13109654ec80182cd238a153401c95db0cbe1aec390840d1182232c1e183670fae00340a840f386f23422020c7690d321a5c33f82830082162c8c3851b070e042c80f82ef0815010614487690ec6019434c80f31fda3dbcc4983871fb6010420640f38ec61da4359869d0d2e282cab582c5059a042caed8377081a) (q (ReplayFast.packedGroup 6 0x52ba318d72f005918ae53b984114d1189e94092771bd917560dc908a8b67110c9248e68897b12f499b44938926205c3804559887e4cd2297c42b306513d603380eb09031f9c24044838e2e13d2240c005085617acb738207024e00e4a88438d889e07d492a9251071a20ca23fc42d066637d4177447d82b65c921f5c4bd30350f9e19083a587be4df2177c7f111e237e4b9c872f02fe29da16cc829103a10f4131967e847f126cb1a417d8be6036425094a482571a9429740b3874a1752002c3e714ba02cc525812b08fe24841778943000904ae2ac8a22800b04ac05985b30ab2001431385e503e6120c240842b07d6438c41a823f0fca223c46f927102fa270c506412b87d6001417780b30c22189c2f281f309061204871926d025502ce16c85b305de02cc4ed81b10ab2288c9208a0681670b640e080050c4e17940f9848309020fac05990e287d70fac31342d985b2189c1f580050856189c2f281f30906120441a847d0fca223c46f81391b6a186c9388779017616fe298864e85b30bbc16c89208b6716cc49080050c4e211c41e8e05149e18c43198627000a211c41e8e0507ce18ac2df854d10821f9c2f28e4b24b249c439088c1119a1cdc3a180308b7f16cc42087e70ab2001421585bf145256fc48d45bf949616cc23f89208b6720fc1778463000a189c2f281f30906120441a85fb2c5e293a177c2ef12dd15663c885b285df189c2ff80050bca07cc24184810ab210ac2df882105de1fb4474889124e205f452545598c4e17fc00285e503e6120c240882111d21564326871724e119760bf89da8ab3189c2ff85588c9b0014215864d000a07cc24084830c4e17942ff882111d256ca326c0050c4e17942ff8481090607cc2df87ed040e02ec8fa82ef1122186c29893108b670f9c52e4559827211f21f3c00503e6120424186270bca17f441088e92d32193436585b30c4e17f400285e509061204b1d88910c3614c40f9882111d215643f688f10df61e14b0383e70892081c93880bb02fa56144ba926d1419193631385fd000a179424184812c76224430d853103e6208447485590fda19341028207027202ec93887790c9f1c5c36595cc8c9b10ac00245b39242189c00285e5090612040f985fd21c616ac2d385590fda392cb1d88911c0a16cc326844f0892193c32e8975025627ac50681b10ce71d2c53b465d800a189c2f285590fda0f9c10380bb040a04e42fe8483090258ec448861b0a625d82327ca3b147e25ac6cb8a008c9b120c2408627000a58ec47885fd0f0a17940f988910c36208447486fb2d3118b6395971a8b67288c313800509061204b1d8841083a5c022b2c42f1bc5157e395864e8ab3001431385e503e6120c24085fd0b7d14be968932100fe36aa24ec7470e7e093223fc627000a169c2ac447d800a07cc24184810a5d103624b85390a150fc620e81910c0637821ccc45d0e9e1e3216cc19f13b508c629c97608423183c13882308013241c7374005800a2954004894e825708442d3812a8423249c2d08a6481671274527400f892e14e47e7852680131594108800f016600241cc85a70f2229ba095c5991259002605985e30c6618c409589371236249c20f8599125a1d0c16c89050bfe00c439b87dd00110b6630684632c6e5b74489843d05b2243c1dc88128257178c2d385a11452299409589752c6e283421e9867255e26da095c5e3090612040fa85ff088220d4095883f039a603a059c0b30f2229721ccc791126d02ce2f184830902103423e89371236184423180b3073224b421b85fb1216619c36883f12ba511f670f85e30b56168423e861108c60e6421b80b3145627bc4de83c705bf1b4416f40b38c2202cc3a185410bb2163223eca45016629d2206ce1f0bc6120c240840d130624dc51689fb03ea17fc220883512cd103670f840d0bc6120c240847f03ea17fc41a82ef107e1fc423e891b125a490c781857f12261d14018447f920a16844be447d8b4228ac4f783c7301d10364ed817f0bc6288c4b784410bfe04aa19ec41f0bc60cf475e43cf88c60f3a007c5650422003a068d35d0abd003e6eb80d1001e29bca2f89fb10e623ac424897f1351003e6eb80d10bc6120c240800f255e26dc2068a650bf61dcc46f883507e2619a206c5e3128626044ba400f9bae03442cc800f28be27bc43988eb109225fc4ce400f9bae03442cc85a50bc618cc31889430e8600c439b88d72892003c2ff896e801f107c23381c108fa120c23f8481001225aca2f896510e6237c41a8e671cc213cc2064009801e0024241848103ea110441a812b107e064c1c4846c81a316cc06889430c5a17fc3c889688c5b250c2f1848309021e445148969255e517c0fa89b113ba20d4214871f11be1dda068c5b3145a29bc2fb80e3257a1694a5880d1148a054c04d83e32c3e00b22d9c23f0f2229d42cc8a6e87d717ec52742118aca08441f5449d8b4224821f5ca4f0b3e16642d085b30bc617f4527849d0b4203741f5449d890612040fa958b093916ce6d883f701ba1584493891d08ea14e4ba1933a8ac324f406e85f70ac10fae1f596251209158607181530c59127622785b287d725f42cc8974847f28ac2cc8a2884230fac2fe85e30906120411f821129d60fdc20b87172c5e12743bb423f87d6292c11f85608c530ee40864561a8be) (ReplayFast.packedGroup 6 0x18e2218a0d083e54bc1c680632d31283641f934a940f14cc30e49b788821a1a45ec41d0bca17fc22089b70c32252445e82c2940b110420d86869403091c368916693fb0f0416f4557990e5bbc59f451988864d2a19dc2a70aad0b4e22c81f9086e0a9c06d832305a6155c19d820d004e015407d88030a3127ee0b6815b13eb03dc07d802c867711640fc8437054e036c191833b1d4527be92c87731921279e14d8d4c936f10744f389b72c9a1f940e68dbe93d70fdc94d49e7a48a10744db81d32c99278e4cc8b3c93bb1114b0740ff8b4a03fa4ebc17f30d5275621880db0aae5f9cc4c49cb889a5f7a4e4c42f064e5672493c9270c31162e259858a938b17f460249c3952a16ac5e349278bfe16ac49349bd954a16ac5fe49bb8856109458a48bd838a3bca073c43701cd1d1e45e88ba896f1d1c25b42d9877e0b621f8c44707e1003e2f9800e849719dc12549b78bca391a41cc3c71cf90dae1b5883893671664704440b88a2102a4d8c59d142522ae22088aa874311641d049a988365de24d2c42b1d3126762158dce932b0ee4c484991883a3aea4c6c4411bc1262e215988a93130f0c4ea4297887a0a5a4c1c441058525f60e08c3892eb1354a86496f81d206024b6cdfb11f125ae21f844308822f424a2c5e3128925a62d3987092cf4b046c248e1878223823eac14330d50ed60bf893a83671f54008416b83f211743aa860d2cde1db4199889702d6056441685170d4606cc1da49658bfe2fba4b1c5e330cd257e219878092bb10fc9a548e1883a5cb2418c7dd265d19b6138822c8beb2b741dc8ad28213106c47040b78c1e150420380b701f2042431744078bea183c20380d51b351996307866d0cca0354064866104e208aa332c60f0cda254c33282710cc220c24a9c43502d60832418c22f080620c46cd468b8d16211a4a8c5470e5209324a7c425276525362158206928b107c4a4493fa226443c37e91168b231d7c2c84781a4b21e02496c9012c29231e49690d88f0356cc3c0463d8dca18f2073d51701ce231a49cc9a51f1924de28b82dc926340748138287204124b68cb828723e5249e99c8d30924b1db452849218392432a48fc66b2ec924762e093dc92373efc98a850890cf500c43349198516465a489c60d2cdd243eaef987692170aa405c456b809a01242b5486790ce1bca483c6a13159232e7de91db051246622c5c5c30b8262b22bbc8cb0b1615da482d6eb120a0a2cb604905a1ba0a0c8784903aa66163247ec1c91ec90c8619082a7085e56e476341bd837a3d947c381d31f1d2376298885e91b71fc492a87e724b2223cb0d48d99f7a07347bb48d1abbe1632467ce1d2255200e0fe88029197162c7d644b7896e01d42c948c785ba567c462c2e30cee0b72460c275036650e245fc6e5180922f698a869d283650c245dd2cb0eba1a74bed85928c2f17942d28616917313ac26f8fd88f6f0d443db889a894b129428248b7885623c4c4488f6916b36149608df291670ccc3a5845907aa20bca9383772e764cf2458d3c5267922be2a0858d01064f4a455c443087a2faa451c6d5257122866fd889a913f5c6c7109726913b2fc45e997571631222e2c8858d034651f2443d7c3106f1d1c41b40e58942039429448839ab2341cbab8b7e9103053443a487daebe22422aec19f0c1e157243dc891113621243e344e390f6138c264893089c744b42718f8a90f7447489184d71f1121de0fe970e90d71aac36a4835906a034c0164869aa765754172486785560b8a430c76d054e240a42fc5ff2fe921760d981ab0059216647183b490af61349728da690ab110c4478deb11350a9617680ad0549214e2e19506876b0ccc1da46d58dae1b541264835906a00b2427c4431cdd21363ac875f06ed20e601396c48d6b1acc35a824c8537051c14d48378a820c7424e849f30ed20d628b949c9063171405c40cf819e2012417c1a51e4d16f620c85bc900b068c4024827878e169c4a44817a4b221cc6a648158e3e27a2086c3b90e3e0432407c533265d202e1318390900f15042f98dbc900b06640164801896a14123fed25114ad1fe61de8ec08fbb4c9452b47d7803e004c0bc47d3804a04bcaa247cd8a6e125c282427f84fe211a23ec54508f91f1e20f975f2c99163e448889b2ebe163a3e2c423040d1efe36595de8f7b1b9414f954d11bd1eee6b086af18b11ee62208c008f53126c29447a7afa634d23d1c4372b551e7e298852a8f3b0f8c991479ba52e21ca3cbc3211ced1e063f3924e8eff17fc600476796e22d941dd8b34854b0a9439e42cd858a0b3420a4761830603823adc137005919f62218441181d00d6220867c800b001401a4033800a00ca3a9c00511b509b6002826c8e9f00143cf4011800a00423a6c0050f511cfe00287968e7b001441c4713800a219a383c00511391c0e00288ce8def110421f8bcc8dd3172ca2c46e18286051468c450d8a1a14aa35ec14530d511e62f784788d7310a47a146b18bd6392a2dcd2592f7a16e49a94469883e10fc234884130ce1b4414f8e1b0b7316e44fa46a587960f1c61846998a620ae2346cca518b2091c689468b907a169c30e468787824a1233ec43d17cd146e28d87768cf70ae46a4467590220a62327c3331be911fe1e8847e86774a2c16e8de506760b2a326c3332ad918ceb0882790102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c38d8039027a0d1c41980ab01861f0c39f87070f3209ac37182f501da300a0a7c02d01ee5cba060c0c108320fbc2208bbf1756363c4bf86d12d2903060ef841908de210492c88730182392c1e28343057a317a060c41908de210492c887310464afc0608bbf1756363c6048a730da20afa060c41908de210492c8873107e49540a780c1195a4b646eb8221158205fc70889db19610306100841908de21040fa8a2f24b221cc41192bf107e49543a2845d05be038436885b502fe16e411182a10bbe030462f8ab113b6384463040c186a23d5401c80050181177e1ed83af04770fe46d8414f883211bc420925910e6329c53980e1029e2e4c32e8dd2829f1064237884103ea28bc92c887310464afc41f925505be29cc07086d10b6a2cdc2dc83511eaa088c1508039000a049c3e8814e83bf077cba58323056a4c6c20c846b108220fc40992af24b21f9c40e925526361064bea8a2f04765a649388db52dce1b34367871b029204f41a388330156030c3e187990e0e1cfc371826b05ea03b403389a317d108ee5ad8b231b422dcc5c9865d1329077e98d84192e9611ac42092590fce20fc92a881304762efc6458cad1b3617cc5608dd71696077c4f28cb084774c6c20c974b08d6210441192bf102608ec5d58d8f18121b4431382bf857e0d4459180bb027250a211dd31b10261b4431382df01c2177c0bf823b1a7a2dcc4ed8dd7105508ee0bf931b083211ac4208823257e08ec4ed8c5f17260d4406e8139041d08ee11d8d9d03be2aa46eb8d76880f11d42034343966e5e5c2374293abf60d0c14942bd9bae2ac2149d3a305790a361498fa523160a348ae4e778b7221022c2d633033a1612728c8b91ca139ce08794ca9ce3042ca6542939ce20a1c1498fb29ce347441428ff0917339c445c8a6c9ce3136427284e71fb939b6085811701dd399e89e8f9303a24122730d0452062072c7b24e539fce59dc2698fde9ca361547f24d8f9b1e2efa725cd15078e3542724c083036d391e5df8d8f17b9390e00a969c9c7b027c04c802c9c7704b49b94e39883a16ca0b9c01302e538be0d0819701ad38b604081ec9c570c9c8bf4361ac625404330422b8602170c2e0822d0456100407c866106c204da3a7c7cf0e9d389eb9981e493bb497c4ee4e2187b655b270ec33902ae570270ad7031229372e06c8dca9bcb116c32882291bca047a1e1c3c31cd9381e9d794d50231060614f818101d23a9c70397ea9c1b113c0c88735271e5f12704c5310235381e29896229bff0f6ca074df78652047a6f7cce304c6316a6f6ccf11a86098c6324deb8a8237326f2c1a701b1378e29c8efe9bc34774aba915e94c7298c8eb4dd39646008c5cb4dcf9c1e57dc2964dbd814614e408d4d9facca36f493685f91b3e338a6decb0d1b7a2a8c3009682873319241cc4dcb8a5214ac2508513005936f656785b31619222eb8d888a9b67180c6b84daf81d6338a6d0d78116e52aa65848aa915c503063e180c09b3f16cc6ba4d19878234626cecd151c2235c26cdd2d92672322a326c3d308b619322aec55d2c611dbe20483370edd365e1238c3e9b2730e40f24d8f848e2eaa6c3c323054e38c26c0c41f077216e4b4b496fa4da58cc2fc896e94970c8c1538a4a9afb491c78a4d49812e07b2698c24722d1346622192669a170f6c33481ec89fb13f40f742f3903a0bcc4194cf7878a204a525cf11149533661e290f899732eac1df8be8989f1174bd74c4d812e00b2623c45d261a549ca1b878c987305540b2802c985f05fcb614bfdb0ce329a11dcb23172e2d2c5b99783133108e611c823b10650cc6215842914fd0046198801095031b94244466d8c1e19b253eca7d078a2a025f3c5ed0ad92f86bd4980e97a710ac6d74b65ab7a2a22531ca6309712ace21a8eab02b20e0c10943958e6a0e521b3c3b9065a0d9a529cf030dca294a556c32325152aa60ef8ad694eb0ee45414a6f87720fc2536d22b247213847f34a65a5e24ef4bfc4a638e1e298a50dca1b1591298e35092e506312976285869b0a09286e3728b00909b1b945644359824e1d4a162c3b7301d02d621a876d08c6184416293eb2dba532c8088aab184e286c1ac80b5109a3d1a52dd3eb0ca2532c0d3838312a7254c330482d8bc65ef22dbc7451e8e3cec351833303f611743b6882c8b0f16842fe84490e6a161c2db8dc294ab10cc317483b8bfa1f943f387ed24a2224447596072ec6186a2c3cdf1030e161a399c44d309220ec39887330e25193e156802c8c5f0f5432742b3830e06145f040958ca2025407a82b30c5e09741fc80d507060c5cae04a538fee23dcbe2480b8bf63852162c43701b60b12370c43f1cdd051e3708b65028e2e42162d3eb29962aac12c820c857711144054253858a3d7a128c76d08663c5c154845d066607ecab2825304a20aec18b8f4710b236aa528c96b1cdd293e2d089489497117c5144a49907235e2522c46714c11c4e198871287e7119c3ca43518832091cba083f306a129060c281da90170f0c4054a3f8fce36d22c3c7350b0d10c6218959c8fbb17f42d087dd0c3128f6040931294770f6499141d98b42076251ad6d9111d28ce6f88cc0945b295c5aa4a2b864a11541538a2981fa5c5470c4a239be22db2510cdf11a4528761fd97149433113c4dc4a138bf635ca508c44b1371) (ReplayFast.packedGroup 6 0x115421683df08f62abc1938e4115751cce0be87330bfa290c52288b51a9929162f28a5712c214cc21588f10a6239f46a24a4388aa10b41ef847b064e290c2fe88b51946390462b4a43959610b422a83df08f60c9c22685e50856291452186e51ffe16842d582b91ac12b2e1ef842d08aa11ec193982d0e563ad44428660948b295c4b0853311e214c473e8c9a8e67354c2f28455085a0f7c23d832719521dcc47487b5107a5b9c6f9880b1cfd1b9e6c18cae8c1f16842cc8b06853316842cf82b915f104a6226829f084e17940f98dd11ffe6124140888f1122226c37387350da620cc3f38a2f0e6604a4102417d853205f465b40b38942127c059417d948a0a640be856116c105f614c8a450c1e250c9f594cb01ea0c040ca84630c225b742f2843f1a2617ec4868d9f23ee04e42cc853102fa3442563c0f901ea3c6c134817d0cc12916522860f05322b1c569843f0bc6107c5b092af0c8235fc7549332958f2914307829916c24abc06e893d0bee0f3c02b8743044e16e4138852d0bb25092522c299148a2b4c99b8847107a38146894a4585322b4c14c860f087e238448681451a212386308876d03f615047c085110e86089c37986a10b19183e14c84bd1a2d06b607c81ac8b17262c14b8c2285330a64522839388c618441c942998532162c30748118ee62cea307c09116a9162e14c858b148a204430788e1140d20463088c4710b22044503cdd119c1216642c8539158e281c5664ac78b422b1a470c8e111212b1e2d58cda8c1f183c2d085a719cd216642c8acd0572281e2cf8ac690b316842d582b919b5183e56585991599162e14c858b03621db430781fb0e86089c749885911c31f9c92296931591162eb1b88e10b16204644d884910212386470924502722b246d08dce91c31f9c42cc84110232b244708cc08b1737a46724299948a184423182990727532c9f596dd01ea30e4180809d30250a662c582990726107c2f192af087e204454685fb266e156499988410a62496454348118bc64abc99b8847107a202c5c5439385324abc54481fb0eda184411387431d260a642f192af087e4cdc70188470d9620f41388b891702169c50342998b6e10fc74c8299266e24344f4884702721c5c41e839310b2262c57d43939dda2bf41c98af2853310fc99b890d13d221144238139028a1c5c408883d1c0a35ac7768c591a6a1eec6b083cb04c6022c14c4e998bc618443b6843f03f61d0c1138e931d324cdc70188470d9620f41388af315f616945034e9983f61db430882270e863a4c2f1843f266e24347018847028a1b2c41e82711abe3a5e2d58a06816b296c05a458b8122162c752843f0bc6107c99b8841108e496441e8e991d2e00ac2fd986716913a662f18ea90c7e186c298851b1d322a1c5464ea58b1610fc2f1866530ce2d1274bce9730ce29fa74bc5a730ce2d1a2c5c43f0bca162c7548ea51d2d3aa62fd986719493a96395841d0bca10fc701890d08de4cd43658139108214c48fa87e730424c42750c53905713a662d085ab30ce327a6bfc5a71afd3a5e20e85e5087e3a5cb7e890d26661554c338abc9d2f179421f88b51b3e35fe2d098671955162e2f286110eda10fc0fd8743044e3a4c158858b30ce2aea2c5c43f028a2432158d867194509c611387430a7235fc3d48dab035e0364294849b04e2144ca4e82b10a56162c37947a98a7203e433080d90f513a4e7c0862d115e51f4a1248598bf62bf20d8c4632dea244c3aa81b110b13a465c5859917113a365118b8a9d170aa4a4e48a391460932744c72b02bb15140ae94589d0f17cc4f24a878bc616642cf8a8b0a362a1a115d2752c060354064822a86c30d840b28361033e02740f34e858b6632a273fc1391ae636846b74e7da4b2146a725cb4d1be22cfa6f0c5e330ce31ea6e9c23d12b9373e2d38cde988f0f546234da18e565c4a6cfc5e51d09311e3a28c469b3b330c3168cbe949f17ec21e841f0bc60f045274d9ba752013c02481189b1f10842258292829f038c49e8db102a60fe43d2814e955318349cf87430dda22bc00c488b8c1a4e7c3a182e7111527b6a699576846b17cc11a49a3874e387406c475b813a078c3ad48ed9bc2457c35694d52ae63efa32ed3af1b9d0d5e439871f029a0d5a060cd1518b6030419395f1064a338c5c68ca70bbf108c14f9281048e1b44acb45b9a80618dc47643ed87da5d322c2d42711190d0e0cb9790818303046a840e5892e039499d40c1818234521a0c441266e20fc4209255044613d411042bf88820a862f5986681cb14442949723001d030606082a1255e03941db83c5078e5d2c2c28ab081cb0304150832308e221043f3834101ca110c21f82be86831ac45c640e581820a843ca847110824964439883f06464fac739817f15fe52640ca94cb0cc203a41a08c9d0d96039416ccc5f19d20b6469e434196b62cdc16c8b72857f4b34567949919e10a8606082a1078a0f1c15f80fd2f125d2a15fc3c7057e1584567834115810afe15f8c712cf22d2a15fc3c7057e0d0621f93372e52210215fc2172f7e2b3ca4c8d9e8543030415082bd890e1e52150cce308d2329a149c29f0da20a4c1a089ed2ab10306060879483bf1b2ca6e40c181820c8ca2180c1255e1064237884124b21f9c41f881d056a5f545178b8d2d3249c46da96e70d9a)) (q (ReplayFast.packedGroup 6 0x354c0b58d2286bb16ecb50427f82b232da098c0a3026107ae2cf85e30a66145c30a8a3518cd06262d2851682b3056405a818903d609fc21683e10bc60e142fe8bc9089e37741938b550f021fc444897392d3e186c0bf80e90a6207a40f6811f1022025c065835c870b178c13f842d07c22f442ff945f16ba272419380df19921e0422387f11122088c30d80e90a62047a13fc3e1070a17fc2b2827f0a4a25542c58c6e84ff0f842ff85650a4a113c21585e312b620ec6da96e7017604e413f892924aa31ac447880e92b70f842ff85650b161492408c929014604e44eb81ec8b17113c21585ff0bc61b44940883b1bce237cb7380bb24aa04e413f452598e60cbc9408cdd11d238dc494438587c22ebc5e885fd065e1dcc5e388e928be24a43da8e3316250d862cc85a519b507ae3c8818994c202d40ac8525179233346ee8441083e17fc2f181c110220e140c489c7169e395c92182230b160d620c4c159016a14945e48ccd070a062422085ff07c2395c92182231e0605fc0748ce7297e05a4395888506c207aa0c4c159016a14945e48ccd070a377422085ff0382395c921822302fe06240c689db139e2d5c3a9858b8fce21046c443859bba20441c2858a9023110449d817f12b5162e2ff8b4f131636221c2cddd088217fc2f183850b1616647d043858e860e142d285471bba110420f85ff1cae490c0bf881110b3262c237481196a614e406f87ae870b0dfc22085ff0bc60b0c4a2817f07120e142c992cb23951ec672b8f028f5f58a442985930a5612cc36a4669888e17fc2f186190586594c448818d0fce12040548db48ccb0ccc21a81612c0619a47134525816a14945e4458b8b162d62292cccd0882178cc338c6c80a30f843a185930ed658a4429852b0a4a0144c2b4007800e1daa28bc5e30ee614ccad0435980ce0d641024361812e20d213fc3dd085a0884111817f01d207947138097013a1024a4e8c2682b332dc05a815915921e445e495f104fe16842d3836119ce21645ac43618b4e16ac1ef95f1085a145c1b0832712ce1e043f882ef1d7e36721b0c5a70b560f7c21683611b3a0ccc17792591bea204228bcb5d19d6227c66e43618b4e16ac75f87f119be1cac2f9899d2e362d4a13fc3df0bc617fc30c827f1122223c1ef842d08a20ccc317957716b909fe2ff85e30c322244c38842d04fe2d3c193878084ff178c2ff98710c32199463393cf1121056656480b502b209fc3d787b106c222f41f58b5c86c317fc28b843306c11ebe5e283eb17a109fe05a8159179209fc21987af0f6316842d585a70f6222f45ac896796a618b45ab47b199a2332c3168cce8f5f0d8445e86651276178c0bf898286c317fc5a885e30f6218bc9ab427f8bfe09fc3d78b510a2e16ac1b088588f5f22f422089631675145e2f187af12cd11d6317889086c318b4665427f8bfe0d8445e847504fe2d5a0acca61297610d40fc80b5287a387c0ac817d1792373c2ff8619111e224492a92590f6224ec44b8f3b02fe0204921851712cf1dcc63447b18bfe186444d884930e232f47748c1c8f0706443f74665962625c45a746478a6239f21b0cbc5158a333c1b085ff12cd11d64cc8b3a86c32b146348ccf14f22d42115c5e31c8905f62f08cde816b05f405a8475196e08ac3268361199a11543c89293064e2d546708c6d19825f446724565a8be2d5223ac17d016a32dc6668ac908aa10b41ef847b064e31b40488455085a0f7c23d832716aa17941e18a7919be1cac5658859140e290c44843c38fda23ac3b94393933a224205ac3c3016a345c1c984750aca02d423a8c7b0dca295c14f88f512de207c67a89a7185911d605a8d17072602d437a8475064e1b948824475abe2345c23a80e91d6a11345698b611a261b942f28c3488eb17f463d86e50c8d0bd604a847502b608a4b5b811a84d709ac17a43c38f220e4e05a817d19fd0bc63c88cfe84e3195c8684227941253547df40b585e20e4c05a412b825653447a341b19872604a05ac2f102fa1e4457482270f224fac0bf84630c225b740d880b50b6e06ec744827083631e449f5817f0cca06c43d8827196ee348c6a68c430856169c1e142278f222ba43c88227016a353c5bb8e0513de2242113c7910cca089c3d885b904e2351c3c188910c3a1efe2998d448f072ddc3f387828f6318443b681fb044e1d0c74947839be635323a7cc8314f23492399c9ab1b091b7e6da969901761efa197c53331190bc6399864d14c21e0c6c9817f08aa4a4c1938e0b045625545c785e31ae634e422285fb03e632a452c8c5d1ade1b44213829f04c64a0429f88df11ce23a4af98821103a21c4419881b0dbe0bc467c832f131e57b4057806b00761d3a3c1c44d0bfa364c0bf8455252619341938e0b045625546f487831b3e23cc47a87b1103e370462b8c3c9b27115494983dd295e03d407c810b1b25315e62b89a7194537a6115845525260c9c3268de90e6a2db461dcc851c8230ea61ecb6f190e390461e4de988aa4a4c1938e0b0456367e62c8d9f1c8232926bfc5991a99308e2cf86148e6705f43998d7f171e308c6bf8455085a0f7c23d83271b3f11345a28b311b171b9436884292be61dca6bfd5f1184702445bb4acd8b322a2a522c62d1701290e92c87e7085636d4b738779017604e43658d8a8e6705f43998b0115d2) (q (ReplayFast.packedGroup 6 0x153e3a985e30a9e1e0434586730b3e3a8457c96cd15b51e062f18aa514f62584298853305722a6a3a9ce1f0bc6153e2a789b30b32223c34592512d362a9234cc88f11224954abb87e704423c944998a91031e062c3a9454f8a9e2a7a345c44b0bf61864161888f03224944b4d8ae48917122c7bf42bb80a209fc403802b016a09fc02882bb0f220ccc1ef842d0aea178c405888f112237d4928868b0d325a6c592469986660f7caab8451085a07e4a8b956504fa18aa345c80b112249643ee877317810aee01580b504fe01441ef87910bc6202c4489259111e20a42d0842d0d1618f45f581870ee62f0477d8b251bea0cac15d8bac8d1716842f1863d1816360caf88b2489db1dcc5dd44ad887e257425694f28057014413f80b50d1613b45748781005607d421f85fb045616642f1841f266e395c4fb88411e4a088429887e724b228bc1ac8a86805710fc2fd8a7b0bc61a6420e933700561564420859f0a62496428d8a9a8f032ba470f86990456166457d4699887e17ec2f18a9f083e029a276c4ed0bc6228440544ed8b424abc2f18a1110162c6444888951b0610ac3f3925910ca2fc410282070ef21ddc09c80bb0d961c5cb9a8ba1091a125c5f6853301161abc276468b80a217ec13f80b5100a1e0434c843f083e11bc41f884124aa496434581f51e4a088421f841f08de211c41e89b310821f9c2f19867145e0d6453f46998bf615d43098a851532245c55b832f0aca623457386991aa91e062f18a110f0120164028807100a112c2fd8575106e258c70f88a292c7166411548a392c62af241bc613156e178c3b988e91c3e20f46aa8618900f178c5084805900a2a646e98a92900b178c3c0c80b1122226c92c8849266e1dcc5da46739522294c541454f95be5b34583405184fe0144003854f064e10b4af8879117160f7c6b98a570f0223c22a7c0b504fe01440038c010a9e329421683df0bca18b6213829f089607d494088df11ce23a4419881b0f6a0cac4c796cf0409153eaf88b8a88ef06245ca43d18242047c04b80d8800f0144003847704fe1e4440383d087bb2d341978b8687a31bd41ee81e50bc6112c2ff83d1064e037c46d94e3125a1b2c4ab822310be1fc429992592d322e021e8c3dd03ca178c22583d10a9e1b94b0595fd11e205fc3f38e331bb1153e2ff8ca91ade06244088d6487a32e3c42d8b4483cb54040b09603019203541c18805012e0792003c05108ee09fcaf887910dea178c1e8854f064e037c364862d0a8217cc33985ab07be151c3958837000e228a316c5ff134e10b41ef862c934f169c4e38a888c5b2e246b7878111e2582a2a7c5e30a9e15042f9862d0ce72a244d58bd311e118b622585ff0b56269c11093390c5a05fc3398d2c8a9f17fc2a78a8915f6271e45b89aa8a9f178c22585ff0b4e153c5c48d6f044210ac0e389bd907608124d3c5ab0fe2178c2a785410be62f4c522454f8fee23dc3f887e72c16269a1e8c5e30bfe1864447889124a20f442a7987113550f46216845106660f44abb8df5171d26ae52b8b00934f35bc5c78a791951153e501856516d911de028827f016a11dc2a74983889a277473a496fa5321dca418c533164a2c7c2fe883092b70274626447788ee201c3c886f5117e256c193910492b722fc4e28c05089a39d44789259163a22dcb4c86d11775236e4948539014604c409087e9875607b22a7c05104fe02d43c895f10bc60f7c020863d14ae258447892590ee6153c31683848a9f10b42a783270f0229ec2d38b1e80832a945928041137a169c3168c0a8083010460585f3133a27149ab40419be6051445a80410fd21fb42dd853110de23ac2ad87732d3212345e086cb2a0521b621588da8cf70a7cafa454f9526169c5dd450d823e568c091435d8bca178458f405180a209fc05a8c010896353c1ae850d07c22e2c20e890d08de04e441f92551e26490a286cb8b117a2bf21aece1f28be35ac4368afc82d7184c5768d550b5619ea028c27f016a05ac1ae85ff087e143440380510a9e11dc99b84bd13162e3a028c80713ee27a40438e570a621c5c365924302fe0142286c35d0c2614343ca454f897a35ba286c5ff087e18344b3895b01be143457d8021188e34ca286c5ff0a1a4cdc115898b0b4e2a22286c5ff03ea10fc2fb9337045627dc4f48087108214c42a786cb0a1a38a24adc5e30562619c55d886d8b4e08aa1aec35d100e0f8421f847717fe2c7420e890d08de12f44f4898b180a15542fc8c47174a24b47578be28f5f1dcc588468b94f64a04549435d86ba12f4602435d887e259c1ae8bff163a24340a28a9c86bb178c3d78433087e50f409c868b0a622a745ff841f266e021c2d388410d964ccc436835d310d1a2e54e8bff0d164cda3d7c43f30ce2ee20b5c0b504fe2fbc530844b0bfe151c3a1816b2a0211dc1f08807143e35345bb85650b4a351429c80a32c5603644ad928124e232442aa89d70f5d256e46f88e924aa1ed41108c2f2dcd05ae3be85ff12ce178c4ad843315d2353445a85a716ee05aca1e49678c1a1d0c4ed862d0a823684457858d25ba4bec4c9495b8bfe2ba46488d4d146e361242dc6d108522a02407c0df05c115962f2844b0bfe0b0cb29861900ce03ac44892590ac9162e15f83408acb4a042404525ad0a216a1c2c53317ed05ae5749871086a) (ReplayFast.packedGroup 6 0x23ec6ac482fad9a064428c82c28fa3178c4c041cf8082517c0e747cba4aa3c0c691466587a61992394c5992d9a321a28cccaf0b3232ca078cc930b32325205ec5e5088217fc9a5890d107e210492a87e72486088cc278067024e02fc05e815101e21f2c3e841cf839e14642b18bb88a33073c5a281cf0a32328c220842b0bfe2162343c42b0fce4964b5382048a33073c02095ef1921073e2b185190e520104af78bef0bc61a6402085fb18021a1c0e78be28edf14e411f40118bfe1864448888f03ea0b0cb298a2f1066019c008473187c21bb62a38743273e1bb437582f712a25cac3b547298a321c4e2f186e78bfe1a6651b86188a33158c34c8b1d0d32158c02086e70e2613b460588eb2bde212428c8bf08e27158c34c86e700821664af78713308a2fcc4c5867d26951c4e02095ef0ac61a1c4e2898b112a2fba373cbff00820f842cc85a5180204045fb469980821a6430995ef0f291a663c885e3130201041f08d4d0b3216946a281011a9d1a2e455846e8d0f1d2c41741018a8e1d0c9cf810105ed19ceb9c80332d3d197e6e889b3168d193e94b98508c1f50fc9f9869d0a1116062ff89c48ac7121c33945579c32066c0ca877b0b9a3c4407e845f013a0c042b1864e88eb5ccc0f7404180820cfc015868b076b1db423094c308660c8c1da8e5910c10ed621982a70646037c156860f05c623143b7802c87432a842cf8a9a815f07d430c888f24aa22442278fff1b865a7cb9c8a2f0d761a2439885810e7a438c05787ce86631a2492c92710e124964215969924e228bc419865f0d761c4a13bcf3b0f290106048804082d7113c2238ae4808301042f182770d322a740b58a85130229fa0b5cabb057e2ba2020c27700820cc40b583a116822d24177c4411cae610a0b5c5e30d321dfc45e88b502d6325464985a11c0a1cacc38889105de320a0b5c5e30ee662344748531107a202c0b5861886631a6413b80410efe178c4b18bbd176a2c447028d83149e22445dd8bb30e560bbe1ea8a42808309dc02085ff05de0cc41d08b41169a107c22086871cae490c1da8b3e87431dcc475884913322dda198c5ff0d3222f445a83311932259c6494331916a1dcc47487b52dce04e46d08d4c85df010413b82ef06620fac5a043318bc6113cc338b7685df17fc19f802b117a0f7445a81391b42155c649845906660f54c1c877280831a64177804112ce2c745dc877311d22ffc3da8a7885df1a642f1891684ef1e4413b8abb0d322a74580833f0056114c198877311be49641778add064a5c6213bc42d08ea09dc1d086e70e5232cc5a685a11c0a178cc3888910c5e3232394c72b0bc628645a483dd0272157c7768c891d2a327a373c5ff0bc61ca450c86e716991ca65a488b519550e8613b83a10bc61dcc474883d101635ca1d0c27708ea0e8447e844f0bfe0cfc01584530bc61dcc19784291372237c192971916e23a8469743a1867e00ac229832511fa113c2f189b90ee610a436888df05025c642d38d3a84ef11d42ff827707422d342f188b5195e1cac2f9971b0a822f4c6509356874317fc19f802b08a60f7c21683a106661ca417795772796496444787170e5636142f18b4708561dda1d0c3a10e565c6c6d081390bc60f7459f8e9516850f762f1842b13790e862f183a1168e25a459f43a18bfe22d464381831d7e1fbcafe87f10df661f213bc54708ea0cfc01588b307ba0e843a58729049a1dc413b43dd8bfe24cc395971b1b420f7409c85e50c761f943f392551122249a499c5ff0ee6237c4749255107a3afc6c28d3e916722cc47eca2505dd22ce2ff88b30e565c6c6d081390bc60cbc214883b040a2e02459c77308521b4446f828124aa169c75f8d3288eb10b434c85e3126622cc47e8bbd162211d440548fdb08a178c4b148b392660ccc1ef842d0d320cfc01580410bfa1ca447e93cb16221cac45a8bba8e531d2c19983df085a1ca4c0c930f116524ce34c85e3126661144b18bbd1766161c5e049638ee6623419788e90a6220f46c2880b180e2c8415c8bfa92671a642f18041122f17f448b8b11116a2eec39585f32e3615045e98bb711222496299861a922f17f447ec69911fa1cacb8d83853119010634c85e3008123f658e88b517fd228692b89988e9f2e54b668b6e8aaf17fc2ab8d851a9a22f45b78a05168d155e4478891113649543f388491d7e1d3c4cc85568e9f1d3c5b5489591564d2a156c2ad01ee144c06680b890cb14e471e8121024603ec06c47db8a724cea3b7c0fb0edd1dfe2fd877e84ef0ccc1928453085a29a413b8e590fb520de30f86ee900f1dcc5cd4631860609d43184805aea222423eec4970a72140a3c0c5fd14251d5e3b485088423134491a41af8b86572a0d4c0fd08be5bfc0d781a90422036415d4753b0324f2a34cc33f0056121c345c33f005619ce30997371b2a1e520e2c1c511f9193e32793028c77109c2f282048a4304842908118816715040fd85f3124a1444059460f86460a9c21996608a9f502418a412b810604aa15dc2ad29390a6631d86370ead00ae05a827f00a200ac15d879107be17ec2a78451066657c42f1860f0a9a1e0422586990bf6186c2988619085a0a64177862f15110a6614c8a908c1f178c339842d0c1e0bbc31e862f1599183e4998a910c1e1592339c5fb154a29ec54f88b72d35)))) (q (q (ReplayFast.packedGroup 6 0x33d2057c0af03ee08cc2338718846702bc0fb89431ad608cc0fb80af1a9a17ec24380b508461794a6580f527d60c0404e89430256337c2ac85310a66357c24d850484672e240fbc0af090e02d4bcf80af299603a424380b529321a645aa40af846602bc0fb83d7049f116c12741f7815e0d6411981f71a9a07cc66f963301d2328c4ae883f108220741ed89a8833f49b42e685c1033a194433180d9013a4f5429340af83ee08cc1ac819f015e0d621b3c09d047d067e1b38d4d016a35bc0cf83b91a65067eb178401033e58c42f288750272584c24181e686cf02d46a681f3095a35e469d8cab06ce339a256cd6f1a66124e6f892470b790d660fb8b88846707dc0088e810aae386407e8f110f0205fc0cd819506b2179411983251a22048408c85310176186c96087c4846700442f2878101b2046c298861b111e226c928884909261074c1982331a39124e6ac84ad1a4908ce2de82331a7d0d665b18b9516de2e44196977707762cca0fbc1f7016a5e7c1ac4483813a19821acc3591c1607dc05a865f16b22d742cc8e0086b307dc1ac8b8b2c6e124a1e8c71f2df90d660fb80111366223c448889b24a21f9c42483592c6603a428c43598aea0d64511888312ba2d720fbc64b03ee38640ca819b1d023c4407e85570f02178400880d91b7a046c298861b07a222448fb87e7088610f4bab8cfc83ef00440fb8e19032a066c7408f1101fa155c2f087810022036408d85310906186a394c01116c11c663c88d4c8da700446894361829a18b20fbc45503f6155c3bd8e1901fa0c942e7819b032a04642cd892e815f02bc1b081f6849f06740f6956d013a0ce433141f79ade382c3c0824f2c6603a473488f5103e07dc651424f9ade382c3c0824e86c302bc32580b51c1605341b087810f3639a21b0c3610b3235ca1b0c2490a7e35ca127ce6911ea207c62b8d32815f192c05a8e0b08aa02bc30894cb27d65b7407a8301013a337c369876f06c102be3258cdf0c9602d40a68e0b19ca02bc1eb819d049e397c1b0424f99c2093c05a40af8f021b4c2cc8cc50f5602bc43946d3829a093c6704699968a21cc46f881d16da111433d8b308cbf192c5c78a5711e2496432f8773168d197e5c78a5711e2496443980b48c97155c70c80fd064a066c0ca864981b20462317cd5d0c5b1664127430d8c920c3228ccb8f145a23d440f8b5503ee2d12249cb77016a1064c2c8b8f145a23e4424846b078a0ee459543d18f02124c1e8888f0c2a4cbcc1e43d1a4a20f42256cdf11a9d124e0088d07189634ac6a58c99065a0534210824707761edc997448396ee223c44d925110920d6420d8483088611ac511876689072ce45ba8b69087a3c5223fc5ab0b3e2bb21e8ca211a9d0d667258b48839f17ec0c440a182ca02840f74129855a2192057c44929d9029e15683d101f60364af4802c8023178c008833f039e014405a8159014e02bc094859908fe0cfc0e780510252167c0578159014e004405a804102d21cac1ac8eed17d911fe5f88359887e619a094c0af067e073c0ac80a7002201442fd80b50c32226c424895d17dd02be0538011067e073c02880b502b201043c88955015e166460584ed0da21b9422684290925029e008833f039e01442fd80b502b201040948791176a107c0538bbb02d21cac2ac85331dda2eda053c011067e073c05a81290f222ed420f8159087e01442fd80a68253004419f81cf016a2f04008833f039e014405a8159008225545dd80f18b3218f2008c04128be0042057c5fb0d3100462f1833f039e0564225804100a203c400885190b3202bc4aa986716f102be19f81cf00a216640ac80410bf610ac22581c110c24a02008c79101e20cfc0e78159089601442fd8041038211fc094837f0022167c2cc80af08522ddcc4784ad1c065bf42988b9509062e1a057c33f039e01442cc815900820704215862d008225546a640118bf6186444d884912ba00445bf842905021b4c05740118bf6186444892590fce223c22582c30316594c075829f085625341ac80bf24e21c640084129867e073c028815901e211fc09485990082070447d842b12aa2164316c95d25122252094c44b0bf60b0c30c8191113621244ae8d2b02522daa23fc0f1067e073c028862d0c5e167c2cc842d067e01041998411039e0564225847f172a362c599447f867e010421683330822073c0ac844b07c201442fd847f102235a2317c33f02b2112c02083e1058605fc53b864b1a92435a316c33f039e014428c859901e201041f0815912aa10b4316874e8a330cfc0e780510bf618644488a2501e30cfc0e781590896010402885fb0aea1ca428c893b02fe0b0c1109255107e1e4498480f08a331ca428c8a6081e32554078451986660cfc02083e1039e01442ba842d082218bc32f89b30a3211fc5a3462f88a210b4199888f112255dc3178b4c8e531ca419f81cf02b2112c02880410f2220bc4aa85990aea03c43d88c86905f112c2fd82c30c32064444d8dfb19051ca619f81cf00a205640208955089615d4394882f118923ee19f81cf00a201044aa874e90b3216469247298aea1ca428c48c58c7a32321acc42b06b1218646f88e924aa1ed443048b38a662e0244ac5e3088217fc50683591b7d21861108359a4aa07d4111823906b1073e0208955039d216622396cd0322) (q (ReplayFast.packedGroup 6 0x73e03395f1039d06063728180894b0cb421088730e3e237c4728833104a0a7c07f8b26839f1c4c0338791039e1ec403383e30bc602bc0089845094a1e6c49480a3027207b40cb817b009e1dcc46f88e924a220f42ad86150c5a14c460581231cd20c945e5455b981e04c47348325179912960578786839f019c1f185e3015e00445ed8bd9039e14fc3b989290a72028c46f88e5027207b4438886f0ab605fc24684a519f11ec603380af00221dbc0e7879b0f221e1a3cdcb1b2f3e2fe23c3d8450a2d073e5ed8bd9039e2f523b7c3e31252028cbf781ed025a06fa3a7c6e513051c662fd85ff17e516ee22796530afe393a07fc421048e03fa28cd76911bd06262fe818886a70f141a84249933e26ca0c4c443129103fe1dd835280cf019c6eb82490bc602bc4b280dd0022353407f8cff10e623a441e86190b4a14646a240ff8492019c6eb8d4d015e25946d883fb127a054c07180dd13ea36f438c8d450a6203fc0c4424980ce36c41fd8417127a054c07180dd049217fc22085e30b7603a4a2882228b771c6429893348493019c6d883f707f2375c05780110bc609245d88bbb0e3e21cc31488e9176620f4b4589b31779092605780671bae178c6d883fb127a054c09c80e301ba09240088bff17ae1c7c2ee96fc849302bc4fa8dbd0e3214c41248bf68a330ca4098424980221dcc474883d0a32169499785bb04922f5a38cd49d189a046a325c8bf1791146611e8ba684673564bcf8d0682a3113c2258cd480cf1c640a882330c96179403380e9002233fcbcf8d4d0ece217c3a784470896320c28c8c688ecf14c415c87be8e9f08cc05789653119146607b80fb134609a428c472984fe5d5c667471982a208cc05789650c96179403380e9002233fcbcf87190a621efc15c8d4c8e33623442f844f1931054611981508d3304b40bd464b84662dda11ec6af12dd08ce1198067047a17fc074844104461fc492a883f0c9600443e38c7a8c9711042ff80e91142088a2aec1971c39150e5ef8a5704fd08f60578bb9047a0044057864b17ad08ce033855d01d217fc220822324aa20fc008854316c106ce4ce8840817b2f5c60085bd10ae2f8a033c067192202f40338233036617fc34c46738bfe179430c863d0ce51a66750832f1a8912d601c813d096a237a28cc2ad0e8a14bc04e84a10a320d62339c88f24aa5ce444887e70bca109c31d984f017e049c25ad25503ea0fa622782390ce506ce0338b7682a302bc5f740bd815e2fbc033c0bd02a2019c11983e90d321ca438c874f193632940518539092e14143b685410c1a5c9c0d984b502ae120e0ff84828e9f14cc5074729883a17fc7428c6c8d33054415f83e88aaf10744c6857f1c2902f60a882330aae070417480bd0d32196c2f285ff0a6621ec30d47198b3e1a667508c9a8cc714cc64d40bd8bca11042ff854d017a2664507890d107e210429885330272052409e92550fce490c111981f017600ccbb08a308aaf05441f4c7d1168906ce05184970a725c9c28284b504d105460a881b30bca02bc5dc80af0bba619a161cbc90b6630120d9c0af16222c4c4ae85571081054611980af0aba197c0a881b305860fa430ec54111150fa63bf832e858702bc7508bf68367110c0578c0482a31794c334067846618742f1854d0bfe186444d884911221f9c22082c307d207044cc806708324eb2033c0670022278c4d69245303e00e40938151015206ca30ec233015e18741c28ea10ab9187630e8a370cbf02bc5dc42338466197c6a645b1a4aa49442d897388cbf08cc5bb80110cbb5e7c67f465b802231ea1aac3c506a9150e4bf8b308467150c119865b0cba5e7c651465d8a8608cc32d865d083a179422085ff133220fc4208a0f121a49543f38531029204f49218223040e02ec6fb82e9148e00ca32ec441029a243232dc011057e31ea119cb450a862e2439482331331192e4bf8ba48bbb10fc5e44543815e150c2ae856faf3e2ffa2aec0af1639155e92c87ae8a8700445eb4189802234040c48c768a5f0f6c9eb8459068600b228cd55300b512b63ac82e71e8d1216aef92d2890717cc2ee851304690f5e2f2852e86bf150c1af92d286b3059c250856e833b4faca6580f506020274243865b06b102be0ce93eb299603d4180809d090e02bc32d801106b34fac0ca84630c225b74a4c94cb0eda07ec3c8836908720c34b71424f8b3e145a0f5cf1107b6093a0cec3d7015e0d640ce81eb1ae611343d58e7511e2289465243d7815e07ac0ce835919c107ae1eb8539090506760f584ad002202bc1ac80b5033a10942b08519090a02bc008819d18751216057856100220d640ce80b5084a12b40f5851903e617ec2f1832d1be223c492c89cb24e21de438b86cb1bc612142cf8507182e0eec3c34485890a326a28cc5fb0aea178c74688f111ee496441e87790eee1b2c38b8de311661dcc6118b4283d702bc2b0801106b2067405a8425095a2d5451985fb0bc623c492c92710ef21c5c3658de30da207ac63544ad802202bc0ce8d39015e12b41ac80b50a3232a4222832d03e6109473d45198ac22e3a256c0af06b233920cec5f324da58cc328819d0b9a03d44d18e1d0cba00b4134809d2f65120eb17963108022b1a1ebc5410ab90d663bd8e19055a172c0cd8195046908ce4ac8840815f158405741f7887a) (ReplayFast.packedGroup 6 0xcfc0fd80870bca016c25f843f090a186c2fd8517af3e35aa25fc5e5097e224424287e7087a5d5c66144bf8c3617ec67042c38b02021c20e82c2897b35fc6a744b592be5762242c42311225e6444d44838dca3332222c30112f10cee4ec866919e5059e2fe85e5149903c6b568118810f021c01980f1064e37741f1859708060cea078c033010e03c419f83e3085e0c9cadd879102ce11142f18425171e1b9424486cb01be538a222c3270bc62c944dd80df14ae538cacc88f082cf059c5aa40f182ce09fc0198087040a10bc19383e30f2211ec200844516be2dd402884110bc603c45b74445810e059c13f844502ce00cc043842f064e0f8c3c8847b0806037c09882e30d9622cc2ff827f0bc6120c3c1805089073a9c5b444458066019c2178327162a4a4c3c880df080204c420888311635059e019879d010f00cc9578b77010e059c2f18483088a14c4220841916aa22cc99b96fd10821c7c92c851b1711120e0198323088217fc06f84450a6222cc0518e571d59111620c988e86b314c428d4167810e0d641af8b1d29964fac231949901ea0654180809d01f200cc06b81fb067e016c0b3435f888a2d521acc03314962c72043cb6106b20d7c003844113ee14c445985e3010e5bf411586cb0e2e3bfc7484445897a2e3a1afc033076a29821acc03300ce2c720d1c76d0c1a15044ed819903460b2e241823482cf00cc95780671496111202dc16709420d6402d848506be0b2a222cb5517125f4c5b644278bd61a1a210c5f31b950d5e21183568703179c25f42d39b0e0b4a19dc32713a90b36222867a849f009c16641518882054211ecddd0cc9001e2ba800684133c443264205885e38aa0e7c5ff1b650566191833a81a709fc65d404f856a013a015c33f0055014619f8050818f034c74540c5867e0562057c1fd0fa5000e06380030189019e52580b48067019c1f18033015e17fc102804f1d421794008865b039e2244331861a815f02bc0278bb8839f17cc3f3925917a6073c4d24205809e019c0198d991689055e3b985170ce5013e0338033009e028c1f181ed1252055c29c849701ca141404180d8839f383c36f414b8d5e4aa2027c4b5009e00440a585e5084e08240e78c2b040a3152104c011038200cc2a6804f029608f412780672f82091c1f190d30776229c1928381089e0824085811701de215c4a38cbe870307d46c78cdc849f109c2f285ff1a1e1dcc2278860847b073c027414b80ce00cc6cc8b81166214cc11e404f896a019c0198d99015e00441f1835d049e028c1c0892903da055c2a1855b0842013c2fe814b2d9628f49d8455b9d422c522a1c32513ea048429889c53119093e1278543114e0c9402785fd065e2c6c7208bc68a87612c1978ba2849f2f7c5ea85fd065d06062fd824e8137026c930802c82972e743688180809f2c945e885df175900ce019804f194504febcf8b4c80671854027854300665e7c5a2403380222cf400889ad00ce00cc3c88c80806717fc45b886d085617841ee8e6910765a7cb9c813f029600cc6da43ff88460ffa2a1c04f0cbd1306a318592896b1e4403343ff8bc2053423b43c3a00a47ea1aed57929aa07ba10fc7e903dd013e03395f1009d08262ff81ef03da04e40bf93ff0c75013e02782090a86019c1f187910bc62e2410f892902720f0c31d421f8842073c6b482058da21dcc1ee885b096a379a0e7c5ff065d013e0e78209040a150c033801107c61e44252821f1252397c09c817f033205ec027979f014617841ae877310b6237c92a8a1701d204641928b5486bb2dd42608b38843f1694bcf8b80841302bc5ff80af00ce08143c8835d0a8612940e785a50f36028c1f1892900221e1c0cc817b0dce0054104814d03e6087c1928864843f0d74210874f173e2e7425f844905250826057835d040a150c0e78067163e16941f184a5163624a458b8139097e0eec58742058412150c21081cf00ce02bc0088e912f3e178c2ff8205043e0cbc6b3421f8b3e357a102c0a30bfe0f8c3b7892903da04e40bf819702f6013c10287e50fce4954448821f0c3603a4704420980ce1e440578543039e1dcc47487b511be494403383e3002208246038c0b0b3e5a6c6f8879b17962f94051892908a60c94b0281ed2fde39641ff81970b3604c2104d8450b6216942cc82090f3602ec2ad45b19642166458f454380ce02bc0088bd716c20f8c2ff8773065e23a43da863b027224a468445178b62237a0e7c0670f22073a23bc5ff100a18620e7c0672be2073c23b84a59bfe369cc2680a325c911de28b81f50a86073c03383e308ee113c3d6892d0f6219cc59984a516551ec600887b08f5b17fc2f1806708a60c94b0283fb2f46376a23bc5170bfe150c03383e30bc611dc19287ad0c3221f488847b1848e600caba90da8f5b07d45ae8b9516ea112c25244778a2e17fc2a1806707c6178c00888db0c32444474188912ebe11da28bc5430842178c0e78067015e145c48086e70e9e201c5cf87bd17391d3e3a787ad1c822f0a3d6c1f3048e10841dd87ad06ae2f2a3a7cb130e9e2c5a28bc3e30bc6114c192960511b60fe43cd968b0dce17f428b46e7964a302c5f58bad029a13022a1c06707c6178c3738067015e00445ef87730bfa237c28b925117aa150c19288da8f0f0f8c0f6471387c6581230ad5f100cd))) (q (ReplayFast.packedGroup 6 0x2634004884702fe1b2c41e96290f3e186a019c04f037600cc30886410ef64abc2a6843f102a228a019c04f0066097400c8afc84bb013c0dd8a9d0bc611041e88afa8067178c06e81bb067e00cc12e815901ca150c22098670bf6013c0dd8ab90b3e2a9c1e2894482b3037421b8dfd02b256d4556425d8376106495785430a9a07d42208559052611a2019c2490bee013c0dd8a9f0fd600ca119c5e3078e60c440540338066384422088a2837706ec0ec80198e8618340fc876d0a823e042c685110a2622bc00c825d0d426014a1e41d98f22279c11941bb8bee037402781f9067e1e4430981d90c22118c320877b27d6532cb6e92af1aaa24f4095812d272e06ec985804900aa03141cc85b90a961ea4c4396411ce61bcc1e1965109c6323a0ecc5630f2215946a78791009e2ba421285e31016224444992590fc61ddc38b87730f222ed460a83c903b212fc09c808b1dda323a2b2c7911a9e1e4406e8425086e08cc2f1880b112249643bc86cb155a2fbc5088ccc8ac71e4402786131aaa178c38c8619102e22422adc0e91e4111f65b68b8b0c1a5eaa19ec7db0a265c9c24b847d1c7a200412e40b383f618343b68f8101663f3c96981390e2e0cf215cca8d05722bda072c53901c915660198aba8a9b00cc564454380662a7225fc5a1148112f62fd85fd161512d63f387c4893f01d40db4485a75e55e4107443b88aa557a1a4d0db06924112213c26322a10d9e25d957100fe08a217ad435097601fc08c42d7990630dc1238cf282cf0f1c21f8944815b013c05680b50ac62b4a056c04f00a2059c320893d027202b2161c04f15f5059e0b380510303013c3c88ae882cf0144243804f02ce0d845444167809e2bec21285e30bf6013c5648167266e14c429981811081014602895f114c1060692c851b15e50146161833f009e0b5c1b082f501fa1dec70c85cb0b8208cc19280871b360d9c0288abb084e2b72028c5e3009e2c1c561818100a1109eb6d877280a33734b9287171572193c0284367810e013c14a833b0a722af40c08af48677021c192877b0b9a170470c82ad0ca256740d3831707f603642508e63254e14b217ac2c305ae07cc21285e3009e2ba45808ac9135623c492c87730ef22aec365842f064e272406f82e315ba0a749c842d7809e2a22161c04f07d62c0214ac0fd064a379212acdb107ee24f406e82f48467013c5744231809e2b220cfc01115a5063620c85b282cf10642ac410f809e2a72062c611189d02b63168afa810f2724515405195b637c457c404f8066021c0028327085e0f8c23d8401080610ec06f82dd05c6013c2ff80512ee202b4298811f01d2088c6fa87f0815b00cc0028327085e1e4438983e308f6100c06f82dd05c60144bb880c5040a3d74043804f0876179442f86f512ad0146043804f00660014193842f07c611ec20180df05c610ec2f28521024603a446e404f80660014193842f07c611ec20180df05c61b2c21d87910e2656ec043969911be49443258e751809001e0f481ed012e09a2002c10f0066001c1918005010e014406f804f014614e408e80e9015a0ed432e8d4c815b354c2ff969f10da3532027c033000e0c8c156810f000a01442ff80870bca013c3df861b11221f9c92c8167076a3514a6d929b24e254ec1fc82d70e2e1b7c157819f015a185c213833a815b17fc2f2861b1122496493887e72dce10ac44781f3144e34046928347088e1fbc0c6883310be02b4240419f87b61d14297871504aa0a520b3c5ff0bca186c44881672b1a08ca0b3c2a70bfe179430d816713d6224202cc0df00b1001e087800500a217fc04385e5033e18646a684bd2f3e001c32e419f885607cc44788910fce496439496e724e2112c6a6855504721592087c03301be016402885f3000a021c2f282311aa6067c447810f05861f2a0cfc00500a217fc04385e5033d0b0e3a283db0be622443f3925917a649c42e586df0e2e313c24f888d0ed508c630995b0833f1d9c30d410f912226746a740bd8906581a002c0510882021c20e85ff0bca07cc027890d08de20fc42092550fce490c111981f007202a400280c280cf14c415c96ae800b1f0c517800480a300cc05e832300ce2fbc01980df010e1074161854d1792043c21f8385121a11bc2ad8139108e2f5c118883d00a226cc5ff410f810e17942ee91f680cf00cc06f80bd064607ec033833f06ce043c53094cb27d6118c73880f50a860c02087c3db08b658cc710810f0672067a02cc0a30a72125c00787db0a522974391805886cf02f40198067067e07ec06f832314c2532c9f5894308c6526444c8e731ce203d407c844500b60d9c0438033064626bc24296af087e24340a685331abd121621185e5097e24e421f898526690a5e3728d52817b00cc2428a4b17de00cc2428a4b010e02f45ff979f17ae10ccad6929b17c60a5c5d240bd8066021c52585e51d420e1425a88411122186c2fd8581076a02f225ac5f301be1f9c92c929b29b62f4c16b8f570dbd0a5e4208296890b29842428bef010e12d42a6c5fb0efe01440d1856f17ad12d60198087083a2f2421f854d070a156c5eb83e10969156ebcf8ea117fd153620e85e50ab1121601981fb00ce532c9f5894308c6526419f80f501f2065418080d7013a12142a1c05b1a9a5e7c0434485813a048c298803300ce) (q (ReplayFast.packedGroup 6 0x4740b3810f0bfa295c47888f724b220f42f1861b0a6222cc212851a82cf001437a80b30382011400180b5067e05dc11581430dca412a08ed5f1012502ce00180b5084a178c02280b3009e04742fe8a57151223c447b87e724b220f43e298610eee1de430d80bb027216fa08ec04f008a000c05a8a5711e249644398afa816757c4022804f016503ae20382548167295c4b68ae8808b02cc0228003016a062c14d800503820cfc6b785f301d600240a194ab0e2e067c6f5843a81d7000c05a818b008a00147688b8e8167011400180b50316178c00280eb087e39341af4045abe201142f180050316000c05a80eb0dc2211c41e880b080e35ca022c003016a062c14d802b800a35ba001c005009e000c015827f17a22a542fe811d16261794a7887e71122361430c8bcb1d42270a015c003009e00ac5eb811d016601142268003000a192c73a88f11d922c7208ec003009e00ac5eb80b3008a17f40018005023a57c45f7411d88320f1c3259720821f53c43fe87e48167000c08740458166000e001827f023a113c2f18425046226e40b38045028611dc67085ab113e335a0b3c23104fe0a6c66f4045808a000c5aa404580060474022816704fe17fc00295f102fa06340d681bb083229441e388472e4220f40028e970a0d06eeaf88ccc831b57c413f800519a210641e387ab2e4105f613f8e111999059e0be8b55089e337c2ff95f104fe076466640458462000e2ff81f5009e00ac22585e3023a059c2158003143208cc0228d13113e34242d584771ffe1864c3898492ca604ec447889105da0cc2022c11d02ce000c2ff82330bc622f4215844b03ea53c40a187e530d611dc92a9251030616acb4f96071d4234b417680451a89000e027802b009e2b4cbcf8afb0be610ac2f18005135623c44b080031076496429889e50402178c02789610a660ae20b3c5e3023a06ec50c804f0056059c124818d16c2344c0d681f6831b04740dd81670492178c212818d14ae2584459864711e106362f18a190bfe013c01595f1031a06b41f587bf12c106360c68d4e82cf178c0b34249971257c41f58d4c837717fc027802b151257c40dd8ae8823b178c2ff804f0056001408e842b031622d412494f102861f9c3f68477112223ac2d5861b1aca0d646b7411d800a04745c74249800a345a119c04f00561794119824902ce3442124d4f10fca4944b05423394ae2b4c57d96f12ead08ae2f18167171107de6848a570b5614ccc32418d831a344a0ecc419104d06ee0c68ad282cf169c31e411dabe2013c015800502ce0474075818b1a2e00145288847107a067c0d68e971ac906b606e85390679067e0028d72823b013c0158005023a062c68b85ff000a2944423883d1b0a35ba0c5c04f030300145804167800a047468b804f000a3844580411dabe203ae0028d52818f155c888404587b20112059c0051809024e0028a60808b11444f64033800a3392004c005171d000e2f18a190492109422585ff03ea39a4372885b12c218f447888f311ee4944afe84890a6615fc2be857924b228bc0c7818b0b761b3c36686ff10421ddc075850f0f9e1c6c24087c10f921d34428873d0006123c34a82eb04ce1e840498347068a0112002c0090f22001402040098166002408e803303ee3782019c033016600240b385e3023a013c0cf80c701fa5bd4369880b112249643b98c7a818f178c5eb844130ce031a08ec033055a0024059846101be0c8c153818101fa36ac0d685310a6604746848e3d034e5c520d6c00908c203f46d58055054e0c8c18a808126063b1436d80fd06465bd41cf80291dd20f2c422884723b21ecc41e85390e0a371c3dd4181809e00240b380b315a62f5c45e8b6082cf00cc0048167090e2f5a0b3c009255e02cc2208de0818f2ad445e8b3c8167002417840338012013c01580b517ae00cc004827f009e00ac02a88bd00122d8400485e3045628442d38d130032344202ac04f15a500ce0048791009e00ac67f400980aa00240c08032801300cc3c8833f00aa53c4063829b1a9a17cc3f688eb2d321b2c157814329561c5c76881c1001202cc6a78deb110d031e01980551da21e4406389e711c2353a063c1d9016700cc02a94f10fce224476885e50f2225946a7861b113e1efa02ac167055a031c1198009035a01545c58033078e15040594055818e059c0d684ad046600cc1e385e305be03f4004880b149e224492c882d0d962d1402a8b6c835b00cc14d80091711059e0048033018e0a6c5c488e1171608cc01980090bf616840b38b54818f031c0048b1c818f0024119841900660f1c14d8b890bfe38444db898d02fe11f202ac0c71b56037c0d681a7062e10842508e732e6a015417041b38be637320c0c5e5259d00ce0198487037500ce0c0825d037602b4019979f15f617cc564933703662bf212ec791000908ce3c8800916ed06ee0278a9d0bc606042ff80332f3e21ec30d853302b3013c57d8ea115e500ce0278a89001306ec2f180330536002430886410ef64abc66f843f056100260dd8033078e037419f800900321dfc119825d02b203946b085ab0f72251212ec77f078e178c06e84190dee39bc4a288410b5649643bb8717001e3582119c1bb046600ca004c033053606ec1198bff00660a6c0dd85f701ba35ac3a183c70bc610642ff84412c9a) (ReplayFast.packedGroup 6 0x25ac06f89df0d965a6447588491e2a3172056c20d0c1602b45dc80df13be1b2c5eb82192d3102b630096cd014e31ec60c83c5018e0f6c64240a7883a16cc2f7853b0c4a173406f81d913be5d3c365822901660a9c19180a705ba04c417a8017003e0fdcaea9253015a4fcc34e81568167110c05983c5193908a606f89df0a7617bc31285cd03b232dc19180a70262005caea80ad19e9086622188eb10923c545d240b3883a16cc61040ad86460f6c22c855d24a602b413a8015016503462f5814d0a7e0342063c601018d08363058b8b163a2d841068b8f072a2d1429d85ef0c4a173406f81d90646277c0538131002e57542ae8b6c841b2e3c301844116aa2cc46be8e68816702741b440ad86460a9c4fa80ad01ae02cc01641f78526189a0ecc5ef142906ee2f48880835b000c63f8873195906a600197cb1a29067e00186c718a506360018c7f102632b20c5ce511172062c53684dd2459062e27498268303000c64b97d91a0905f60018e4682cf000c6b14159ab72538a067c7a3086e11cc10680cf10a5034638f80d082af1bc445241418bce619a08ec43d021f1c7c70d40b58e8225ca059c45901720c5418d86c51b1902b622c827528461e92033c003084a322c6568cb50e3e179c0334093a9f25dec1c84067adb61dda02ac0031a2901460018d6c809f000c653404580061e446a84041800634da019c0031805004600180108057000c67140119b2e322a004c0031ae900166a88003800a004402080030f2e024a002c00300aa014404382db00121b4c019802b0bfa10ac00480550006014416d804f0e660014022858705021b2c368818d18fa0cec63a404f809e02b456a405180560fac028405580122f5c02a802b00ce00cc00182f9006617f445a842b0bca07cc004800305d20f7441d8139028204ec6da81890176223c46f86190c361dcc2d5853118fa5d8463c4067801201545eb8033001222f467f405580120152028c00919fd00ce08e800916c100ae0028d17001300242f280330006001402885a10b5653c40a187e72956224438b802b0be63a846b085410ada15a402b81a90b02186c1c283dd000a3592015c051001200ccbcf94f100ce00ac6dd87ed11d65a6436581430006353416d818d07ba13b2033c5a10a2d0146004979f0bca013c01980510be63a84033854117a622440ac81810bfa2492033c04f0006001425e80670166167c299832f04320f5c55f86cb031a11fa059c04f00ce000c57b804507420fac0ab8ae705f22ae2033c00530b50146004979f0585002601980670b56169c2d0811d00a200245c084250bc604740018539092e146c46f88eb1092213c0dd971b01662ddc393872308a60c9416d840f2f462c72059c4b330c5014608e8b88808b16840564033800600cc02280b50bfa02cc0f985e50846186444788910fce53c4087832500a211241968fff10661b6c14e8e6303b101460278005152e014416d8ae0821f17f42f2861911221f9cbab94f124b2013c00281ad2ebe014477b8aeb1d0e2bb2059c0b50bfa0114019811d000602cc0c5810f0b0e06ec16d819e8167178c0278033016a01140fb85fd0892059c1de822b0006117c2c3822901fa5bfc08e84250c32224405992590be615040be8776845704744a28b18845304744a28b7a82cf04740b38a8483ef17f408e8b6b0886059e0b38944837704745c540b58006001400485e5016a53c43f388910c3217e43bd8580816b01140278003000a2a9402882db1615011601980450bc606ec05a81bb089e17fc027811d00062a0c2f186191ffe594c212888f10aa1b6c074838d150a0a74ac441bb8bfe07d400182e90bca108c23b8619029204f44478891031212d205ac11d30e22db2022c5ff0066013c08e8005016a179421183ff08ee18640a18891160e01142f9899d161502d60028a9112e22dd2019c04f00060ba400280330bfa02d40f985e50846186444788910fce53c43e298612eae052409e81890376076402882db06762c0a0ecc00305021b2c0c685428377000c17481f30bca108c44788910fce1f14c308149027a0624a78804f000a06b402889ff0b1e2bb20d6c58f1531062692a83e8816b00cc0018459009e047405a832503120f640d680fd0452021c7038d9b069106b62fe811d0006067e2f1842505021864365889124b21ebc0c6c0df1d8d062e027811d0006001453d805105b62a320c4c003016a0c9401985fd07b25da4447863e816b00cc02780b480cf013c0c440338006001400485e5084600cc0c685f30bca013c0018005008a2c2c4ff858107261862022c5e5009e000c0028dd1015a224455287e724b221ec3e2969925022bc405d86cb1d8e2b0a019c009084617940278003000a019c0c58143129611dc2988045052a27fc5248032831b53c40a187e708ee224430c818d13fe30120c6c0050f01062e0278005160e2c2c1ff89ff1549062608e8a88821f04745b640b5816a178c0874009823a00220b3c3c714e9043e20c811d03120f1c53e40b5823a2dda033c0051da20d845834045800a0a6c6054033800a35643178d06800700cc2fe8167008a000c05a810f0bca53c43f388911b0a186c0338cde821f0474087417d8e2e37320b3c0450461043e0228b548067011401940b39122226c3f3884929e2213c14d8b78808b02cc0228003016a))))) (q (q (q (ReplayFast.packedGroup 6 0x10b49498d93064e06540cd8111021615cc4ad822f08ea1734322419b9b2606540cd845525260c9c21683e303de059461c8661045e17042e680d90172102414983752e0a5c1a149c76324d6138a0f5c60b0bfe07ac1f180c12b76105c1fd842f018211541ae8a290a9a1bd43198613097a47848b48edd233e0a0c15c8293055d184e23e82b11a62034a2ffc60b0f2917f63b198368bf717ec8ad8fbc8bf7297c27084d523cd1796bdd85e523d613ac8f645e589aa135c8fc45e38f1e059a2f0c95f1081177630581668bb71b4402745bf8882514479245bb8f2632422d8c183132916beb558e2d27e516b62f3825c8b5757c406345a78d720d122d2c631063d1686192802a8b3f1534244459bad964c4c9d843fd8c6e0ff2245c59b091607540e98f628b373de486181d12065166697488368b1f152c0204587837214d484b82872111160601483e48af308c413183fe833f138c0cf435787760d5a2b7c1e10eb515a620f95d08acb025c98b4563870a3c0c1ff406589fe01342514001870e1c243fd873b0002235c40680648ab71824aee45598bda37322abc603030a1af2001c0032885153600197948a97000c6f74543800637b2060c003018114fe0018cb8869b000c1a64535800620aa299c0032e9514c600197d48a2f000cbdc450f80065e3a283c0032f7d13b6001967c897f000c7d744bd80065bca25ac003263512b600192cc894f000c7fb44a180063502249c0031545123e00189be88ff000c560447d800631c223bc003179d117e0018ace889b000c29a4449800616ba222c0030b5910f60018d768877000c663442180062dca207c00319f50ffe0018d2887d7000c6a143e9800630221eec00316090f5e0018d3c87a3000c6ab43c3800633a21d0c0031af50e660018cb0872b000c6b84393800630321c2c0031ab50da60018b2286c3000c5f4435f80062f721acc00317e90d560018aee86a3000c4f94349800631fa1a3c00315ad0d160018d1a8683000c68f433d8006341219dc0031a410cc60018b08865f000c571431b80062c3218bc003151d0c360018c8a85eb000c5df42f18006325a176c00319590bae00189a085b3000c55842c38006318215cc00318650ac60018c24855f000c60d42a380062eaa14dc003187d0a560018c488503000c5be427f80062e62135c0031709099e0018b6684bb000c5c9425580063192124c00318bd08d60018b368467000c5ad42318006334a115c00315fd08a60018c108433000c6784217800632d2106d1a70afa42aa0cec751263d055e303808c8293103c18d413d883e0f2cb2640ed87ee5382056c0050053000c02d80ad005203b45b38d1f17ba33ecba583f081db00a4056805b01da000c20f8b97164624445b9409383224954414809281db000c02d80ad00525d2c00197d52636030c00197d5056a02ac60140c380064c6c06183b917d20afc64540c38006189c5df80ab8bd6107c9aa955d1322327441f88410e361c74366881d04721f9cb73813d02920d1c41980ab01861f0c39f87990e0e03b4371826a827f000c0e7841f26aa20fc11c8341042e33b2014c003015a3454001820d0e8a0f6c02d80ad0182067409f8029172e2c8c59b8441078a204c8f28b9323b615ec02c8a628053000c05680c100b60f6c1068745033a04fc22e8157078a5d7c6308bab00521fc4301855a82af0f6c20f8033039e055a09fc00304322d2c59b813f0da20f14ba942198006013c15f938d14e50676001820d00b602b40ce8b8d00060ad4a21845d0e8a0f6c1bf841f2faa1df406085eb04324cdc70196fd107e210436586cd0d9e1c6c11c87e72ebe36d4b7391e5017604f40a4834710660a7415182e301860fe43e183ad119a1cfc383946d0e72129c8eb42198006510c5e78ced13a2085c1e28c24842f000c301841f131a4d540c7883f1082120492a8daf1e4906760018b8d0006510c2f58bfc80b7000c10680ad1a2a000c20f93eb090e532c07a8445013a03a40ca817f0c22118cb6e9499259a07ec060819d01ae085c1db846b102620fc02d800305b1085e00192cd06d25d2c40991652049067600193eb090e532c07a8445013a0654a4c889908c607ec3b680c1033a10e41868edf2dc607bc11381392e9630fc1c08c5e841b02b43ca41bb800632c4638969b196906860018c0d18225a6c5e74157931a176c5f0413f80062cdc1aa8b4a818f000c5c640b38006316a056c78f014e02cc063813f0da24a0447288e711d6209440d88490c162f7c2de8beb02ae0ab40568bad18160f140a6835082af07cc20d896b03ee2f4209fc0a7057e02ca063c0a7016604fc15f80c6827f0afc22186272502237c9288df1027e0f143058ba4827f2f5c0f58cf481672e3c0598b8a815b0f6c05640b38166182c58e40b388862d8424980b3055a2db41ed80ad166233dc5c440b396aa1b444da40ad8a7615749d380070b96068411a40a7841a02b46b98ca50166029c09f8d13180233846b581eb0f4d029e10b86051a26029c1dc81bb1ad502ce05980c6827f4f0460040c78c163002059c53b0c0a107410b85ed0c4a173406f80a70a5654bcad940ad841a02b405980c70c162f02063cd1714de04fc6468caf07b65f046c489a5108102ce10680ad0c1602cc6028323088214ec06f811f13be048c07497711e4a536c3f840b39a2e) (q (ReplayFast.packedGroup 6 0x93e1db808902fe53fc0eb8e3d12fa04d42ac42258ed65ac448293ab18864c844b586f114ce24fc1e381d32a1e2ca2106c1550a7601342f793b914721d8c3ac83230f1e1bd4088803713be1b2410687dd063a51cc355420d85aa0b240aa810b0a76070cba7804d0cf217bc9dc8a390c4a172c3b187650eb20c8c3c786f50222147c485800d2b7a21a439684c31c7a190c3888137283624144be8a67006240e481e94192081070e0aa81110a76147c085890b009a10cc0e182530bde18942e5820d0e5621a44ef8e3d05a20cd48b8420d841a0de20e1c155022214ec28f810b12160c8c3b2878f0ed21d7c1ea86f51eba070c106c2d11d39070e219804d30020dec1728337184e01e443541558a76182c00695bd006e0c8c19382b500b206f40aa84330eca1e3c0f8875f07aa4ee430384650b8617244cb858d06f6020c96f4155837a0164ba783e50eca1e3c3b4837f073e1bd4363815512fa17b4af04155a096413481c90471eca40dc340892a801b037c00682d113bd003629d80df0822182c0aa80370a7617bc06f95bd06460c9c0e1967b27721e3c37a86251d3a1b245578afd0ec61d743b485cb05aa0034b46820d07623d2c25194b51b9908360dc8e65038e0a0c3a491b92396160c85741c78e92486c76d920c801b13fc35a811b016a4f4420993e10aee39940e3820d001a0a147ea41c78bea2b6456841c38f1e00dc5578327064600dc29d81c3038e1bd436481550bde4ee431285cb044a28e431a4225920a0f943af86ab049a1d949e841c7abca00dc19186f50d92070c0aa853b01be56f419385cb0c0e5614365827d155e071c08d8f9912f60f543b280b5051a0934355870f001e08944b5841f2ba217ac2f38a8a844b2b4438f8aea838f2abc13e86f514721aac12680b50eca24120e1c323006e2abc98a81550a7617bc06f93b90f1e1bd436486251d3a173c2e882c905aa0dcc0e1810b1eba03bc13e8dad15fa1bd40e38291044a00348884225a4261bf491041c7a276071c91b857f2191071e2bd857d2199070e01b853b01be3a7416a82c90bde18942e885cf06462abc08d96111b5a4ec20aac0df0dae277a068cb35161e107c01140a18882543a04dc1d5212900fe01f824e80b3398402c81c303a2425202ccf8f038e3dd201bc03700b211d4149836702aa0c8c1f081ed0a7a17bc06f8dbd27724f8201bc03700b210cc23a829306ce14f40aa8323064e0f4c19981ed02fe38bc08d847901d2104c4b595e51d3a17e436582d106ea1c5c3b193531f32237c92a9251044a192c3c28bac806f0164219847505260d9c29e8155064e0f840f780a103da04b406886252772173c2e883010666026c71782a9006e105474e82d1306e1d8c7cc8c4281a317bc149405985263a6c149878f2b7a0c8c1938029052e14b41b38327052614f4ade80290f1e11d428f805901be3a7496486cb091a03445f78cff1a9a2ddc21285e9091103466838d5916fe0344439452d864e0a4cade80291a9d11d6305829381820d9c193847507c224a4149879488eb0c8c0158033064e03046ee8155089614b40024413a62a617c284417b82f6104a1b3c15506460d9c0608ddd08ea0654001852d87c207bc09c8483aa1e031a23ac367064e00120bdd2fb2a66007c00981ed03ce0f840bd4367832a01640aa83230a76037c74e84110236390caea41e998a2310462a8ba3165e307c3018e3882c712d4118844b06b101660aa832303d205a406080590a76037c74e816302360b443b483db2c221b1a14bc483052e33520b1c1e902d203040b183272bca181c0148c4280b307a40b480c10a7607a40b480c10bda0c8c3c786f502aa07b40bf8163064e4eec9c486250052172c2fc83011c5e046c07480591d3a104436486cb2c8e49ac13e876b0d5a2fbc11287f10fea49643d996990e02120c5bf422582a20892180c32327c2037c08d41e983d217b418041e983d20c060608155302507a60aa81ef2bca172c81a415586ce05540858111022e025c28f890b12b611d413485ed0a8a15b43b281e90602277a23ac155022211d44ef451f8b8a528a271c853277111d60aa81170222028c04e95d508210c0616a82c9014605c40858111013a0c8c19384e30b8a1724485895b060211d2271c2d50592028c0b881550216044408b8323064e4e2431285cd0ba2242c4ad8475832e04ccc1f44118bde525caf24373806e57e21b3c78f02ab0304219810b022e028c04e8097106a055419a83e106e610444d741eb9f6a476c26a84e109d6475c8ea967b23b902560238195045607ac02a8367018e0254b1b805113620e521b3d7c9000907ae52d85b708e903f606b891e808f1e540f580c1032a176416d8e19008e2aac9e485d903d603043ca80fd0242046428f819505b63864023845506ce17742718a1d08f5138e3b484e2808f386407e8651034e1924328877b0b9a170407e84552b3a0fec0529587062a011c026929f25421c3429645d983d61bd42a680c1220912f63688e2488eb031c2f580050456013c05983cb05bd07ae3ca84552be2066c2d081eb018e002472080b283d70c9c027419b885a27020cac60b0bba066c2ec879127d60654a6580f512b607ac149d4cb01ea194c4a1816502bf057c05641eb83de1da41f080c10bc9066e305819b1c161e520cdc5dd0bfe11541b383e303d6) (ReplayFast.packedGroup 6 0xf643ae82270752195c86995792755075e0ed849283771d1409541ad8da20d220a5c1ad1e220c9422983b72646165c095872f1c2e1d143ae835d0376075c0a582a3114e0bd20ebc35d04aa229c10b414b9bf223c492c88732ebe2d1412e82350aba052c094826a8377099c1af834903ae0cea0d6c3b7064a4c8c229859702561cbc70b874501d6021c0dd81db0792099c1a4833b0da206b20edc31708fe0c6c0ebc7ff250106ee1af82a30792124a095c3d9064a11642cb812b0f26031a095c325025658141fd958701d211641fc83af02fe398c99181bb03ae285c3f8925925021e4c02741d78f26075a0ddc793006506b628c9698832b0d1c500847e82570c9422c85971c2e58141fc842f075a0ebc1888e07055a1e4c0958d9b01d606540d683490da2440c86896710cad06b61e490d3207a091c0a18b44832b0d1c453847e82570e9c1a1895b023104268ef9167052247fa07ac30b291103ae15782d9046a5d2415c40018d22000205bc0b7218e48340e48fe0816f02dc85f81cb1f8d02de0e681d51ef502be1e083c7081d025619e83d10ff20ffa02dd79f062e1fe421040478da21ef43bc4039867a0a04bcf83d0801706ec023843f00720a84005804e8073031c0488038808f00e40d68047012208ca023c1ad001611f415081ad001611f494088e90f6a239c40d86d1083e00e404383ef095a0b0410480bb08be5bbc05783c28073021c0d6800b0072011c02d847f08fa0bc41a4843f078e36dc0c684071689016e043800500b61b440238039035a0314b1b8095081e27f42f380b706890256b1b84ad078e025440983c3016f02dc075405b8da2011c0438039035a0d5422f83472c6e10fc14f8d81065d011e01c808712861e5201cc05b010e06b401c80ad008e0314118833d0502177c14a40c58da204ac1198267078e025621f829f1cee0422023c42908be0c5c1a38355087e07cc0fb403980b61b4401c81ad0016158449e93eb079e2aac06285b9008d016e01c8087035a002c23e82f1069210fc02d85610c8211fc1e3818c80b70d24178805b168a5f2423f40478182440a01cc0870f29002e0438005255e031c00680df032a06b411580f5001600e40438094807317ac2568e4d00a9002e00681ad01be065411581db0d96203c36786cd01ea17ac0f9841f056a021c19f843305c60a741558047095a13b423796fd1d72557441f8841106608e43f3895f0e165b9c01c87210016176433f86f32dc5011e128804683b717ac20f877911d6212499b8ee9056103d600680df010e03d2095c5eb083e1de471288eb0286212499b80d281eb14e4261811f024603d404f90fd0f2a118c30893eb041a19b4873812b094e43ea0cac131032907661a383c505b106ee0438004835b021c15e40af81ca0252043c1d90f2202bc0d681fb010e013a0d6c7910b42011c4e4847d03b63862057c791008e57c422a82e903f658dc4e481bb168a17ac478842b24b214e43bb871707b2146c0d6842d0666576c326973b06ea4f2c0ba80270c7202ba108c00d2529083697188e30f190766af881d9018d07ee2d581d90dea15340278041001a18cc2a5919e83b307ec0ec804083f707ec015820d299603a4be6881d059a02ca106c02b053e10ac2a680092a9a5f320fdc2db090e0e54be8800883b307642d0802b090e386402381db834e04a20ecd637072a4a0446f92512d36075e3c8800883871b94b0595fd2b2613d44784155a1823f240e5921082a303e42678fe8827f43648e197c71f5503e601b80d109ca13347f140d189d2139c108403f82c613b41158005005601040198471083e152c0c1883f103a3d4c10e40379ca659dc27584d524650036193800d0f2a00dc0fd800d01820c8ca65846301ea03e401f80b3299603e49f58e710b36202431a4037801a030401b8323064e0ad49578005000602cc29880330456031c1e5950f1d7204fc09c8da100a102f61e580b2801b0034af285cd007714ec0ec400dabca02f402b853b0c160034ade803706460c9c2e785d10c12181c6d1803b01a20edc44481550386192c3d581511b92495441f8471052d070e89f8f950396426a0aac037037209641ce82c681a300ec1918da30c0e182405e853b0c160034ade815501a2192c3d581851eea42540ea908c82ab015c01b81b91c7609649d48567023610cc19982cf06e9034689f911703aa3e5201dc3231b46181c30480bd0a76182c00682b50222042c7118a3913be0b4407780d10076051e84d913f039a445a01dc64b0f56061484a900d21223fd42d19411007602a429240d18ebe04444ef82d50592181c51c83231b4618242e885cf017a015c29d82530c1656f401b83270eca1da444484150e2a11941cd86ab028d02f60aa820d017a19bc03286e92bc902f610683230a761e3c37a81c32e9e0554088851f0216242c02680890c160034ade8037064e08941db83e50ebe034412794ff1b5221742798e3d026a02f20a3c6d513bd02f60bf86f500624d1c2f78dcd028e1f7c3f087e324a21f9c4218471110602f444e414783ae076c0a3857b09521bf4896424f8bde013431285cb0ada52a471e81e9abaa277a068d74f0f1e1bd4112875f07ca0edc0268c4312d611c442187e3049e138c51c86f101a207a471e83cd04a717bca7b40d18ebe0edc3788a672bd61d240688db71861))) (q (ReplayFast.packedGroup 6 0xed4080c2a1009d01a620e877d053a440488382390d06196438487030d9a327201fc74300d218343c683f7007e10041bb8717020203e43c7800b0006516c06385eb2df901a63c7810100d218343c88c47053a5714276858f2321040601f86ec81f31e3c02240698f221e3c0348004816b10ac73c928080d31e3c3c88943007e1cc42a9816303ca01a421082332c2a0a74a0980b280d30a84015804f001a081a01fc78f0f2204e40348101001600fc2a9816102c6120c002403f8f1e1e44002878f00d21e44080860d016a1b6c623803e816b1e3c05a8069020218343a1878d08020fdc0159337108237d406340b58f1e01a43c8800b02021d0c30680f902c602d43c68005008200cc06e822b0306008407085b525b2380c00686cb01d902d63c780690f2203e408086db007f002c01f40698f1e002c30680b5033a4e7c37589510a8e0bdc3a1806925ca0c143b580a70cde0b042fd4069816a1e3c1da860d033a4e7c37589510a8e0bdc3a1879103b61184053877d1e7601a4081811709da477435782d9052a0a8c14d8761055d045e05382c102d1040ea8081650ed627d4338854e80d3195417480a70aea0bfc184806902c21dac33782c102f501a627690151cba00c4874911906d608dc34880690e121c0c39b88d7101a09bc36689052ce2445205ac78f0c1a1d0c05a800b0122076cb9e81eb25ca4beca3e92f10c6e00ac081825920261654006811702220ff429441039c86040c0ba4259ad9202ca0f5c7430c1a076c3c780b5001602440f58091016a1d0c30681db2e7a3cec22e952712261a8c0d58e3b2806036446841eb8e8607aa0edc1db261d07ae458859282ab09640aa41dba7a61504481416989da07aa05ac60d0e8605a405a83f706de1e342c2876a82d305940b485530f1e029c3c887430aea076c45d8763053a02cc16095c905790b062b984c0857b232cc2384d91f7502d62a9878f0f221d0c05a81db8ed60dc4b0a829d03b502d6053860d0f221d0c3b185850f1a10042029837303202d414e86b70d36164c0ee85fa853b003419442998b52029a149c541115e4f4c0cc82ca852337142be857b21790a368598dc50afe47c2042c6a9010a181c968414d988a2cb40a68c28838b3cb40e2848a802f005c00f80a482cf059c88040d781ae24da13ec8d903aa072485b425984b207544904103804a007c081421f843e048a0c5c18b0a16029a135c6ff21f909667f281cd1ef902d6013953b0a2a3e0201ec3d50f2a24ec2ba800b04ee02049c980b511de313c2e0803d022206f205ad03b21f2074c87f403d8016061401e80b50aea09ac018879504b2029c2d1909503723d2c627833304ee1174b0685d101024e4c13e82858ec636e41bc427d814e1bc405396c70a3a233a12cc795001602d412c827d0a721e542ba800b0372313c13b85cd0102149ca369393095206f437e84ff2276444c0e9904684b314e42ba9093037209dca3684fb225102d62ba81f121361da484a90970b461bf40538539212500f60058575030a09ac018803d016a1a8c13b81b9211a42241c38040807b00c42ba833f0eca0f540f88769212a42747fa90970b4616743a487090cb21c84a1f88c911864c04456803d1caa422c8478259001a384a05ac18504d6061400585750f2a1e2c05a827d927613b484640b583723cec0409393036e07f409a964104fa093439280b484fb5cac9bd426b84d61e243ca426b801609ac1be879484d7426c3ae875f212a425c84681d50dfa3dd48458117212509662c3908684a306e429a90b8849f019406e8122844b3d5c170408b8116029a0ecc20d03b20d5210ec32f07720d1a104c29926f500de2848037014d081e2f0933683bf17cc2f5842b0fce49645e982072d32174c0ef4167a1fa1bf488240a782ce1e4c0538d44840307ccbaf80aa814f178c0538d6482e30bec94840a7844a082420e820102e217743be8167049e326c5fb821d114a003430280a70b6655f466b424f9d36059a10ec225041210740b885dd19362fdc579800d0c0a4a1c72c85b31a5a335c977927d043a20fc3e38d08844b082422182a08413059c5c0824315e6059c74d8167170256f42ee8bf7193608244cc421d91e21fc442096071bf25a7cb9c89150db603a41c48ea308b234b2106c20d07960f2419e420d852a0f1c15c418f83060102054c603088207d420f85bf08de20fc420925504721f9c1108db5031e02a42404209907e210492a92bf1046610c5c195bd127a327c04881390da234341a98c50840b4f0400541fb8bd608cc2f38dd7078507de212829f048e5f8a0acc00d02b24a4c22b87970a9a1bd4006910482b307dc0ac83e3085e5814102800d2a9e02cc27e8fbe83ef0f8c1088403001a10bc06f82dc82b30f8c1088403085e003404e80df02b1076e50480b283af17ac42d81c2837702cc02a8247009d054620f842905e1052e0a5833d083a099a0a5c41908460a02008c011081d04ae22381f510660a74bbe40f9886a07e4199845d112e1d544899489075e1a8c07a941a81a3025c2b74037806e03e406881511fc1021e3c98325086228ec0dd812b0e5e052c11a82af04aa10ac2f580870da21de43ff82a282970f640958e17064a1d7411383a91c320c9470b814b07b204ac3ae81f703761cbc0ed81d683ef0d7432b90d283b70c9470b812b0296) (q (ReplayFast.packedGroup 6 0x157c1ba862b048a1d140b0c161168a0da413f898f1032582a0b0c947091e085c0e182f4807b0304005800d02c2076c1e8838506b2255401e835483b707844aa80c703b6110415182f509260f2c53941e185da097415f83e883b7107c23788410fce1cac1ea96e7027251320b0c0c1001a387c11e816107a209241ee81510796069a0d9c0b3000a0efc02041ab87ba069e1e883e9004610f20d1c395004600ca0cfc2c300460a8a0b0c45b0ca22acc2e0822d045e069c083895281db100cbb980ec81a30f8c06840db81b644b489d80cf224504a60cf812902c244d20cfd1210186447a0a6c03f226d036e06d810d02c2447206dd12b01b64482089c14d185230dc1c08c4481a3018caf286070c12172c04b809d014617bc06881e103c60f6c1f087650b0215b4089819d83d202e2089c0d9020a044409b840108125ab437a82972209034603181e30be211cc1fc928f0226032412980d080c70f6c1f1806304b600141f08029032700643ca4127a3324654067919281af003406b4063800a0f8409381e3032606742078349127a00a4133801900c60cea0cec0b307c20304a6a88a7009d064e1028032824f028c05981e103c607041f08f5d076e5354060819f033a068c008843b081e458c82990a122a2049c13281ab0aea064c3ec8879102611220d5d163094215f4a5c83b322c1068e20f81a3069211f4131905f22a20d3c3b291a0835300641cc41a3833a0edc0d1824701a6098c14f90a91d6611ac41f875f2e21068e8509151071e533a0cfc3ff04620604213419d896a4fac287417b898611320bac4c3092105ce261844482df130c2574169898612aa053c4e1014d059635780a682c3137c053414b89ba029a094c4db014d047e27380a6823b168c053411789ae029a087c4d5014d043626980a68207134405340fd899e029a07ac4cd014d03c626580a681b7132405340cf898e029a062c4c5014d030e27280a680030a0c00040b98a761042024c693009102be00680fc8053119c0144095801a203a032c66f00c9018e2f5806280d3004c11f404980e212c413940458be24a3c02488a8803f007c0b940198f1e006201fc4d9014d00e6057835e803300fc30687910e8600649cf8045012a01a401c82e727a615040d94069894a01a204ac00b0066110401f804500aa1e440a5846f0882210406382a1040101a63c8803f008a052c00c8461001603040348005012a02ae02a84b508da02bc055832f1b6e1082055c32d015502be2498db706d102ae41f812b045501a63c880050156011400c861d027a01a412e810d084101a605580190c3a01a4bcf83b907ad02ae01f805480d3002c25a80450a62189c05580c3019e0d8202ec33d07fe0f447478280808b0064230800b007e03043c8804500ba01a406e80e3127a36c40a983fb13ea03c2034c069255e02540578055096a02e4186810f07ad02e63fc8050815f02541a3847f07ba04741974095815e0872034c09506a901769cf86eb0c1a1d0c6eb93d3115e4bac55440458e8600fc00c84a5273e18340ce846105a6011449e805d115e1f5a02ed5790ed2030402e95eb0b224bc42a4812880bb06ac1cf805d005a27d4a29405d8092015c094947d033d011600c939f0c1a118401f80c10e86230407a804503560174188823b075901761c18119023e27e4a12858d0172170c71e805d041d011623083af07f20ce41c1885304250066034803f018218343a181030f1a006421b80db0fd6219c2e18906803300fc034801901f22404005804500060ad406281f501a6141c0558232820700fc034801902062404022800b0f22045a09ec5e70bd6097208bc403083e000c06085331c6211ac420925901be03b436597bd2d3216b2081c1a3003103e60058032819f002c01f835f07720cb43a183e907025d5409c80cf06d10066022800b000600fc07c835f09260f1c6db881306d200641f440f980560316022800b000601a415a803f266e210402a9259040206a400c80c680d3002c01f879100d224042998163018a107c07c81fb08fa1b44ae840f9807e031420f8791001601a448081630a6618343a1876d08d6210492c804f01f20a4c2d340f98f22240401f853308d103163c8800b00d224040b1803f07fe0a541ac823105e20cf40fa832d03ed01a6005803f0f2201a448986db02a2040c07c83b7018a0d6411882f1067a112c2ef86d1050257cc00c887307a1031601f802b018a0d1c234847e818b002c001879102a211ac4209259007e045c1a485a70032031208bc03f08d236dc0c680191689040e15c82d9052a0ac415783c708d103e63c8803f018203e41aa8181041a23b207cc791001601a40a889130db6117401f8743000600ac07c835f06920d1c0fa813d053e0bcc41f40f9807e030466c4069807e1e441f28533018201a4476824500220604015941304c6571413d8f5d2c9e47841fe86f914e101a615c82d9052a0a8c14d85b1056100fe01f83d507c21e3c07c806902de002c25a810306c20fa424985e728b603744fe8e0306ca0bd4365800d05c1040e00584b5083e0edc236884124b2040cbde98670d96045c0068f3e822f20fc92a847f25b24ce41864103883e16d42f3898d07ba060c1eb40698f1e031c3c7800b0a6203e43c8803f083e0f5425a83b708da20fc3a180310aea264438b876900d2) (ReplayFast.packedGroup 6 0x2f615f8aba810704a40038a9d007a14ec2f78625000e07845748007007a1824580844f0a76020c36595850176107c544846f147e2102041c007151210ac034844108de61f4420406983c22ba4003c03d0a760034af281db0a3e17e4003809101f603fc03480ef0176041c06680bd033e0f840f681ef02fe0e9c09c8c390106020401b86ad0ec65024c1b831f0db6044cb0388f111ea1f9c3d981250e0200343688b44822704a40f096cb1896110408941258856080a089c41f028503be07d80ff03c203ba07fc03d0a76147c2f781110146027412040fb801a2552034c1e100d203be14e803d0a76046c15680fb036101a609480bb00ae107c5d29813027201a401e81db02521f9c42080ef03da0e9c455846b077e2f8a077c3b707a622ac235406984062c7202bc12903c22fba003c03d0bde14ec9dc81e1000e028c034829d00ae24f406e815313ea36f202bc007014600f429d85ef277203bc24b803d000e57942e785d1014617bc29d93b900d2078414e800d0872015c6de80ef0a4600a428f825f03b603fc1d381130ed21a640f74113805207840518129001a00dca36858901064c840df812d12520edc089813f024a1bec36886ff192a320c5da8c99239e48f41c58e0c81ff07b40f383b70ed20f6cbf78037287e044ca68813f024a1bec48440ef8a0a58d428580830ed207b202bc2fd060e27d420a88030266079a003c0ef000e00f429d851f0bde078414e875d055a1da40f681ef01fe0e9c29780570a4d03fe0778007007a14ec3b481ed03de04b42f793b9048600a40f0800d0b761d8c14e851f033e04a40df80fb01025fbc08d8ecb0a461b447d18c42800f00f409481e102160444068809d012e0a740ce82bb0eba1d8c297800704d205d2077c03d0bde14ec9dc82430052094c0f0800d029a042c0888d91013a025c077829d1d3a067415d86cb12b609a42ae8be705ae1c5c4a7877511ca20946488c4301fe33fa0a6c03d0bde14ec9dc82430052076c09481e1001a062c01b8e0f25ca55c438781ed02360edc291814d053a06a43688c9519062ed463b89351931053601b92e5029906a6ac8948f2ae24a420a6c1251885050ea79868a826b5354ab582092ad104a610280bd83c20a72054c1e116ed02860f0954680ab188c094814c80070014001801907b6002c056803d018e00cc01cc41d30160afc42080a912be0e62001c0050456000c06385eb259e0152001c003040a00f400c83b5018e0f541158f3b1276010413a8f4b036e4e4c0d481fd026a0a1432b90f9207643441e5814506da384c2b883d08007000c11580c7076e006401c803d001602f41188359070a112c6e487f124b2257c94082f080730764001c00b044a031c00c80a106b2000c01c40a18bd608b453980a901420cc40a18340845b0d54118833d12ee0e12112c0c70032002c112835504620e141ac97e90fe249649408a5505e10896215800314e611b44208a5505ea11fc0118398831f0ba42d083a482e710bc01e959c80b7002c0c7803280a3014418b83dd2f3e0d1a028c05100b6103c1338df30fca002c92a835f02e65a1c1a080190699016e02d8050843b1e4c11542139602083e3c7822a840f3c5442092bf10460d4a100cfbd01e247a20fdc10f019e3eda0fbc3f7284107ae87f857b21f506ee0dd90d083d3089429441e59f16033c7c4417b8bfa4a4a0bad86f30562f9a0b9c35f1e06103a0b4c17502e501ae035817b02d105d6959817482f74d940bd414da246053489d41e3a86a1c3c09041e18f2600f20b5c44f03c205ac5b2879315d25e6cb03884d25de1f9441f88df2dce5d74c0741e1ab7a2a240f08ad3089e181406f853b001a078cb13822283c71fc492a895f107e0b120f0c79315d105ae3be816b15ba109430281f5056a2d942f5879315d216f4a9783b90c5220fcb4c97211c2a1c6c38e925504720e3435d8689054a088a0edc6092bc906ae7c39111039642320d4c1b91e964e4c4f8419f9c26531408a92b082033d74716827881830c341df82ae807b00f4368800d009d00f60cf8101001a03040b0800b007a179c3bc88df24a206a417882f52c161e4410b41a9833e040400581a9097e112c3c8835883530404060800d02c2067c01e80050bce1de446f925105d2002c3c881a90a9a57ca0d4c2a32c1609520cfc1010182002c00681a90da2067a0d4c48f05ea2d140e1858b042e180c0d4419f820210fc01e85e71c05040607c800d018200f42f3819f0882619c0808b44833f168400240c1812203020c9c8eb10924cdc002413d85e20c341cc82f507e22d1205ac2f1073216fc17a4041855e0a5415182bf046900f6060800d007a006405a842d07be168409e872b12aa0104199874b0ea6264a020c5a1064a5854020825506360fac2a196bc82c310ac2148b448083002c01980b30456262402040b5832600f605a800b018200340a8803d12aa0f44a2f81e0807b02d401e800b09da14d40dc8161035613b414e80c10e5652fc84682ad0ed2221484b802d02ca02642064161852a067c16c40b58f22168406083df085a00f4005800d097e04f470f872b12aa14c40b0824506ea0cac0ed8217016a09fa0edc53511fe0a8c17a8e4106d100f600580c1001a00f42d08791027a387c0ed413d80160bb41f483a110b657c409e41db885a0ccc1ea872b12aa)))) (q (q (ReplayFast.packedGroup 6 0x46743b1875d0f220a0c900914b055e0a8c12a86670e121a441c3842b0bd6122442d86dd04d90276030800b000e04e43ca8019027e027405480c98a6a06e43b490b08153018409f875d0f2a0064ab587690ec64a94054409d89da14cc04e80972c06032408b413f80c204e43ca801911a655ac00390d10016010409f83b709da14cc051895500b3019402c413f800e171a09cc0010257000c3ca40018eba018409594632ad6001c86885db000102a6030812b2ad6001c86880a9030104ae2fb80dd0cd60ff436c86b70d82140427f852681530184ab5800721a2002c0be8441083e234c00081ad024e091c05483c50732375c01181948003001c8ce914b23de1da43b191df23f648042bd8000816b031c21581390f2a0064005812b006602d423e82f1091e086c2c541398f2a006405683e1018e002c0b1812b006604e423e82f1091e0e64301858a8273001c4af81cf2dad04be00581b90a6a001c3b4827d216104ae005928111be4954095856306b104ae00584b5054103fe21583bd065a03fc35840d380160d7c19d88ff01a504a600582a305d60ac40eb825480c3018405941278da202541574125a1a204944a040a7808a07ec0538fb8824b0a0c1478fa680c3001c03090e721f20a247c2411f90ae069472f411d800e43fa08dc0070d36299208bc3e1184e555202cc0590506049a029d5c9000e013402940e981d2108c0f9832d2eee1cd46f8839711e209844f09259062a4a0423e4113878e002c1af4111a1fe072c845409b811206ac0e4809a821f047c07a803f1fad042e07a910c820f1104450822080a7014c09140ff82561f9207dc3cb055d020e0bf9715072203a43f94077816e020c0aa810300ee3f2a078c2d9068e091c23f40e581ca1d7c07740e5a3ae039485840ef85220a32072c57d23b50356be088a68177475c7da811723b902a61e282470319027e10b8255048e0cea045c007024501a60348f8f224203c4895406983ca029c087911c80b347548eb80cf23b5015e02b92291fb2043c912405780ae029c078923080af3f7c0678fe4808b08048f5400d8a7617c43f5800d01f6001c0f1803da1fe43f407a90fa801b001c06e85f10fd602e44ef800d2732059a00bcbf30306349a006c66f049d001e034812900ae02a40068045083e19f42378841007a001c29d81df1715003601e80dd13be02a400381e101ca0a72003c045007a1e3c02b80a91ad602a409480570cfa003400b8007083e11bc42087e72b7e05045a2404580ae07840548d4e802f02a402b81e11a9e00f402b800d01521e3c6b58007002e14f427785f9011604449c286a5083e016436d8044811700340948057015200f42f8878f1802078400b829d0a7a13bc2fc867d000e022c3528485083e016436d83052e4218d4631408b8042022c05d8220811705fc03b81ab07aa34d202cc03d002e14f427781e1053a022c2fc85cf015204a42f8878f00ae19f40fc8007038200343528485083e11c441f9255013e046c06a8c01131a05fc0d580590ebe0f940bc820b025e05c204fc0e90606088c31a8ba8811700f40548057001a044404f938504ae1a347364045ae420114659401780ae02a46b580070532005c7c7808b18b102a674d803c808b179c16f4017800e070401e8111002e0112041d0c72196040c7bf4057800e03fc041872b020e125c08e815d00ae06142ba81c1025202a424f9094815303fc01e80830e56041c24b8575001a02a44ef83fd0a7603ba054c00701fe00f4041872b020e125c08e815d0a76015c0c28575038204a408880d9021602a401b81b903e2020497e875d1399042e00381c10252392484a4107807a14ec76540ff8106024402b800705de01a4003805703c22ddc6a68557089e354a054c03d0a76044401b875d1cd5020e0f0829d000e015c17781850aea020c0548107022603960348007038200341fe80ff1b62037449e80e525d2042c1fb83fb02da51cc18f4113807a15d40038129227a426408e853d02260444711928e822744f40e08e671f26056c0ea8e490eae4452083c03d0d9603744ef40ff807a00341fe853b01ba039407740fb81ba039205dc41f24aa20fcc0540a98152078467f40a9817626c40034083801a001c02b81610106610c01187f107960f1c92c8b292502304a041c069001a07840038057030a180c0418007030a180c0f0800d089e29ac3f8925901521f549408c768107020c6258c9916fe0f2412385eb07da1f5205dc1e11a99020e0f080691a0d015e0418129163a02ec02b803d0be215d40038129001a14ec06e893d0f1e03ec5ef8bc1078e11a44d88bd117fe27ec5d6848513a6046a07dc00d02522ee4003803d00ae107c68c80dd01fe03ec4ef40ff800e04a45ff89b117ad03ee00683fd007a36c41fd83f70f1e24f4003812902da056c9748bd717c60f1c2348bc913f6169205dc083012204a458e4083800e04a401e808300ae03fc09c814517fe17b40348ddf01f60edc1ea88ab08e221043f3803d0bd636d42b480bb0d9614ec0d740ff820e04a400680fe820f001c1e584f708e103fe25e8b9a81f7001c094800d027205145ff872b289903bea4a84b9006d020e0348007025207845f78bd71b763012034c78f0079001e003803d0106076c5808069088614ec06e8e9d0d9624f409c8091001a2aec5698207155d) (q (ReplayFast.packedGroup 6 0x622007d5f10f22031c027800f0bd6216c004400f809e002c00382290da21b9488197932209000e1f984670002002c00c800305ea0e640a880fb0045000e005803307e6119c00780190006000422081cf020e0614c3385e701ba10f410a97c10085003e00081c100160044009853501c2119c00081c10026002c0dc85350022106c25a800706c20e4c15086d1078227f407280c704a242c42f383fd0eca069c06e800f0971004e00c83f28023000400582f5061a4b6401040018456000495780e328be001c12b81ba80030004008812b018e021c252879102b20284009833b0432085c2ef8254802705643c880870016004c0d093f105e9004e2f5800722fe105c0ac8791010e004c23e86d10b3d004e42d804e80230004063800b0926084c2f5812b08a2021c1ec845f10b6084423f4001802208ac06380130072007c3c8815908a657bcb0283fb008a00a4000800705360c3420782272fda229a014c00700525f04020809f21a1010600580071be2180447888f724b21fdc94082f500c20d2407494f8805300a402040458002001c02182c32fda089a014d7d10051010604f825506760d5c1d0402980ce0d2200fc013003e006c02c8004803f004c3ca8461018e002c00380290a66007a01cc013018e002c00383b707c60f843ca802908c2007e19e83ff052a0e1402e832d003e035409e401f80160d642238007054e024c46f969924e21b2c38b80df012a3d5c487401380260f8c1f080ac8027031c00580070026056405680b30066010400f80390af10106000943f1eba010429c85088083001c00081b30175004e00980b4803f00040038fbf2336028c0b240138026000400387910202282409a8fbe8027031c00580410f22007a008c0c70002001c00c879504560f8c0ac80110026585400f8a091f7e028cc06816523fd007e15782b10536095421585eb008d004e00880190f2a05641f18001000e57bc1ae80b3044e04241fe85ae802300643ca83e3000e056446d800100161b4417a830d042e145c302801108a657bcb0281ad07f60cb4157835d07762824130943f0b5e1a9c0418592802300643ca8159061a11f4b0a81590002001c157826302ca466a000c01100021a7400380450026114404383d9262e506c2cb804b003e1a74a0d987500c60872025c75d14ed004e0228001000e55fc97c84530096248c034819b002501a6003866b1b4a1b62009c0010d3a4fcc009804b29f6020472d8011000e007c075819500c71da40e2404b80021a749f980132afe01141f380df064101160008011008a07643ae8795003251b43be82130ec61da413086ad0016001c8f291db23c6475c384868f0af61cdc1c2839305860d0446a841f088211ac0e7883910fe21144c689750ce90116000869d008a55fca0d893b0f290116008800100361d8c3ca80190456011472d812e808b1da4199812b086a1d4a00dc3b50f29004600883db0002047c025807d00d2021c07b8045014624a40f68c3902be006a022c01107b6047c000804b00d251b407b869d000e018c35b81970cde256c02240698096617c0004045808a029c0fd91e68097000400883db00961a742b2869d283607b2025c01107b6012c72f8063800200441ed827508b21a7400386b729161d747938343015e06ea025c01107b6012c043800701460464685812a80970004008811f28da065c13a80870d3a001c35b948b0cde02bc86880632e56053c025406383ba01a2008c0010d3a00441f185ae80c3002c17a830d03220e62008c0110f2a000472d869d25f24fcc040806300320182031c00701ba0462030c00b000e01641ac82f107fe0e1436881910a4242e202cc0c70016016406082bf0a7d016600584b5018e189c09e404b80520602008c7690f2a00040038011054e361c23083b525f25c5400c85330016001c014835907fe0e140c890b08023000472d869d1c5a4b82000c06100b2282c03183df000e066c200800108661d8c1bb875d24960564a31800b0096026496e85930021012e031800700c2016450583df0eba492c000815928c6012c052931d279212dc008406380c20164505806304ee002c003879509da0064064406380c2016450580010016018c12d8795003200cc00280c7000e00e202cc001255e01640958001139201663b48075000201642178061000e084406f80ec80eb0164003819b07be17f202cc001255e018404480070f2a01d405180630032518c05980ad21a2596c02c40758f2a031c005800709da10aca6d884100ea11841da80ab000901d6005800702c611b48008579052901469ef816e8087001c1618399114e0d02008c007092a03bc250400180c255ac003809d0002010c3ae90d10ed21d8c3c891e523b6478c028817b013e01d40088735092a0774836834f0aaa0d04b89834480eb1144926917e80a3001c7678ecd00c255ac86880c70112014404394890762102c0bf80eb01e20adc069405180c2001c02890b1092a016c1974051801601d40dc92dd06f25c4c028404380020274030956b000e4344054866b07fa59c436c86b70d86585c03084ff09f2031c00387630eba1e4402182830251010e8ca9193233246848d1857b008615440b440a980c255ac00390d1076e0274054812705061d8c8d0834b035a10b4c1b847a81530184ab5800721a20004063809d0016) (ReplayFast.packedGroup 6 0xc0dc8459002e434400e839f0cad007601e82ad1c7a003410280030372116400b80112699005e013974f2986384a001c0291cb20ab471e803d009a0044001810506220c4c020934d2e9e0cd41254003840a00340078003007a006c02180ef0002126417b849700220ba401485d7003a116418780452e9e384c06f950500721b2c33f8017009200fc0b7806b10c620340294049809247b200bd0b5010a005a029ce9f04e64082024d19521660a2c00b401d807a006c077800d0052026472c82ad1c7a125c008801d062a0a9c7098045a1a2231c498806b23da0a1c8ca401d80523e0c1858339075e016400e83cc808700f424c82f7005239641568e3d0022008434f9657049a4ba422c83390a2214ac9fe810501be07dc709947704e100f600d80110052140c00a40118052004401dc4ff0029004601d8011007a0c6472d869d08b2052201ec105005d00ee335809080230bdc008402f8096018a00dc015005e006c003804300d24d32017c0150036001c0178069008500bea3180448037006c0179881002a014c01e808f305100e6010824d0daa6212017c01b002a014c01e808f004a0104425982880370054029803b004a006c31b84b32b3e01243658115005e00e42e9851303160344ab48e3d2ee2011c19a813713360e740dc4049804a024200dc015004a0124010824d0cee006a024c0210091014e01280210d3613c4338824d0093144430f811500c500ee00a8025000e012406f803b123613cc02d4049809601d201dc007002a009406f81e90daa1aa47df804b004a01d4279803a808b1da4092403d80f213cc026800d014900d62828056803307ac018400d8006001c014803d002a04c401a81210106006401b8dd500fe00b406e83e107b61d7c006858103320172006c029007a00640c5803507c25d3c00a8007024200dc03f83db0c1e3e6c006403f80e201bc8544035800e236c00a40198032001c3b488da803f43e41e483cb023a340c2ce8d00803b0d6c0bb401b923a008a00bc01d002e00d464e801a803b061c1598185162e22ac75c8bfe802b014c0469435003200a400a8053011a50d400391eb003200a489d80fd2269006e546807d16e1006600c801f00a6011c046801d1c460084469803d009a51cc0148007008a003c03b801b0632000c3ae8769076200fc0e38ccd0782330201fccc519de334402f8bcc8037014c01e800f003e0234469804d28e601940148073007e1d743b4808b0062012400d81cd212603d48484049a25643bc07980488117014c04688d31cd501de029803d001e00a40108045008e023400e8e2311a60ba43ae80558ed2024a00ec01f00a6019400e85cb0ec65162029c029000e048400f80290116008404a803700a6016400387690ec6087ca2c800f075602dc0aa80f500ed007e014801f0052046c06d80550129025e01092d30ad604b401640958052001c011803303c5024e0a38e6b0f5501f60c381831641015e02b810f00ae024c7ed80c51fc1007e00f807c8127015c081814b244d02460258060811b00cc00e40878eba164a042c91923e5020e09880b1024101f6890912b018a44d201ec0070052025c051801d006612ec01e400d8006310a000c00d0001015602a800080eb067c0004069810a0002033c1570001018e958800080c35314000405d89c6000202dc0b9000101661298000809f156c000404b8a3e0002023c60b000100ee01d8000808b570c0004043811a0002020ce9d000100fe9d3800080734b2400040338c0e0002015c609000100a629d8000804b14dc00040238c4a0002010c5ef0001007e00f9129019e447a00fc0f5007e447200ed5e50001006e00086210976042c8874015802a44a4061912c802b03d40869136801f083c00780151511003e000800f040a2c040018a9d15d205ac05e4019a85e000200ac001000e0244ade85ef090a2aec56988a7155d004e00085ef0d2e500430f86f2802300042f786970b31003e50d86f5000e4412005cec3000100263c78000800b1f3400040038f26000600895f1018e002c01980110012021c2298005001e000c000800705f20cec07f83ea801300ac07c80112be2031c002800f00060ad400980112be2031c00080050d621f94928960b0011004e1a881c3067500463ca80058f2200640078001001600141ac8113083e068a002c791000a004421280190002002c1e381a2802300643c8800f00020cf41a0841f041a008a007c011001e00040e0800b000e0064048812b00b61752008c795001f002c008800f002625e4003800301be00040e08015278a143408c8539279100560b980028027000c009840908060aac1ef95570f220fd400a4013800e000c06f8e5908660b74013840b0026005600786f50a9a0004003801e8023003c0018433000207040058007002a007401281ff0552035c0138011081606d400d86f50a9a007e02d90ba8037004400e8025000610cc00a80d703fe0aa4009c457130e0842008c0030552001c21980cb05c61b2c0ff8025003a003c00081c100161e5444b802b09da06d40c980192d3214d406380e72161003e0c7801b0007003c00180870f2203e4008800100b6031c2ed8e350a2e0884c3e87f0802357c4001c0030009003e0018005009e002c00784770f2208642d584290da207d400092811bce389446f80bf0276))) (q (ReplayFast.packedGroup 4 0x340058f851c4640ec0e9800e800702340238015001a001c0018009002213e400790f921fe004c0e98e232075004e046800d000e43e487f90fb211607342be8afc802300a400840098052001c00487690dea059a000c6430001002e00580070052022409180050a46062a005c00b001a003c3b4809a80170224002801500ce00a40038121024601ec00a85232c690016014804b002a001c0029101000613fc0304003800e43fc014812102463e14001811103a20eac81d4005800e440c014826a800700340074001802a000c00d8025006a126c01b86b50ee2144400980050ed20002002c0210066021c43b874701020ab401640018026000c00d8015004a00d401b866f0d66002c709800d001e011c00281bd006e1d74c208763000205dcb9e98372a4e183a009c003003600540128035006e19bc359800b1c260d8a005c0df0071000e02380290016000c008c021000e008c9b681668017005401d8029005e000c006803b00520234010802300b224743ae81150132003c06680d92626002c0dc8e23012e04cc3b18769000e0de41d68451003d002e006801b0006023401d802900260084011802b0eba01540074003800e0054008802902ce39641568e3d007a126400d8021000600cc2a49641093a002a001c2ad1c7a00f400682050022) (q (ReplayFast.packedGroup 2 0x1c0068003211643fc0009101001e07342e34001800e43fc001908b21f600a487e80050d0a38fc0278863101a002435f93830dde00c4351800100da439a004c0070d5a00a40b34003808e023400681b906fe001c87d800305d2005487f800921f20e7c1d190e7003201c4349805104e500260038047011a) (ReplayFast.packedGroup 0 0x23400580150052001c7c28099000213e4a6881668003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38276 : (runProg 6 (evenMask 217) (s38276,get4 s38276 0) p38276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h62 h72 h80 h84 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s38276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z6955,(R u1 Z3 1)⟩,⟨Z671,Z4475,(R Z7679 u24 24),Z671⟩,⟨(R u93 Z1489 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3732,Z7280,(R u65 Z128 65)⟩,⟨Z988,Z4908,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z4050,(R (R (R Z7428 u16 16) u24 24) u80 80),Z343⟩,⟨Z1179,(R (R Z5035 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1863,Z5601,Z1863,Z1863⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6528,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z515,Z4250,(R Z7546 u108 108),Z515⟩,⟨Z1362,(R (R Z5149 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2205,Z5958,Z2205,Z2205⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3559,(R Z7095 u24 24),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R (R Z4522 u39 39) u103 103),Z7728,(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u128 Z2469 128),Z6220,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z182,Z3769,(R Z7308 u24 24),Z182⟩,⟨(R u29 Z1050 29),Z4931,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1756 102),Z5472,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2613 113),(R Z6376 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z4091 u39 39) u103 103),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R u72 Z404 72) u80 80)⟩,⟨Z1229,Z5067,Z1229,Z1229⟩,⟨(R u102 Z1966 102),Z5646,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2970 u60 60),(R Z6574 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z546,(R Z4293 u84 84),(R Z7575 u24 24),Z546⟩,⟨Z1395,(R Z5197 u84 84),Z1395,Z1395⟩,⟨Z2249,Z5994,Z2249,Z2249⟩,⟨Z3323,Z6800,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7193 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5363 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z6268 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3842,Z7345,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1119 u24 24),Z4961,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1817 u103 103),(R (R Z5524 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),Z6426,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z470,Z4138,(R (R (R Z7471 u16 16) u80 80) u108 108),Z470⟩,⟨Z1309,Z5091,Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z5693,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),(R Z6640 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z565,Z4350,Z7603,Z565⟩,⟨Z1419,Z5221,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R Z6824 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,Z7216,(R u1 Z90 1)⟩,⟨Z936,Z4649,Z936,Z936⟩,⟨(R u93 Z1594 93),(R Z5403 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3874,(R (R Z7407 u16 16) u80 80),Z290⟩,⟨Z1144,Z4996,Z1144,Z1144⟩,⟨Z1833,(R (R Z5560 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u56 Z2792 56),(R Z6484 u24 24),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z497,Z4188,(R Z7503 u24 24),Z497⟩,⟨Z1344,(R (R Z5119 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2170,(R (R Z5762 u39 39) u103 103),Z2170,Z2170⟩,⟨(R u124 Z3087 124),Z6704,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z599,Z4430,(R Z7639 u24 24),Z599⟩,⟨(R u124 Z1455 124),Z5247,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R Z6849 u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,Z7034,(R u1 Z11 1)⟩,⟨Z696,(R (R Z4484 u39 39) u103 103),Z7694,Z696⟩,⟨(R u93 Z1493 93),Z5293,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z6188 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z141,Z3739,(R (R Z7294 u16 16) u80 80),Z141⟩,⟨Z997,(R (R Z4913 u39 39) u103 103),Z997,Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z383 72),Z4062,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u72 Z383 72)⟩,⟨Z1184,Z5042,Z1184,Z1184⟩,⟨(R Z1869 u108 108),(R (R Z5609 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2895 49),(R Z6542 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,(R Z4263 u84 84),Z7552,Z524⟩,⟨Z1370,(R (R Z5165 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2233,Z5968,Z2233,Z2233⟩,⟨(R u128 Z3242 128),(R (R Z6783 u16 16) u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7116 u24 24),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4527,(R Z7741 u108 108),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5341 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2492 49),Z6228,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3787,(R Z7320 u24 24),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z4939 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),(R (R Z5487 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),Z6388,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4096,(R (R Z7453 u16 16) u80 80),(R u1 Z414 1)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5075 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u102 Z1973 102),Z5658,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2987 124),Z6584,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z551,(R Z4311 u84 84),(R Z7581 u108 108),Z551⟩,⟨Z1406,(R Z5202 u84 84),Z1406,Z1406⟩,⟨Z2257,(R Z6004 u108 108),Z2257,Z2257⟩,⟨Z3327,Z6807,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z7197 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z905,(R (R Z4622 u39 39) u103 103),Z905,Z905⟩,⟨(R u29 Z1566 29),(R Z5368 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6278,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3848,Z7364,(R u72 Z275 72)⟩,⟨Z1125,(R (R Z4971 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1821,Z5531,Z1821,Z1821⟩,⟨Z2731,Z6440,Z2731,Z2731⟩⟩,⟨⟨Z476,Z4146,(R (R Z7480 u16 16) u80 80),Z476⟩,⟨Z1321,Z5096,Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z5711,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),(R Z6648 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z573,Z4374,(R Z7615 u108 108),Z573⟩,⟨Z1427,(R (R Z5227 u39 39) u103 103),Z1427,Z1427⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3380,Z6831,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,Z7224,(R u1 Z100 1)⟩,⟨Z944,Z4654,Z944,Z944⟩,⟨(R (R Z1627 u16 16) u24 24),Z5420,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2532 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3878,(R (R Z7412 u16 16) u80 80),Z300⟩,⟨Z1148,(R (R Z5004 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1837,Z5567,Z1837,Z1837⟩,⟨(R Z2813 u39 39),Z6498,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z501,Z4211,(R Z7508 u24 24),Z501⟩,⟨Z1349,Z5126,Z1349,Z1349⟩,⟨(R Z2183 u108 108),Z5773,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6752 u24 24),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4442,(R (R Z7645 u24 24) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6126,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R Z6863 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R (R Z7068 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z4490,(R Z7705 u108 108),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z5306,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6196,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z165,Z3759,(R (R Z7298 u16 16) u80 80),Z165⟩,⟨Z1004,Z4920,Z1004,Z1004⟩,⟨(R Z1734 u38 38),(R (R Z5456 u39 39) u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2590 49),(R Z6356 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z391 72),Z4074,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u72 Z391 72)⟩,⟨Z1193,Z5058,Z1193,Z1193⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5625 u39 39) u103 103),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2928 113),Z6552,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,(R Z4275 u84 84),(R Z7567 u24 24),Z531⟩,⟨Z1381,Z5172,Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z5976,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z6787 u16 16) u80 80),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R (R Z7173 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z776,(R (R Z4557 u39 39) u103 103),(R Z7769 u108 108),Z776⟩,⟨(R u93 Z1529 93),(R Z5346 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z6240,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7332 u24 24),(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),(R Z4947 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1791 u39 39),Z5494,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2652 u60 60),Z6396,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R (R Z7457 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1278,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1278,Z1278⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨Z3011,Z6594,Z3011,Z3011⟩⟩,⟨⟨Z557,Z4327,Z7585,Z557⟩,⟨Z1410,Z5209,Z1410,Z1410⟩,⟨(R Z2266 u60 60),Z6014,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3333,Z6813,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7202,(R u65 Z67 65)⟩,⟨Z926,(R (R Z4628 u39 39) u103 103),Z926,Z926⟩,⟨(R u93 Z1580 93),(R Z5376 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3854,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u102 Z282 102)⟩,⟨Z1134,Z4980,Z1134,Z1134⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6456 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z483,(R (R Z4160 u39 39) u103 103),(R Z7489 u24 24),Z483⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨Z2150,(R (R Z5727 u39 39) u103 103),Z2150,Z2150⟩,⟨Z3042,Z6664,Z3042,Z3042⟩⟩,⟨⟨Z580,Z4401,Z7620,Z580⟩,⟨Z1440,Z5234,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z6076 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,Z6835,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,Z7238,(R u1 Z104 1)⟩,⟨Z960,Z4672,Z960,Z960⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5426,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3882,(R (R Z7417 u16 16) u80 80),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1169 u24 24),Z5011,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,Z5580,Z1847,Z1847⟩,⟨(R Z2835 u120 120),Z6510,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z505,(R (R Z4224 u39 39) u103 103),Z7516,Z505⟩,⟨Z1353,Z5132,Z1353,Z1353⟩,⟨Z2187,(R (R Z5823 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6761,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z618,Z4448,(R Z7658 u24 24),Z618⟩,⟨(R u29 Z1475 29),Z5261,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),(R Z6142 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,Z6871,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z22 65)⟩,⟨Z741,Z4511,(R Z7715 u108 108),Z741⟩,⟨(R u29 Z1501 29),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6208 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z174 72),Z3763,(R (R Z7302 u16 16) u80 80),(R u72 Z174 72)⟩,⟨(R Z1014 u24 24),Z4926,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u102 Z1750 102),Z5463,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2603 113),Z6364,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4078,(R (R Z7441 u16 16) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1197,Z5062,Z1197,Z1197⟩,⟨(R u102 Z1957 102),Z5632,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 Z2952 62),Z6560,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z542,(R Z4288 u84 84),(R (R Z7571 u24 24) u108 108),Z542⟩,⟨Z1388,Z5186,Z1388,Z1388⟩,⟨Z2243,Z5986,Z2243,Z2243⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R (R Z7189 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4561,(R Z7797 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1552 u126 126),(R Z5353 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2507 113),Z6254,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3826,(R Z7338 u24 24),Z244⟩,⟨Z1105,Z4956,Z1105,Z1105⟩,⟨(R Z1812 u103 103),Z5514,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2681,Z6408,Z2681,Z2681⟩⟩,⟨⟨Z459,Z4120,(R (R Z7466 u16 16) u80 80),Z459⟩,⟨(R u93 Z1292 93),(R Z5087 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 (R u72 Z2069 72) 102),(R (R Z5686 u39 39) u103 103),(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,⟨(R Z3022 u60 60),(R Z6630 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z561,Z4344,(R Z7598 u108 108),Z561⟩,⟨Z1414,(R (R Z5214 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z6022,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R Z6820 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z7206,(R u65 Z71 65)⟩,⟨(R Z931 u84 84),(R (R Z4645 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3861,(R (R Z7403 u16 16) u80 80),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1140,Z4991,Z1140,Z1140⟩,⟨Z1829,Z5544,Z1829,Z1829⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6472 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z491,Z4168,Z7495,Z491⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨Z2157,Z5737,Z2157,Z2157⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6680,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4425,(R Z7635 u24 24),(R Z588 u16 16)⟩,⟨(R u124 Z1446 124),Z5240,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2325 109),Z6092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,Z6840,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3725,Z7244,(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z4708,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u128 Z1650 128),Z5433,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2556 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3886,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u72 Z331 72)⟩,⟨(R Z1173 u24 24),Z5020,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,Z5592,Z1854,Z1854⟩,⟨(R u56 Z2841 56),Z6520,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z509,Z4229,(R Z7532 u108 108),Z509⟩,⟨Z1357,Z5141,Z1357,Z1357⟩,⟨Z2193,Z5842,Z2193,Z2193⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6768,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4466,(R (R Z7667 u24 24) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5270,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6158,Z2382,Z2382⟩,⟨Z3467,(R (R Z6937 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z6964 u108 108),(R u1 Z4 1)⟩,⟨(R Z692 u16 16),(R (R Z4481 u39 39) u103 103),(R Z7682 u24 24),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3733,Z7288,(R u65 Z129 65)⟩,⟨Z991,Z4909,Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4054,(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z352 u103 103)⟩,⟨Z1180,Z5036,Z1180,Z1180⟩,⟨(R Z1865 u108 108),Z5602,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6534,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z518,Z4251,(R Z7548 u108 108),Z518⟩,⟨Z1365,Z5151,Z1365,Z1365⟩,⟨Z2209,Z5962,Z2209,Z2209⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,Z7096,(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R (R Z4523 u39 39) u103 103),Z7730,(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5334 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u128 Z2475 128),Z6222,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u72 Z185 72),Z3771,Z7311,(R u72 Z185 72)⟩,⟨(R u29 Z1056 29),Z4932,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1762,(R (R Z5481 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2614 113),Z6378,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z4092 u39 39) u103 103),(R (R Z7447 u16 16) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u72 Z1230 72),Z5068,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u102 Z1969 102),(R (R Z5655 u39 39) u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z2975 124),(R Z6576 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z547,(R Z4294 u84 84),(R Z7576 u24 24),Z547⟩,⟨Z1396,(R Z5198 u84 84),Z1396,Z1396⟩,⟨Z2251,Z5996,Z2251,Z2251⟩,⟨Z3324,Z6801,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R (R Z7194 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6270,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3843,(R Z7346 u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1121 u24 24),Z4965,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z6428,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z471,Z4140,(R (R (R Z7472 u16 16) u80 80) u108 108),Z471⟩,⟨Z1311,Z5092,Z1311,Z1311⟩,⟨(R u109 Z2115 109),Z5701,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3031 124),(R Z6642 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z567,Z4352,Z7606,Z567⟩,⟨Z1421,Z5223,Z1421,Z1421⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,(R Z6826 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,Z7217,(R u1 Z91 1)⟩,⟨Z941,Z4650,Z941,Z941⟩,⟨(R u93 Z1595 93),(R Z5407 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3875,(R (R Z7408 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1145,Z4997,Z1145,Z1145⟩,⟨Z1834,(R (R Z5561 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u56 Z2794 56),(R Z6488 u24 24),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z498,Z4202,(R (R Z7505 u24 24) u108 108),Z498⟩,⟨Z1345,Z5120,Z1345,Z1345⟩,⟨Z2171,(R (R Z5763 u39 39) u103 103),Z2171,Z2171⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6748,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z605,Z4431,(R Z7640 u24 24),Z605⟩,⟨(R u124 Z1458 124),(R (R Z5250 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6114,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3434,Z6850,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7051,(R u1 Z14 1)⟩,⟨Z714,Z4486,Z7695,Z714⟩,⟨(R u93 Z1494 93),Z5297,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6190,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z161,Z3741,(R (R (R Z7295 u16 16) u24 24) u80 80),Z161⟩,⟨Z998,Z4914,Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z385 72),Z4063,(R (R Z7434 u16 16) u80 80),(R u72 Z385 72)⟩,⟨Z1187,Z5046,Z1187,Z1187⟩,⟨(R Z1870 u108 108),Z5610,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2902 49),(R Z6544 u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z525,(R Z4266 u84 84),Z7554,Z525⟩,⟨Z1375,(R (R Z5166 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2235,(R (R Z5970 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u128 Z3245 128),(R (R Z6784 u16 16) u80 80),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7125,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4531,Z7742,(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5342 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2493 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,Z7321,(R u1 Z200 1)⟩,⟨(R u93 Z1077 93),(R Z4941 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z5488,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2626,Z6390,Z2626,Z2626⟩⟩,⟨⟨Z429,Z4098,(R (R (R Z7454 u16 16) u80 80) u108 108),Z429⟩,⟨Z1254,(R Z5076 u84 84),Z1254,Z1254⟩,⟨(R u102 Z1974 102),Z5662,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u124 Z2988 124),Z6586,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z554,(R Z4312 u84 84),Z7582,Z554⟩,⟨Z1407,(R Z5203 u84 84),Z1407,Z1407⟩,⟨Z2260,Z6006,Z2260,Z2260⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R Z7198 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z906,(R (R Z4623 u39 39) u103 103),Z906,Z906⟩,⟨(R u29 Z1567 29),(R Z5372 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6282,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3849,(R Z7370 u108 108),(R u72 Z276 72)⟩,⟨Z1128,Z4972,Z1128,Z1128⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨Z2734,Z6444,Z2734,Z2734⟩⟩,⟨⟨Z477,Z4152,(R (R Z7481 u16 16) u80 80),Z477⟩,⟨Z1322,Z5097,Z1322,Z1322⟩,⟨Z2133,Z5716,Z2133,Z2133⟩,⟨(R u124 Z3035 124),Z6656,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z574,(R (R Z4390 u39 39) u103 103),(R Z7616 u108 108),Z574⟩,⟨Z1430,Z5228,Z1430,Z1430⟩,⟨(R u109 Z2318 109),Z6066,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R Z6832 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z7225,(R u1 Z101 1)⟩,⟨Z955,Z4656,Z955,Z955⟩,⟨(R (R Z1628 u24 24) u64 64),Z5421,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3879,(R (R Z7414 u16 16) u80 80),Z314⟩,⟨Z1160,Z5005,Z1160,Z1160⟩,⟨Z1838,Z5571,Z1838,Z1838⟩,⟨Z2828,Z6500,Z2828,Z2828⟩⟩,⟨⟨Z502,Z4215,(R Z7510 u24 24),Z502⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨(R Z2184 u108 108),(R (R Z5817 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6753,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4443,(R (R Z7653 u24 24) u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1471 29),Z5257,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6130,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3456,(R Z6866 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R (R (R Z7070 u16 16) u24 24) u80 80),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4492,Z7710,(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5314 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6198,Z2435,Z2435⟩⟩,⟨⟨(R Z166 u8 8),Z3760,(R (R Z7299 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1005,Z4922,Z1005,Z1005⟩,⟨(R Z1735 u38 38),Z5457,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2591 49),Z6358,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4075,(R (R Z7438 u16 16) u80 80),(R u72 Z392 72)⟩,⟨Z1194,Z5059,Z1194,Z1194⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5626 u39 39) u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2933 113),Z6554,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,(R Z4276 u84 84),(R Z7568 u24 24),Z536⟩,⟨Z1382,Z5173,Z1382,Z1382⟩,⟨(R Z2239 u108 108),Z5978,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z6788 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7177,(R u1 Z37 1)⟩,⟨Z830,(R (R Z4558 u39 39) u103 103),Z7770,Z830⟩,⟨(R u93 Z1531 93),(R Z5347 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),Z6242,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R Z7334 u24 24),(R u65 Z227 65)⟩,⟨Z1091,(R Z4951 u84 84),Z1091,Z1091⟩,⟨Z1799,Z5498,Z1799,Z1799⟩,⟨(R u124 Z2662 124),(R Z6401 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4117,(R (R Z7459 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R Z5081 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2047 56),(R (R Z5680 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3016,Z6596,Z3016,Z3016⟩⟩,⟨⟨Z558,(R (R Z4338 u39 39) u103 103),Z7586,Z558⟩,⟨Z1411,Z5210,Z1411,Z1411⟩,⟨(R Z2268 u60 60),Z6016,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3335,Z6815,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7203 u24 24),(R u65 Z68 65)⟩,⟨Z927,(R (R Z4630 u39 39) u103 103),Z927,Z927⟩,⟨(R u93 Z1581 93),(R Z5377 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3855,(R (R Z7400 u16 16) u80 80),(R u102 Z283 102)⟩,⟨Z1135,(R (R Z4983 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨(R u62 Z2752 62),(R Z6460 u24 24),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z486,Z4162,Z7490,Z486⟩,⟨Z1329,Z5105,Z1329,Z1329⟩,⟨Z2151,(R (R Z5731 u39 39) u103 103),Z2151,Z2151⟩,⟨Z3043,Z6666,Z3043,Z3043⟩⟩,⟨⟨Z581,Z4420,Z7630,Z581⟩,⟨Z1442,Z5236,Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,Z6836,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z7239,(R u65 Z115 65)⟩,⟨Z962,Z4690,Z962,Z962⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5430,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3883,(R (R Z7419 u16 16) u80 80),(R Z326 u39 39)⟩,⟨(R Z1170 u24 24),(R (R Z5013 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,Z5587,Z1848,Z1848⟩,⟨(R (R Z2836 u103 103) u120 120),Z6512,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z506,Z4226,Z7517,Z506⟩,⟨Z1354,Z5133,Z1354,Z1354⟩,⟨(R Z2188 u108 108),(R (R Z5827 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6762,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4449,(R Z7661 u24 24),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5262,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6146,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3463,Z6881,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R (R Z7080 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z742,Z4512,(R Z7716 u108 108),Z742⟩,⟨(R u29 Z1502 29),(R Z5322 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6210,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3764,(R (R Z7303 u16 16) u80 80),Z176⟩,⟨(R Z1015 u24 24),Z4927,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u102 Z1751 102),(R (R Z5465 u39 39) u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2604 113),Z6366,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4079,(R (R Z7442 u16 16) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1198,Z5063,Z1198,Z1198⟩,⟨(R u102 Z1961 102),Z5633,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u62 Z2953 62),Z6562,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z543,(R Z4290 u84 84),(R Z7572 u24 24),Z543⟩,⟨Z1391,(R Z5193 u84 84),Z1391,Z1391⟩,⟨Z2244,Z5988,Z2244,Z2244⟩,⟨Z3319,(R Z6794 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R (R Z7190 u16 16) u24 24) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4563,(R Z7830 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3827,(R Z7339 u24 24),Z247⟩,⟨Z1114,(R (R Z4958 u39 39) u103 103),Z1114,Z1114⟩,⟨(R Z1813 u103 103),Z5516,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z460,Z4124,(R (R (R Z7468 u16 16) u80 80) u108 108),Z460⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 (R u72 Z2071 72) 102),Z5687,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R Z3023 u60 60),(R Z6632 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z562,Z4345,Z7600,Z562⟩,⟨Z1415,Z5215,Z1415,Z1415⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R Z6821 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3644,Z7212,Z87⟩,⟨(R Z932 u84 84),(R (R Z4646 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3866,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u72 Z287 72)⟩,⟨Z1141,Z4992,Z1141,Z1141⟩,⟨Z1830,Z5545,Z1830,Z1830⟩,⟨Z2787,(R Z6476 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z492,Z4172,Z7496,Z492⟩,⟨Z1336,Z5110,Z1336,Z1336⟩,⟨Z2158,Z5738,Z2158,Z2158⟩,⟨(R u124 Z3080 124),Z6692,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4426,(R (R Z7636 u24 24) u108 108),(R Z590 u16 16)⟩,⟨(R u124 Z1449 124),Z5241,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R Z6841 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3726,Z7245,(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z4904,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1653 u80 80),(R (R Z5435 u39 39) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z6329 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3923,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u72 Z332 72)⟩,⟨Z1175,(R (R Z5029 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1856,Z5593,Z1856,Z1856⟩,⟨(R u56 Z2843 56),Z6522,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z510,Z4230,Z7533,Z510⟩,⟨Z1358,Z5142,Z1358,Z1358⟩,⟨Z2197,Z5846,Z2197,Z2197⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6770,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4467,(R (R Z7668 u24 24) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5271,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6162,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,(R (R Z6941 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R (R Z6975 u24 24) u108 108),(R u1 Z7 1)⟩,⟨(R Z694 u16 16),(R (R Z4482 u39 39) u103 103),(R Z7685 u24 24),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z6180,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3735,Z7290,(R u65 Z130 65)⟩,⟨Z992,Z4910,Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5446 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4055,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u72 Z380 72)⟩,⟨Z1181,Z5037,Z1181,Z1181⟩,⟨(R Z1866 u108 108),Z5603,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6536,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z519,(R Z4261 u84 84),(R Z7549 u108 108),Z519⟩,⟨Z1368,Z5152,Z1368,Z1368⟩,⟨Z2211,Z5964,Z2211,Z2211⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R Z7107 u24 24),(R u65 Z28 65)⟩,⟨Z750,(R (R Z4524 u39 39) u103 103),Z7733,Z750⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5335 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6224,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3773,(R Z7313 u108 108),(R Z191 u84 84)⟩,⟨Z1065,Z4936,Z1065,Z1065⟩,⟨Z1765,(R (R Z5482 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6384,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z4094,(R (R Z7449 u16 16) u80 80),Z406⟩,⟨(R u72 Z1235 72),Z5072,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u102 Z1971 102),Z5656,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u124 Z2976 124),Z6578,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z548,(R Z4296 u84 84),Z7578,Z548⟩,⟨Z1400,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1400,Z1400⟩,⟨Z2253,Z6000,Z2253,Z2253⟩,⟨Z3325,Z6803,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z61,Z3617,(R (R (R Z7195 u16 16) u80 80) u108 108),Z61⟩,⟨Z883,Z4587,Z883,Z883⟩,⟨(R u29 Z1564 29),(R Z5366 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6272,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3845,Z7351,(R (R Z271 u8 8) u38 38)⟩,⟨Z1122,Z4968,Z1122,Z1122⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4143,(R (R Z7475 u16 16) u80 80),Z472⟩,⟨Z1316,(R (R Z5094 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3032 124),(R Z6644 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z568,Z4366,(R Z7613 u108 108),Z568⟩,⟨Z1424,Z5224,Z1424,Z1424⟩,⟨(R u109 Z2315 109),(R Z6056 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,(R Z6827 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,Z7218,(R u1 Z92 1)⟩,⟨Z942,Z4651,Z942,Z942⟩,⟨Z1604,(R Z5411 u84 84),Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3876,(R (R Z7409 u16 16) u80 80),(R u102 Z292 102)⟩,⟨Z1146,Z5001,Z1146,Z1146⟩,⟨Z1835,(R (R Z5565 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u56 Z2796 56),Z6494,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z499,Z4203,(R Z7506 u24 24),Z499⟩,⟨Z1347,Z5121,Z1347,Z1347⟩,⟨Z2179,(R (R Z5767 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z6749 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4438 u39 39) u103 103),(R Z7641 u24 24),(R Z612 u80 80)⟩,⟨(R Z1460 u84 84),Z5251,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2333 45),Z6116,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R Z6856 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R (R Z7053 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z718 u80 80),Z4487,(R Z7698 u108 108),(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),Z5298,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3756,(R (R Z7296 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z999,Z4915,Z999,Z999⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6350,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4070,(R (R Z7435 u16 16) u80 80),(R u72 Z386 72)⟩,⟨Z1190,Z5050,Z1190,Z1190⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨(R u113 Z2921 113),Z6546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,(R Z4270 u84 84),Z7561,Z529⟩,⟨Z1376,(R (R Z5167 u39 39) u103 103),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R (R Z5972 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3263,(R (R Z6785 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7126,(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4551,(R Z7748 u108 108),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7323,(R u1 Z206 1)⟩,⟨(R u93 Z1082 93),(R Z4942 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5489,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,Z6392,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z4099,(R (R Z7455 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),(R Z5077 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1975 102),(R (R Z5664 u39 39) u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2997 u126 126),Z6588,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z555,Z4317,Z7583,Z555⟩,⟨Z1408,(R Z5207 u84 84),Z1408,Z1408⟩,⟨(R Z2263 u60 60),Z6008,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3329,(R Z6811 u108 108),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R Z7199 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z907,(R (R Z4624 u39 39) u103 103),Z907,Z907⟩,⟨(R u29 Z1568 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6284,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3850,Z7386,(R u102 (R u72 Z277 72) 102)⟩,⟨Z1132,Z4973,Z1132,Z1132⟩,⟨Z1823,(R (R Z5534 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6450 u24 24),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z478,(R (R Z4158 u39 39) u103 103),(R (R Z7484 u16 16) u80 80),Z478⟩,⟨Z1323,Z5101,Z1323,Z1323⟩,⟨Z2136,(R (R Z5725 u39 39) u103 103),Z2136,Z2136⟩,⟨Z3037,Z6658,Z3037,Z3037⟩⟩,⟨⟨Z575,(R (R Z4392 u39 39) u103 103),Z7618,Z575⟩,⟨(R Z1437 u60 60),Z5229,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,Z6833,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R Z7227 u24 24),(R u1 Z102 1)⟩,⟨Z958,Z4670,Z958,Z958⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5423 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z317,Z3880,(R (R Z7415 u16 16) u80 80),Z317⟩,⟨Z1164,Z5006,Z1164,Z1164⟩,⟨Z1844,Z5572,Z1844,Z1844⟩,⟨Z2831,(R Z6506 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z503,(R (R Z4222 u39 39) u103 103),Z7513,Z503⟩,⟨Z1351,(R (R Z5130 u39 39) u103 103),Z1351,Z1351⟩,⟨(R Z2185 u108 108),(R (R Z5818 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6754,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4446,(R Z7654 u24 24),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5258,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6134,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,(R Z6867 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R (R Z7071 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z722,Z4496,(R Z7713 u108 108),Z722⟩,⟨(R u93 Z1499 93),(R Z5316 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2456 u64 64),Z6200,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z167 u8 8),Z3761,(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z167 u8 8)⟩,⟨Z1009,Z4923,Z1009,Z1009⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨Z2600,Z6360,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z395 72),Z4076,(R (R Z7439 u16 16) u80 80),(R u72 Z395 72)⟩,⟨Z1195,Z5060,Z1195,Z1195⟩,⟨(R u102 Z1951 102),(R (R Z5627 u39 39) u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2942,Z6556,Z2942,Z2942⟩⟩,⟨⟨Z539,(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7569 u24 24),Z539⟩,⟨Z1383,Z5177,Z1383,Z1383⟩,⟨(R Z2240 u108 108),Z5980,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R Z6789 u16 16) u80 80),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7181 u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4559 u39 39) u103 103),(R Z7776 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5351 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R Z6248 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R Z7335 u24 24),(R u65 Z232 65)⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨Z1800,Z5502,Z1800,Z1800⟩,⟨(R u124 Z2668 124),(R Z6404 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4118,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R Z5082 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R Z5681 u39 39) u103 103),(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨Z3018,(R Z6604 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z559,Z4342,(R Z7590 u108 108),Z559⟩,⟨Z1412,Z5211,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6018,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R Z6818 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7204,(R u65 Z69 65)⟩,⟨Z928,(R (R Z4631 u39 39) u103 103),Z928,Z928⟩,⟨(R u93 Z1582 93),(R Z5381 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R Z6298 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z284 72),Z3856,(R (R Z7401 u16 16) u80 80),(R u72 Z284 72)⟩,⟨Z1136,Z4985,Z1136,Z1136⟩,⟨Z1827,Z5541,Z1827,Z1827⟩,⟨(R u102 Z2770 102),(R Z6464 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z488,Z4164,Z7491,Z488⟩,⟨Z1330,(R (R Z5107 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2152,Z5732,Z2152,Z2152⟩,⟨Z3044,Z6668,Z3044,Z3044⟩⟩,⟨⟨Z585,Z4422,(R Z7633 u24 24),Z585⟩,⟨(R u124 Z1443 124),Z5237,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,Z6837,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R Z7241 u108 108),(R u65 Z116 65)⟩,⟨Z979,Z4691,Z979,Z979⟩,⟨(R u128 Z1641 128),Z5431,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2554 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3884,(R (R Z7420 u16 16) u80 80),(R u72 Z328 72)⟩,⟨(R Z1171 u24 24),Z5014,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1850,(R (R Z5590 u39 39) u103 103),Z1850,Z1850⟩,⟨(R (R Z2837 u103 103) u120 120),Z6516,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z507,Z4227,Z7519,Z507⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨Z2189,(R (R Z5831 u39 39) u103 103),Z2189,Z2189⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6764 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4450,(R Z7664 u24 24),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5263,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2362 109),Z6154,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3464,(R (R Z6917 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7083 u24 24),(R u65 Z24 65)⟩,⟨(R Z745 u16 16),Z4515,Z7724,(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5328 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6212,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z178 72),Z3765,(R (R Z7304 u16 16) u80 80),(R u72 Z178 72)⟩,⟨Z1042,(R (R Z4929 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1753,Z5466,Z1753,Z1753⟩,⟨(R u113 Z2605 113),Z6368,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z402 72),Z4083,(R (R Z7444 u16 16) u80 80),(R u72 Z402 72)⟩,⟨Z1199,(R (R Z5065 u39 39) u103 103),Z1199,Z1199⟩,⟨(R u102 Z1962 102),Z5637,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u62 Z2964 62),Z6564,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z544,(R Z4291 u84 84),(R Z7573 u24 24),Z544⟩,⟨Z1392,(R Z5194 u84 84),Z1392,Z1392⟩,⟨Z2246,Z5990,Z2246,Z2246⟩,⟨Z3320,Z6795,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7191 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4564,Z7838,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5356 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,Z3829,(R Z7341 u24 24),Z255⟩,⟨(R Z1117 u24 24),Z4959,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1814 u103 103),Z5521,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2688 49),Z6416,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z465,(R Z4128 u84 84),(R (R (R Z7469 u16 16) u80 80) u108 108),Z465⟩,⟨Z1304,Z5089,Z1304,Z1304⟩,⟨(R u72 Z2074 72),Z5688,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3024 u60 60),(R Z6636 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z563,Z4347,Z7601,Z563⟩,⟨Z1416,Z5216,Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6034,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3355,(R (R Z6822 u24 24) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7213,Z88⟩,⟨(R Z933 u84 84),(R (R Z4647 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1592 93),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3868,(R (R Z7405 u16 16) u80 80),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1142,(R (R Z4994 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1831,Z5550,Z1831,Z1831⟩,⟨(R u56 Z2789 56),(R Z6477 u24 24),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z495,Z4186,Z7498,Z495⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨Z2159,Z5742,Z2159,Z2159⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6694,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z593,Z4427,(R Z7637 u24 24),Z593⟩,⟨Z1451,Z5242,Z1451,Z1451⟩,⟨(R u109 Z2328 109),Z6102,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3430,Z6842,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,Z7246,(R u65 Z126 65)⟩,⟨(R Z985 u84 84),(R Z4905 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5436,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z3943 u39 39) u103 103),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u72 Z334 72)⟩,⟨Z1177,(R (R Z5030 u39 39) u103 103),Z1177,Z1177⟩,⟨Z1857,Z5597,Z1857,Z1857⟩,⟨(R u56 Z2846 56),Z6524,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z511,Z4231,Z7536,Z511⟩,⟨Z1359,Z5143,Z1359,Z1359⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨Z3211,Z6771,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4471,(R (R Z7671 u24 24) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5276,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6170,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3489,(R (R Z6944 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z6989,(R u1 Z9 1)⟩,⟨(R Z695 u16 16),(R (R Z4483 u39 39) u103 103),(R Z7690 u108 108),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),Z5292,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6184,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z139,Z3737,(R (R Z7293 u16 16) u80 80),Z139⟩,⟨Z993,Z4911,Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5447,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4058 u84 84),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u72 Z382 72)⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨(R Z1868 u108 108),Z5607,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6540,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z522,(R Z4262 u84 84),(R Z7550 u108 108),Z522⟩,⟨Z1369,Z5156,Z1369,Z1369⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨(R Z3237 u61 61),(R (R Z6782 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R Z7112 u24 24),(R u65 Z30 65)⟩,⟨Z767,Z4525,(R Z7734 u108 108),Z767⟩,⟨(R u29 Z1508 29),(R Z5340 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6226,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3774,Z7318,Z194⟩,⟨(R u93 Z1070 93),(R Z4937 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1785,(R (R Z5483 u39 39) u103 103),Z1785,Z1785⟩,⟨(R u113 Z2616 113),Z6386,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,(R (R Z7451 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u72 Z1241 72),(R Z5074 u84 84),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u102 Z1972 102),Z5657,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2986 124),Z6580,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z550,(R Z4310 u84 84),Z7579,Z550⟩,⟨Z1403,(R Z5201 u84 84),Z1403,Z1403⟩,⟨Z2255,(R Z6002 u108 108),Z2255,Z2255⟩,⟨Z3326,(R Z6806 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R (R Z7196 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z894,(R (R Z4621 u39 39) u103 103),Z894,Z894⟩,⟨(R u29 Z1565 29),(R Z5367 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6276,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3847,(R Z7363 u108 108),(R (R Z273 u8 8) u38 38)⟩,⟨Z1124,Z4969,Z1124,Z1124⟩,⟨Z1820,Z5527,Z1820,Z1820⟩,⟨(R u113 Z2720 113),Z6436,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z4144,(R (R Z7477 u16 16) u80 80),Z475⟩,⟨Z1317,Z5095,Z1317,Z1317⟩,⟨(R u109 Z2121 109),Z5710,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),(R Z6646 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z569,Z4373,(R Z7614 u108 108),Z569⟩,⟨Z1425,Z5225,Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6058,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z6830,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R Z7220 u108 108),(R u1 Z99 1)⟩,⟨Z943,Z4652,Z943,Z943⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3877,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u102 Z293 102)⟩,⟨Z1147,Z5002,Z1147,Z1147⟩,⟨Z1836,Z5566,Z1836,Z1836⟩,⟨Z2802,Z6496,Z2802,Z2802⟩⟩,⟨⟨Z500,Z4206,(R Z7507 u24 24),Z500⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z2182,Z5768,Z2182,Z2182⟩,⟨(R u124 Z3093 124),Z6751,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4439 u39 39) u103 103),(R Z7643 u24 24),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5252,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6124 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3452,Z6857,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R Z7056 u24 24),(R u1 Z16 1)⟩,⟨(R Z719 u80 80),Z4488,Z7702,(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5302,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6194,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3758,(R (R Z7297 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1003,Z4916,Z1003,Z1003⟩,⟨(R Z1733 u38 38),Z5454,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2589 49),Z6352,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z389 72),Z4071,(R (R Z7436 u16 16) u80 80),(R u72 Z389 72)⟩,⟨Z1192,(R Z5057 u84 84),Z1192,Z1192⟩,⟨(R (R Z1894 u38 38) u39 39),Z5616,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2927 113),Z6548,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,(R Z4274 u84 84),Z7564,Z530⟩,⟨Z1380,(R (R Z5171 u39 39) u103 103),Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z5974,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7170,Z35⟩,⟨(R Z774 u80 80),Z4552,Z7763,(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5345 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),Z6238,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3797,(R Z7325 u108 108),(R u1 Z207 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4944 u39 39) u84 84) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5493,Z1789,Z1789⟩,⟨(R u56 Z2647 56),Z6394,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R (R Z7456 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R u29 Z1266 29),(R Z5078 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u102 Z1976 102),Z5666,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2999,Z6592,Z2999,Z2999⟩⟩,⟨⟨Z556,Z4320,Z7584,Z556⟩,⟨Z1409,Z5208,Z1409,Z1409⟩,⟨(R Z2265 u60 60),Z6012,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3331,Z6812,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R Z7200 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z908,(R (R Z4627 u39 39) u103 103),Z908,Z908⟩,⟨(R u29 Z1569 29),(R Z5375 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6286,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3852,(R (R Z7398 u16 16) u80 80),Z281⟩,⟨Z1133,Z4974,Z1133,Z1133⟩,⟨Z1824,Z5535,Z1824,Z1824⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6452 u24 24),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z481,(R (R Z4159 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z481⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨Z2139,(R (R Z5726 u39 39) u103 103),Z2139,Z2139⟩,⟨Z3038,Z6660,Z3038,Z3038⟩⟩,⟨⟨Z579,Z4393,Z7619,Z579⟩,⟨(R Z1439 u60 60),Z5230,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2320 109),(R Z6074 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3408,Z6834,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z7236 u24 24),(R u1 Z103 1)⟩,⟨Z959,Z4671,Z959,Z959⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5424,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3881,(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R Z322 u8 8) u39 39)⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z1845,Z5576,Z1845,Z1845⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6508 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z504,(R (R Z4223 u39 39) u103 103),(R Z7515 u108 108),Z504⟩,⟨Z1352,Z5131,Z1352,Z1352⟩,⟨(R Z2186 u108 108),(R (R Z5822 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6757 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4447,(R Z7655 u24 24),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6136,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3460,Z6869,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R (R Z7073 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z724,Z4510,(R Z7714 u108 108),Z724⟩,⟨Z1500,(R Z5317 u84 84),Z1500,Z1500⟩,⟨(R Z2457 u16 16),(R Z6206 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u72 Z172 72),Z3762,(R (R Z7301 u16 16) u80 80),(R u72 Z172 72)⟩,⟨(R Z1010 u24 24),Z4925,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u102 Z1749 102),Z5459,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2602 113),Z6362,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z398 72),Z4077,(R (R Z7440 u16 16) u80 80),(R u72 Z398 72)⟩,⟨Z1196,Z5061,Z1196,Z1196⟩,⟨(R u102 Z1956 102),(R (R Z5631 u39 39) u103 103),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2946,Z6558,Z2946,Z2946⟩⟩,⟨⟨Z541,(R Z4286 u84 84),(R Z7570 u24 24),Z541⟩,⟨Z1386,Z5178,Z1386,Z1386⟩,⟨Z2241,(R Z5984 u24 24),Z2241,Z2241⟩,⟨Z3317,(R (R Z6791 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R (R Z7188 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4560 u39 39) u103 103),Z7785,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5352 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6250,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R (R Z7336 u24 24) u108 108),(R u65 Z233 65)⟩,⟨Z1101,Z4955,Z1101,Z1101⟩,⟨Z1811,(R (R Z5513 u39 39) u103 103),Z1811,Z1811⟩,⟨(R (R Z2677 u84 84) u120 120),Z6406,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z455,Z4119,(R (R Z7462 u16 16) u80 80),Z455⟩,⟨(R u93 Z1287 93),(R Z5083 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2067 102),(R (R Z5682 u39 39) u103 103),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z3020 u60 60),Z6624,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z560,Z4343,Z7597,Z560⟩,⟨Z1413,Z5212,Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z6020,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R Z6819 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,Z7205,(R u65 Z70 65)⟩,⟨(R Z930 u84 84),(R (R Z4632 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1583 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3857,(R (R Z7402 u16 16) u80 80),(R u72 Z285 72)⟩,⟨Z1139,Z4986,Z1139,Z1139⟩,⟨Z1828,(R (R Z5543 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u102 Z2779 102),(R (R Z6468 u24 24) u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z489,Z4165,(R Z7494 u108 108),Z489⟩,⟨Z1333,Z5108,Z1333,Z1333⟩,⟨Z2156,Z5733,Z2156,Z2156⟩,⟨Z3051,Z6676,Z3051,Z3051⟩⟩,⟨⟨(R Z586 u16 16),Z4423,(R Z7634 u24 24),(R Z586 u16 16)⟩,⟨Z1445,(R (R Z5239 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z6090,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3420,Z6839,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,Z7243,(R u65 Z117 65)⟩,⟨Z980,Z4692,Z980,Z980⟩,⟨(R u128 Z1647 128),Z5432,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2555 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3885,(R (R Z7421 u16 16) u80 80),(R u72 Z329 72)⟩,⟨(R Z1172 u24 24),Z5015,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1851,Z5591,Z1851,Z1851⟩,⟨(R (R Z2838 u103 103) u120 120),Z6518,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z508,Z4228,(R Z7524 u108 108),Z508⟩,⟨Z1356,(R (R Z5140 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2191,Z5838,Z2191,Z2191⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6767 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4452,(R Z7665 u24 24),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6156,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3465,(R (R Z6932 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7088 u108 108),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),(R (R Z4521 u39 39) u103 103),Z7727,(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5330 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6218,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z180 72),Z3767,(R (R Z7305 u16 16) u80 80),(R u72 Z180 72)⟩,⟨(R u29 Z1044 29),Z4930,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1755 102),Z5467,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2612 113),(R Z6374 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4090 u39 39) u103 103),(R (R Z7445 u16 16) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1200,Z5066,Z1200,Z1200⟩,⟨(R u102 Z1963 102),Z5638,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u62 Z2965 62),Z6572,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z545,(R Z4292 u84 84),(R Z7574 u24 24),Z545⟩,⟨Z1394,(R Z5196 u84 84),Z1394,Z1394⟩,⟨Z2247,Z5992,Z2247,Z2247⟩,⟨Z3321,(R Z6799 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R (R Z7192 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4567,Z7849,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5358 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R Z6266 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z264,Z3830,Z7344,Z264⟩,⟨(R Z1118 u24 24),Z4960,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R Z6424 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,Z4132,(R (R (R Z7470 u16 16) u80 80) u108 108),Z466⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z5692,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3028 124),(R Z6638 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,Z4349,Z7602,Z564⟩,⟨Z1418,Z5217,Z1418,Z1418⟩,⟨(R (R u45 Z2312 45) u61 61),Z6036,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3357,(R Z6823 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R Z7215 u24 24),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4648 u39 39) u103 103),Z934,Z934⟩,⟨(R u93 Z1593 93),(R Z5398 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3873,(R (R Z7406 u16 16) u80 80),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1143,Z4995,Z1143,Z1143⟩,⟨Z1832,(R (R Z5559 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u56 Z2791 56),(R Z6480 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z496,Z4187,(R Z7501 u24 24),Z496⟩,⟨Z1343,Z5115,Z1343,Z1343⟩,⟨Z2161,(R (R Z5761 u39 39) u103 103),Z2161,Z2161⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6696,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z594,Z4428,(R Z7638 u24 24),Z594⟩,⟨(R u124 Z1452 124),Z5246,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,Z6106,Z2329,Z2329⟩,⟨Z3432,Z6848,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3730,Z7255,(R u65 Z127 65)⟩,⟨(R Z986 u84 84),Z4906,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5438,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z6332 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z340,Z3947,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z340⟩,⟨Z1178,(R (R Z5031 u39 39) u103 103),Z1178,Z1178⟩,⟨Z1860,(R (R Z5600 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u56 Z2852 56),Z6526,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z512,Z4236,Z7537,Z512⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨Z2199,Z5956,Z2199,Z2199⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6772 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4472,(R Z7673 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6172,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3493,(R Z6952 u108 108),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38276 ok38276)
