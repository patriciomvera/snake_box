import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s36945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293463) (lf 8560118002699601379364) (lf 57349)) (node (lf 101715094462601) (lf 12215148598) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 6715389548831227346974) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 1071941932995690510) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229469349) (lf 6641539514444890226704) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 7527091329569755938856) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 891820488761327684) (lf 17248821471) (lf 17248821471))) (node (node (lf 7527046286980976582788) (lf 819744752043212816) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1400875) (lf 8264852997332330070040) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 7822239238048180518958) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 135249326424076) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 1008893184392585246) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362444817) (lf 6641539521041959993372) (lf 4362444817) (lf 4362444817)) (node (lf 15034056848) (lf 954868679756595264) (lf 15034056848) (lf 15034056848)) (node (lf 1103514964915290292) (lf 9002983967960930648086) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335435) (lf 3227941) (lf 9445777892120896274470) (lf 1335435)) (node (lf 221203) (lf 1008918473160097859) (lf 221203) (lf 221203)) (node (lf 35737953542185) (lf 7822230222052832739358) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 882790749182656534) (lf 1810635) (lf 1810635))) (node (node (lf 9731907717) (lf 3490139) (lf 9731907717) (lf 9731907717)) (node (lf 127005338443943) (lf 6715389541134645952528) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 8265105207707556298792) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1071975468972752984) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 878296495538143256) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315234829) (lf 774702704026288152) (lf 7315234829) (lf 7315234829)) (node (lf 1777801) (lf 11677581358) (lf 1777801) (lf 1777801)) (node (lf 893029) (lf 140747018862606) (lf 893029) (lf 893029))) (node (node (lf 47832447000599) (lf 11275624488) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308920467) (lf 92369446043676) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 14362001486) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001711) (lf 129753513033766) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 9463472261) (lf 3211577) (lf 9003083094431732973676) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 14228676692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992488) (lf 8265060166213724373022) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820701) (lf 15838576667) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 3825541159) (lf 819734302253563920) (lf 3825541159) (lf 3825541159)) (node (lf 140750441922748) (lf 8264952087519248678956) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956877) (lf 774708756574732316) (lf 9731956877) (lf 9731956877)) (node (lf 1433647) (lf 7527082313574408159256) (lf 1433647) (lf 1433647)) (node (lf 12249052438445024641036) (lf 105565196386356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449731119) (lf 7305658332095684329492) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782161559) (lf 954870334929666092) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 6715425576528734748700) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1044920334828765192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 140750642741316) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 352291) (lf 7822104113566684741648) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 8264916056523206393896) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 828753601303609382) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168335525) (lf 6641530511643681980440) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940565910645915652) (lf 963864884029276204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 9002749773083725561864) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004497941) (lf 774708756708950046) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071952929991475342) (lf 7822338305145354944536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 105565330604086) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 129752439291926) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 878301994975412276) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772698647) (lf 112160655638556) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1062934733606715404) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178761) (lf 135255500439656) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 8560262117887677497380) (lf 548883)) (node (lf 119307280490633) (lf 105558351306816) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 94568603549726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 738675560972320788) (lf 15101272277) (lf 15101272277))) (node (node (lf 9739988966106397196292) (lf 3424597) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6641602578041397330052) (lf 7822131135164449013776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 864783492666884136) (lf 12685058205) (lf 12685058205)) (node (lf 17248821465) (lf 1071964473856475204) (lf 17248821465) (lf 17248821465))) (node (node (lf 43432789811215) (lf 918813493921603600) (lf 43432789811215) (lf 43432789811215)) (node (lf 11611234443) (lf 6641584554839210524696) (lf 11611234443) (lf 11611234443)) (node (lf 14564253893) (lf 7527136368864564609070) (lf 14564253893) (lf 14564253893)) (node (lf 1621353597059760168) (lf 8707908114877520871436) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 117108525670533) (lf 774711505823563816) (lf 117108525670533) (lf 117108525670533)) (node (lf 532521) (lf 7895918118056491204636) (lf 532521) (lf 532521)) (node (lf 14430150867) (lf 7896161332227578953792) (lf 14430150867) (lf 14430150867)) (node (lf 1684411689229664342) (lf 101166076067876) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 9076689898154307928120) (lf 7158066364012550996100)) (node (lf 1269899) (lf 13691805772) (lf 1269899) (lf 1269899)) (node (lf 11511025036863824265240) (lf 7084369466302363254814) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826971) (lf 1098963531296833558) (lf 1826971) (lf 1826971))) (node (node (lf 92919001391241) (lf 3408225) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 6715398548333900709904) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564855) (lf 6715398563727063498796) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1062977065811017832) (lf 1925315) (lf 1925315))) (node (node (lf 711647915559436422) (lf 864780748853870616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739125925) (lf 94568200896536) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 8559964871516177481748) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371463) (lf 810742501865848876) (lf 47830836371463) (lf 47830836371463)) (node (lf 29140480991253) (lf 7527046286976412385308) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 123159664394326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248936127) (lf 108863999754296) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845361676440) (lf 10603839518) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305045) (lf 16510050422) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559947) (lf 3252619) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999399) (lf 7822284257551779889168) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 7896026213243641315372) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 9445408580458776805384) (lf 15906709733) (lf 15906709733))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 98966247473176) (lf 7449468967) (lf 7449468967)) (node (lf 13758980237) (lf 963869282075787316) (lf 13758980237) (lf 13758980237)) (node (lf 7449976937) (lf 9002839851673342902292) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615985488007) (lf 11544059948) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025317) (lf 98966515908636) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1107970729612066824) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 130855172161606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (node (lf 1400995) (lf 5829873768000938803216) (lf 1400995) (lf 1400995)) (node (lf 855787295240175770) (lf 7084333443002902364200) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321375) (lf 1044926383417786406) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293082253) (lf 878285499884830736) (lf 95118293082253) (lf 95118293082253)) (node (lf 128105521160359) (lf 702645109988229144) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758931077) (lf 116559775957036) (lf 13758931077) (lf 13758931077)) (node (lf 7449927751) (lf 8707691939896383438856) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190509573) (lf 878300893987373086) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362461229) (lf 963853888912998424) (lf 4362461229) (lf 4362461229)) (node (lf 52232104501263) (lf 963870381587415094) (lf 52232104501263) (lf 52232104501263)) (node (lf 16309182643) (lf 140747555733526) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846103) (lf 918841538447507508) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638307581975) (lf 8265096193911231774748) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1153006726154289164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 135255768875116) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 9003074047650059616292) (lf 1204357)) (node (lf 972861642219094152) (lf 12886237248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 783713201815928862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 972862741596012564) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9740061028098951421956) (lf 3473751) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8412526040113556504708) (lf 6715371526736136437776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 8265060171711282511912) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 972886381565771846) (lf 942147) (lf 942147))) (node (node (lf 43433863536651) (lf 954842291477438480) (lf 43433863536651) (lf 43433863536651)) (node (lf 15771984011) (lf 7822176175558769311768) (lf 15771984011) (lf 15771984011)) (node (lf 1630345) (lf 8265006131814288850990) (lf 1630345) (lf 1630345)) (node (lf 16040960235) (lf 82472901722126) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 819747494782369827) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 6420223628153316507676) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 117660629778496) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 129753378816036) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 9445831945212029468728) (lf 2483101701)) (node (lf 10478164998020038606860) (lf 117660831105102) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719529) (lf 7527136360068471586846) (lf 106115288719529) (lf 106115288719529)) (node (lf 999920077649821850) (lf 12349300792) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 7895990169053459496976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 1071986464089030764) (lf 1597603) (lf 1597603))) (node (node (lf 783713206178758790) (lf 954852741401444376) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 7527055291976643887128) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 7822239241346715402292) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233580) (lf 118757188632596) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87421443301523) (lf 864785690951942188) (lf 87421443301523) (lf 87421443301523)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 698140414741495816) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753998954686) (lf 130854232637496) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 122606218043535) (lf 5829855753602429288464) (lf 122606218043535) (lf 122606218043535)) (node (lf 516123) (lf 123155906297886) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 882795697320525860) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766629) (lf 9664315408) (lf 7046766629) (lf 7046766629)) (node (lf 1614019) (lf 7896071249239915102252) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 108860778528776) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 85767142006812) (lf 12013707411) (lf 12013707411)) (node (lf 96218744414351) (lf 8264961083723387158552) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 116560312827956) (lf 14832738501) (lf 14832738501)) (node (lf 8657936489) (lf 9003056024455457079316) (lf 8657936489) (lf 8657936489))) (node (node (lf 6715326495144419672198) (lf 819750800632234030) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6936804533563976614036) (lf 8264961085922410414108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 698140415009931276) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 6641530507245635469328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575901) (lf 95668786282536) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1107976778201088038) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 878294295977984016) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104447385737) (lf 6346391613663047041048) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 6715425586424339398702) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 9003074032256896827400) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190675) (lf 864777994370547742) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154452497) (lf 8265096191712208519192) (lf 3154452497) (lf 3154452497)) (node (lf 12322920480632667160590) (lf 8265105215404137693238) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852679221) (lf 7231871356900223533078) (lf 7852679221) (lf 7852679221))) (node (node (lf 48932092846089) (lf 1008905279020490804) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104703966975552176150) (lf 6346436652957855711262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 738675560569667598) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 140753461313646) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 7969885243834116915238) (lf 1204359)) (node (lf 972878684850651272) (lf 954875276826345539) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339772813337) (lf 95668115193886) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 1098963531162615828) (lf 778315) (lf 778315))) (node (node (lf 92919001325703) (lf 3359067) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811084653856798556166) (lf 7895963147455695224848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309023) (lf 1008898681950814248) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1098987171132375110) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 9664225296) (lf 87420906365067) (lf 87420906365067)) (node (lf 7315234859) (lf 6641602569237720039448) (lf 7315234859) (lf 7315234859)) (node (lf 1908933) (lf 112161863598126) (lf 1908933) (lf 1908933)) (node (lf 16040943787) (lf 129751902421006) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 954870334661230632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 756690504540028956) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 116561923440716) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711438234930479196) (lf 101166210285606) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 9003056051943247773766) (lf 4630618117)) (node (lf 846763051944411276) (lf 1008922871206674499) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703129) (lf 8265006123018195828766) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 13288824902) (lf 794717) (lf 794717))) (node (node (lf 80396297311661228071944203) (lf 3211625) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 2751782949) (lf 7822230214356251344912) (lf 2751782949) (lf 2751782949)) (node (lf 141300197728441) (lf 7084360466799689891884) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 1108019659154571380) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973577) (lf 13087473688) (lf 1140973577) (lf 1140973577)) (node (lf 1062944631225090188) (lf 8264925054926368129048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 864790089736650804) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307430383788) (lf 135249863294996) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 100615985504407) (lf 94563234840611) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 828747552714588168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1056865) (lf 118760409858116) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459918) (lf 6641512492847125954576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 7527046293573482151976) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1062939682415673380) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825541129) (lf 5829873772398985314328) (lf 3825541129) (lf 3825541129)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161436819) (lf 10469531676) (lf 14161436819) (lf 14161436819)) (node (lf 131404458746023) (lf 7822284261949826400280) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738445) (lf 7527136373262611120182) (lf 14832738445) (lf 14832738445)) (node (lf 1657395038999380072) (lf 101165136543766) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 7896026205551489900678) (lf 1008901984982138926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857884217955877012) (lf 8265006121918684200988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 882790748511567884) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 135254426697816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 85771570872336) (lf 99517413531813) (lf 99517413531813)) (node (lf 499765) (lf 7896017203845363302440) (lf 499765) (lf 499765)) (node (lf 1585337444088922204) (lf 1044936279022436408) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 7526974222789667537028) (lf 783715955024183312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 7084261376612771282968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 56630151012359) (lf 98967723868206) (lf 56630151012359) (lf 56630151012359)) (node (lf 15638257831) (lf 118756651761676) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 107212987547678) (lf 117110136283283) (lf 117110136283283)) (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (node (lf 1843405) (lf 7822338327135587500096) (lf 1843405) (lf 1843405)) (node (lf 134705544077493) (lf 7969822184643240591382) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028832560971784) (lf 100060793061411) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091751) (lf 756691604051656734) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 891797947900542990) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408145) (lf 6789149506826970382372) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3326231) (lf 9445561718239270469668) (lf 90117)) (node (lf 119307280507017) (lf 12214362166) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968418967) (lf 7084324430306089467934) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272279) (lf 1107970730014720014) (lf 15101272279) (lf 15101272279))) (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 7084261372214724771856) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 819747496393097256) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 972885282054144068) (lf 15101305049) (lf 15101305049))) (node (node (lf 1171471) (lf 864780748316999696) (lf 1171471) (lf 1171471)) (node (lf 3154485291) (lf 86871619387416) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 7896026214343152943150) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 140746884644876) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 10940039198) (lf 117108257235077) (lf 117108257235077)) (node (lf 532525) (lf 6715326497336932417564) (lf 532525) (lf 532525)) (node (lf 1728595) (lf 963875879145553984) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 8781713111068560949270) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597579) (lf 3309861) (lf 8781713119864653971494) (lf 1597579)) (node (lf 1286299) (lf 1008918479804039244) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 7896017198347805163550) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 891797948437413910) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3539291) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707719) (lf 7084324422609508073488) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581247) (lf 117659019165736) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1098997066737025112) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 783715955561054232) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 1908873) (lf 7896161322331974303790) (lf 1908873) (lf 1908873)) (node (lf 893005) (lf 9445561706144642564110) (lf 893005) (lf 893005))) (node (node (lf 30238650327059) (lf 13087604776) (lf 30238650327059) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 6420241642551826022428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 15033172046) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001695) (lf 130853024677926) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 9445804952201567518828) (lf 10000343173)) (node (lf 1302559) (lf 14362632278) (lf 1302559) (lf 1302559)) (node (lf 864792845495992472) (lf 112160789856286) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761933) (lf 15838961772) (lf 761933) (lf 761933))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 2751782921) (lf 100065222246416) (lf 2751782921) (lf 2751782921)) (node (lf 140750441922744) (lf 98967589650476) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 9002677715489687502856) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956873) (lf 878296495806578716) (lf 9731956873) (lf 9731956873)) (node (lf 3154468903) (lf 810731501045317656) (lf 3154468903) (lf 3154468903)) (node (lf 12249124504285601153036) (lf 7896125296833490157620) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 8560036929110215540756) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 963877534184423468) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 810733700068573212) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1062934733338279944) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248813248) (lf 118760544075846) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 7895891089861657165840) (lf 417827) (lf 417827)) (node (lf 1466539) (lf 94569274638376) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 882796796832153638) (lf 6375989279) (lf 6375989279))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 6715317487938654404632) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 1008900880974069804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 9445471630853560107016) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 774706001822973982) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176664260750) (lf 7896125281440327368728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 7896125297933001785398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 130851950936086) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346069) (lf 864790095440904244) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424767508519) (lf 963856087936253980) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1071941932861472780) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 140753058660456) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 9445705833427346587684) (lf 77978150488493595035746308)) (node (lf 119309428007061) (lf 954868679756505152) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 6641611579735509680158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 747682760227078164) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9740061023700435124228) (lf 3359063) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113757855906) (lf 86871082516496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12684992669) (lf 8265006128515753967656) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 1098986071620747332) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 43433863553039) (lf 918841536031588368) (lf 43433863553039) (lf 43433863553039)) (node (lf 15772000427) (lf 6715371531134182948888) (lf 15772000427) (lf 15772000427)) (node (lf 15637995717) (lf 864786791201767470) (lf 15637995717) (lf 15637995717)) (node (lf 15638257833) (lf 8781713105571002810380) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136348821) (lf 878296496611885096) (lf 117110136348821) (lf 117110136348821)) (node (lf 335889) (lf 8264852999531353325596) (lf 335889) (lf 335889)) (node (lf 16309199059) (lf 8265096213702441074752) (lf 16309199059) (lf 16309199059)) (node (lf 1684411689229664310) (lf 107763145932836) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8707836081472738623544) (lf 1089541)) (node (lf 1286173) (lf 116553870327875) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 7822239229252087496734) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 1153006726825377814) (lf 1728715) (lf 1728715))) (node (node (lf 10268844169) (lf 3440993) (lf 10268844169) (lf 10268844169)) (node (lf 127005338427527) (lf 7084333429808762830864) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819226783) (lf 7084333445201925619756) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1071984265065775208) (lf 1925283) (lf 1925283))) (node (node (lf 783705509597364358) (lf 918817891968114712) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130303739125901) (lf 6641611576436974796824) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 7084369478396991160372) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 101165002326036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 810742495423397932) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987412501) (lf 774704903049543708) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 698134917183275016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577847519) (lf 118759604551736) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516157) (lf 116558836432926) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 17181139072) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241161) (lf 8265006115321614434320) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 90169080578056) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 878307490923020316) (lf 1543675923) (lf 1543675923)) (node (lf 7449468943) (lf 7084369463003828371480) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 1008905279020580916) (lf 130305886871749) (lf 130305886871749)) (node (lf 909421) (lf 9002893894868871446548) (lf 909421) (lf 909421))) (node (node (lf 118208171532423) (lf 11543273516) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702591025301) (lf 7527091322972686172188) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 1153006725885853704) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 134153707094086) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 783718699374067752) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1062940781927301158) (lf 1827031) (lf 1827031))) (node (node (lf 112710479126669) (lf 878287698908119056) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402121) (lf 8264843990133075312664) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369674949) (lf 8265105209906579554348) (lf 15369674949) (lf 15369674949)) (node (lf 7449927719) (lf 9003056017858387312648) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154485265) (lf 1008889885857792024) (lf 3154485265) (lf 3154485265)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 1108019665060905138) (lf 6125057705276382412822) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 31337759285257) (lf 954862087988478004) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424633159703) (lf 116558702215196) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 698139315632504846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457291) (lf 140753327095916) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 9445795905419894161444) (lf 1335429)) (node (lf 972878684850667668) (lf 12885450816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1515577) (lf 7822203200455068467230) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1044920335634071572) (lf 778333) (lf 778333))) (node (node (lf 84122371432583) (lf 3178841) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 112161460944936) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 954870333050617872) (lf 43433863667727) (lf 43433863667727)) (node (lf 8633859947400709554314) (lf 8264898033328603856920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143175) (lf 105564793733166) (lf 15638143175) (lf 15638143175)) (node (lf 15906726091) (lf 91268994875406) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 878307491728326696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 6641584557038233780252) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 123158187999296) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 134151425392676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 85837127663780156267462668) (lf 123151745400899) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719513) (lf 864777995108745246) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 13153894427) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 8486322021408760414342) (lf 95667175669776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8657575993) (lf 8264925065921484406828) (lf 8657575993) (lf 8657575993)) (node (lf 8929278100447367282850) (lf 1099008061853302892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 963877532842246168) (lf 1187857) (lf 1187857)) (node (lf 130304812884109) (lf 783709903281045528) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772246155) (lf 7896026217641687826484) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 127553281785876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834835) (lf 878307491996762156) (lf 100615582834835) (lf 100615582834835)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 10402988040) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753462083774) (lf 135252279214136) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 855771350710796430) (lf 6198790635077291409424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11584834534455200006170) (lf 6641602578033813061672) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832738461) (lf 891802896575283236) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31338833158153) (lf 116557896908816) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 118756383326216) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 14161191059) (lf 14161191059)) (node (lf 131403384971431) (lf 100065759117336) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480325) (lf 8265105214304626065460) (lf 15906480325) (lf 15906480325)) (node (lf 893033) (lf 9003074038853966594068) (lf 893033) (lf 893033))) (node (node (lf 7895918115861830975622) (lf 864786796906020910) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 100066027552796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 10403020812) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3326211) (lf 129756868477016) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 6715317483540607893520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532541) (lf 6715425583125804515368) (lf 532541) (lf 532541)) (node (lf 12987084341976450695256) (lf 1153012774474874918) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 112711552835717) (lf 774698303698001936) (lf 112711552835717) (lf 112711552835717)) (node (lf 128105521160329) (lf 6420178589958019465240) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 810743595673223214) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235091) (lf 918821190502998046) (lf 117108257235091) (lf 117108257235091)) (node (lf 385065) (lf 116558433779736) (lf 385065) (lf 385065)) (node (lf 12322920488879339945998) (lf 117659958689846) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852433461) (lf 7305658333195195957270) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573028832560988180) (lf 12080930868) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407757334) (lf 6420223629252828135454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 747682759824424974) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 135256305746036) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 8560262118987189125158) (lf 1335431)) (node (lf 1269787) (lf 954875284275494988) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 7084360459103108497438) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765570287955020955674) (lf 10403102742) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 10268778631) (lf 3391835) (lf 10268778631) (lf 10268778631)) (node (lf 88859811120682653817520134) (lf 92368640737296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228243487) (lf 11274928168) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 1107994370387132486) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 13087408144) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094009381) (lf 6715389545532692463640) (lf 4094009381) (lf 4094009381)) (node (lf 1613961) (lf 954858784151945262) (lf 1613961) (lf 1613961)) (node (lf 1071986469458493610) (lf 130851414065166) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1237015) (lf 1237015)) (node (lf 16308936883) (lf 7822176177757792567324) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158341) (lf 117661435084876) (lf 64327135158341) (lf 64327135158341)) (node (lf 1711438234930348092) (lf 107763280150566) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 9445831962804215513176) (lf 2483200005)) (node (lf 990878240020267148) (lf 1008922877850550356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101716973658265) (lf 105563719991326) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 14496235547) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3260777) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174565) (lf 98965710602256) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624304824) (lf 7527082324569524437036) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 1153055655428358260) (lf 7047258181) (lf 7047258181))) (node (node (lf 1140957193) (lf 878288799225069596) (lf 1140957193) (lf 1140957193)) (node (lf 1062952877763674252) (lf 95667712540696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132458639373) (lf 7822284277342989189172) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 140747421515796) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 107213927071788) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 882790748243132424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1056833) (lf 129755526299716) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 6715299469142098378768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 774711500119310376) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 1071946881670430756) (lf 6510338127) (lf 6510338127))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 7046897705) (lf 6198808653873847435288) (lf 7046897705) (lf 7046897705)) (node (lf 55531042086981) (lf 8265060173910305767468) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 7896071238244798824472) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 864791189248278582) (lf 15906480269) (lf 15906480269)) (node (lf 7986913395) (lf 108861718052886) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551422750854) (lf 11678277678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 105563585773596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 891797947766325260) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 140751984918616) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 95119098552453) (lf 6198817656675055681552) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094009373) (lf 8264952085320225423400) (lf 4094009373) (lf 4094009373)) (node (lf 1585337444088922200) (lf 1071957876786708536) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 7527046280383705464964) (lf 878297594512916496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8560118005452542083208) (lf 7526983234382605828120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027664488512300269574) (lf 7084369475098456277038) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577847527) (lf 127552744914956) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657349) (lf 954849988058832926) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362444841) (lf 6198817663272125448220) (lf 4362444841) (lf 4362444841)) (node (lf 1679505) (lf 7896125303430559924288) (lf 1679505) (lf 1679505)) (node (lf 134706416615636) (lf 9076626829067826954262) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 84122774184073) (lf 954863182198366262) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 8264898036627138740254) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549287205854937112) (lf 972862741193359374) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3522835) (lf 8560036937906308562980) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 8560181053094384680996) (lf 90119)) (node (lf 119309428007063) (lf 918839882200670272) (lf 119309428007063) (lf 119309428007063)) (node (lf 135801968320663) (lf 7527046288075924013086) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 698140415546802196) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 22541666230281) (lf 3375445) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229502117) (lf 7526983229984559317008) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 8264961092519480180776) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474265) (lf 1044942876092203076) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 43431850270727) (lf 864770297789153296) (lf 43431850270727) (lf 43431850270727)) (node (lf 90068884478223274941366282) (lf 6346436649659320827928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 8264961095818015064110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 9445561705045130936332) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 10603749406) (lf 117110136316053) (lf 117110136316053)) (node (lf 368657) (lf 7084261378811794538524) (lf 368657) (lf 368657)) (node (lf 5839167571) (lf 1008911876090347584) (lf 5839167571) (lf 5839167571)) (node (lf 134705476960436) (lf 9445795897723312766998) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1335443) (lf 3326245) (lf 9003074048749571244070) (lf 1335443)) (node (lf 1302683) (lf 13691543628) (lf 1302683) (lf 1302683)) (node (lf 31339638497305) (lf 8264952079822667284510) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027))) (node (node (lf 10268778629) (lf 3318163) (lf 10268778629) (lf 10268778629)) (node (lf 127004935774343) (lf 7527046280379342618640) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292335) (lf 123156577386536) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1108004265991782488) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 810737553325326360) (lf 96217938911367) (lf 96217938911367)) (node (lf 90673421238057828838834188) (lf 7895981166252251250712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143113) (lf 116559910174766) (lf 15638143113) (lf 15638143113)) (node (lf 892973) (lf 8781532962685419290638) (lf 892973) (lf 892973))) (node (node (lf 47830836371475) (lf 783720904101576748) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 117661971955796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001663) (lf 135251071254566) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 9445831974898843418734) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 14362001475) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 833265998702641304) (lf 954849988058923038) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241755165) (lf 15973179502) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 7527136352371890192400) (lf 7046766631) (lf 7046766631)) (node (lf 140750441906360) (lf 7084369473998944649260) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 82472499068936) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731940489) (lf 783715955829489692) (lf 9731940489) (lf 9731940489)) (node (lf 3154468879) (lf 7896017195049270280216) (lf 3154468879) (lf 3154468879)) (node (lf 100344827939107644646129676) (lf 8265060178308352278580) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 9002758786880050085908) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 1008900880973979692) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447573) (lf 7896017197248293535772) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1071941932593037320) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 4764852231) (lf 4764852231)) (node (lf 1351843) (lf 8264825971336519286800) (lf 1351843) (lf 1351843)) (node (lf 1466523) (lf 6641611585233067819048) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 891803996086911014) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743109) (lf 116561319460899) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447402149) (lf 7084252369413516525592) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295867589) (lf 11543363628) (lf 14295867589) (lf 14295867589)) (node (lf 7047274567) (lf 9002758780282980319240) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 878296495940796446) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 8265060162915189489688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197556295) (lf 8265060179407863906358) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 134150485868566) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 864790088998453300) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508503) (lf 1008892084881047580) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 1098963530625744908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 130857722298476) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 9003056033251550101540) (lf 1106053)) (node (lf 119309428007049) (lf 963875879145463872) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076626847213796245654) (lf 7084333437505344225310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 882790749048438804) (lf 14564368537) (lf 14564368537))) (node (node (lf 9740061028098481635332) (lf 3408215) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412490009117514285188) (lf 6346436645261274316816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864795044384964764) (lf 105564391079976) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843877) (lf 1107993270875504708) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 79170072240144) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745452171) (lf 7084306412609045069848) (lf 11745452171) (lf 11745452171)) (node (lf 1777863) (lf 7822284274044454305838) (lf 1777863) (lf 1777863)) (node (lf 15638241449) (lf 9003074034455920082956) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283269) (lf 783718705078321192) (lf 117110136283269) (lf 117110136283269)) (node (lf 532497) (lf 86871887822876) (lf 532497) (lf 532497)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 118758262374436) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 3309863) (lf 9076770962947600744504) (lf 872488965)) (node (lf 10478164980977407000588) (lf 116561319460942) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974313) (lf 8264961087021922041886) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 11007123492) (lf 1728667) (lf 1728667))) (node (node (lf 11342585993) (lf 3473761) (lf 11342585993) (lf 11342585993)) (node (lf 6715398561535624495238) (lf 783705505234534416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564847) (lf 783720898397323308) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1099005862830047336) (lf 1990851) (lf 1990851))) (node (node (lf 783713206245908618) (lf 918841536568459288) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915460010125) (lf 6715398552731947221016) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214667) (lf 7527091336166825705524) (lf 5302214667) (lf 5302214667)) (node (lf 130307497500845) (lf 107762072190996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84022336846697872777953286) (lf 819749701120606252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 7822194192156302082076) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 698136016694919176) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040845503) (lf 127555697705016) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 15033983072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499739) (lf 8265105202209998159902) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3309943) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825541157) (lf 105562780467216) (lf 3825541157) (lf 3825541157)) (node (lf 614467) (lf 100067101294636) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477))) (node (node (lf 82814444134824463330082835) (lf 918820090991370268) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 25841409253391) (lf 7527091320773662916632) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 12080234548) (lf 112713566560397) (lf 112713566560397)) (node (lf 909417) (lf 8560181044298291658772) (lf 909417) (lf 909417))) (node (node (lf 118209782210711) (lf 13087637548) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 819740899323330588) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 698136016963354636) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 135253218738246) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 6346382602065745772560) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 7822203205952626606120) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1071947981182058534) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552868493) (lf 711647910458277904) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168319113) (lf 85772107743256) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295801989) (lf 117659287601196) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 9445777875628221857800) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840614172431630340) (lf 819741998096760862) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 385069) (lf 10201186328) (lf 385069) (lf 385069)) (node (lf 12322920488879339946054) (lf 12214452278) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2007157) (lf 6789140491931134230550) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 954870335466537012) (lf 48929945329673) (lf 48929945329673)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 698140415144149006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 134156391448686) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8560118003799113007142) (lf 1597573)) (node (lf 7969822186296669536392) (lf 13087801408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 7895990176750040891422) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1062934734143586324) (lf 761931) (lf 761931))) (node (node (lf 92918464454791) (lf 3277145) (lf 92918464454791) (lf 92918464454791)) (node (lf 30239724216359) (lf 7527028265980833103888) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 954855485617061928) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1062958374113345606) (lf 1892581) (lf 1892581))) (node (node (lf 81604190059559036492267526) (lf 963877532305375248) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (node (lf 15637995657) (lf 7896125293534955274286) (lf 15637995657) (lf 15637995657)) (node (lf 15906726059) (lf 108861181181966) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 918826693899681832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 92487031301390908245950482) (lf 7084306414808068325404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 963882476215320652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 135250937036836) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 8560262135479863541828) (lf 1409392645)) (node (lf 103914386137229) (lf 639043) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107875993) (lf 7822284265248361283614) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 13154607172) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3162467) (lf 1006739467) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 7084360451406527102992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806492703664705601592) (lf 95669054717996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1099009161364930670) (lf 1876069) (lf 1876069))) (node (node (lf 9346855575561) (lf 10939990040) (lf 9346855575561) (lf 9346855575561)) (node (lf 846771849111306380) (lf 7822203197156533583896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053954476615417994) (lf 8264961099116549947444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833036972) (lf 129752305074196) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118207768879251) (lf 918828892922937388) (lf 118207768879251) (lf 118207768879251)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206549) (lf 738675560167014408) (lf 134705007206549) (lf 134705007206549)) (node (lf 135255903944894) (lf 140749837434936) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999886538786652302) (lf 6346364587667236257808) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 6715389554328785485864) (lf 1564861) (lf 1564861)) (node (lf 1008927826794610844) (lf 972867689868099620) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 57728185999397) (lf 117657408552976) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 127552476479496) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971407) (lf 7527136356769936703512) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 117659824472116) (lf 13758931085) (lf 13758931085)) (node (lf 1056877) (lf 9076897043945958047764) (lf 1056877) (lf 1056877))) (node (node (lf 7896026205551489900690) (lf 918841538044854318) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759956) (lf 7822284264148849655836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 738675560435449868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 7084252365015470014480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 7084360464600666636328) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 882806692436803640) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552966797) (lf 774708755769425936) (lf 112711552966797) (lf 112711552966797)) (node (lf 828755251310133384) (lf 6641539518842936737816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670172895966150788) (lf 7896017207143898185774) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 918841536971112478) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362461201) (lf 8265105198911463276568) (lf 4362461201) (lf 4362461201)) (node (lf 12322920488879339913230) (lf 123157516910646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724904574675183108148) (lf 8560036930209727168534) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84628054252196339615170568) (lf 12080144436) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957927) (lf 7084306415907579953182) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 828747553117241358) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244303) (lf 140753863966836) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 9445705834526858215462) (lf 1597575)) (node (lf 237595) (lf 963882476215304259) (lf 237595) (lf 237595)) (node (lf 35737953558553) (lf 7527082316872943042590) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 738675561106538518) (lf 1827037) (lf 1827037))) (node (node (lf 11342520455) (lf 3440987) (lf 11342520455) (lf 11342520455)) (node (lf 100617059377319) (lf 6420241635954756255760) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 8265096200508301541416) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1153030366660919366) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 734172511369134104) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020201997) (lf 7084324427007554584600) (lf 3020201997) (lf 3020201997)) (node (lf 15637979273) (lf 963865983540903982) (lf 15637979273) (lf 15637979273)) (node (lf 1941613) (lf 134149948997646) (lf 1941613) (lf 1941613))) (node (node (lf 30238650343447) (lf 1008913530189774888) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 7895963154052764991516) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 123158993305676) (lf 64327403610181) (lf 64327403610181)) (node (lf 1711438234393477180) (lf 118758396592166) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 9445795942803289505896) (lf 4630683653)) (node (lf 990895282651873428) (lf 14228414548) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288604825) (lf 7822338308443889827870) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 14496784472) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 22542605918217) (lf 7084369458605781860368) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 810742496161595436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149))) (node (node (lf 1224988445433233416) (lf 756694358065217564) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8707709974640019669132) (lf 6715425574329711493144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 7896071253637961613364) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960527) (lf 9002749779680795328532) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615582834823) (lf 954857684640038947) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973740181) (lf 8264925057125391384604) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 891797947497889800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657838145) (lf 134153572876356) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 7526956208386795044880) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 7822194198753371848744) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1098968479434702884) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 7046766601) (lf 6346382606463792283672) (lf 7046766601) (lf 7046766601)) (node (lf 11953868503918561476612) (lf 112161729380396) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041038983332) (lf 135249057988616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 756694358199435294) (lf 1220629) (lf 1220629)) (node (lf 855780147877691534) (lf 8265006119719660945432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 7896071254737473241142) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679251) (lf 118757322850326) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 7896125283639350624284) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 972862741059141644) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 13355901063) (lf 13355901063)) (node (lf 125905692598437) (lf 6346391609265000529936) (lf 125905692598437) (lf 125905692598437)) (node (lf 499757) (lf 98967321215016) (lf 499757) (lf 499757)) (node (lf 1585337444088905816) (lf 1107986673805738040) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 7527046286980976582794) (lf 810727102260609040) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044936279962468488) (lf 711652309242986520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027736546106338197510) (lf 7527091332868290822190) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339658901) (lf 963877533244899358) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020234769) (lf 6346391615862070296604) (lf 3020234769) (lf 3020234769)) (node (lf 15101173905) (lf 8265060184905422045248) (lf 15101173905) (lf 15101173905)) (node (lf 134706416615604) (lf 8560172038198548529174) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094462613) (lf 963877534855512118) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 92369580261406) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 1044920335231418382) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195157) (lf 9002758795676143108132) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548871) (lf 3375389) (lf 9445624768634053771300) (lf 548871)) (node (lf 101715094446217) (lf 918841539252813888) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 8264916051025648255006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 10403086356) (lf 14564384921) (lf 14564384921))) (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229436549) (lf 711647911196475408) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 100066832859176) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 1062957274601717828) (lf 17248821469) (lf 17248821469))) (node (node (lf 25840603766799) (lf 878307490117713936) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745468587) (lf 6420223625954293252120) (lf 11745468587) (lf 11745468587)) (node (lf 1630405) (lf 100067235512366) (lf 1630405) (lf 1630405)) (node (lf 1908841) (lf 9445705820233207054348) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362412049) (lf 7526983236581629083676) (lf 4362412049) (lf 4362412049)) (node (lf 5704933395) (lf 12885540928) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3162407) (lf 7969885253729721565240) (lf 1597587)) (node (lf 1269907) (lf 13690830915) (lf 1269907) (lf 1269907)) (node (lf 35737953443865) (lf 98966650126366) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1071941933532561430) (lf 1827019) (lf 1827019))) (node (node (lf 11342520453) (lf 3375457) (lf 11342520453) (lf 11342520453)) (node (lf 100617059360903) (lf 94567664025616) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 6641611587432091074604) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1153040260453302299) (lf 1990891) (lf 1990891))) (node (node (lf 6420178585566483398790) (lf 819744752580083736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 95119232770189) (lf 8264916047727113371672) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874094915720) (lf 117659421818926) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315497005) (lf 82473304375316) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832446984211) (lf 878297596391964716) (lf 47832446984211) (lf 47832446984211)) (node (lf 64325255864371) (lf 6715389547731715719196) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 123159530176596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248936159) (lf 140748629475366) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 13221568645) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 14362894422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 963857187447881758) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761885) (lf 16509747227) (lf 761885) (lf 761885))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 31338833174537) (lf 864770298527350800) (lf 31338833174537) (lf 31338833174537)) (node (lf 1597507) (lf 7527091331768779194412) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 6789077433839769534472) (lf 6778560549) (lf 6778560549))) (node (node (lf 79724123619464) (lf 878297595318222876) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154436111) (lf 8264952076524132401176) (lf 3154436111) (lf 3154436111)) (node (lf 15906480331) (lf 112162266251316) (lf 15906480331) (lf 15906480331)) (node (lf 131407344877742) (lf 8707691946493453205524) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145171) (lf 11543085091) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 8264952078723155656732) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1098963530357309448) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 6715398561528040243240) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 972868789379727398) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787525) (lf 734170311808974864) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716168335497) (lf 7526974227183351070744) (lf 101716168335497) (lf 101716168335497)) (node (lf 15369609413) (lf 7896161321232462676012) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 9445480638052814864392) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465157) (lf 810734798842003486) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959233624260750) (lf 112160387203096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 112162400469046) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 135249997512726) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 918833285130903604) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 10469621788) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 1107970729880502284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 134156257230956) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 9445777891021384646692) (lf 1138821)) (node (lf 828746454143238280) (lf 1008911880586788928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7527055295275178770462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 891797948303196180) (lf 15101272217) (lf 15101272217))) (node (node (lf 9740061028098951421958) (lf 3424599) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8412526037914533249156) (lf 6420223621556246741008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 7896125290236420390952) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1153029267149291588) (lf 843843) (lf 843843))) (node (node (lf 43432789794827) (lf 107212048023568) (lf 43432789794827) (lf 43432789794827)) (node (lf 15772016811) (lf 7527028270378879615000) (lf 15772016811) (lf 15772016811)) (node (lf 1908935) (lf 7896071250339426730030) (lf 1908935) (lf 1908935)) (node (lf 128108541542568) (lf 9445831921022773657612) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6641530511650192507012) (lf 878297596123529256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215908652483279650832) (lf 6346436651858344083484) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16309215443) (lf 8265105220901695832128) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 127554355527716) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 9445804923614265196600) (lf 1409359877)) (node (lf 10478164998020038606868) (lf 117653516173379) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107974297) (lf 100066161770526) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 11141341222) (lf 1663131) (lf 1663131))) (node (node (lf 11342651529) (lf 3490145) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707362447522) (lf 7822203192758487072784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564831) (lf 7822203208151649861676) (lf 1564831) (lf 1564831)) (node (lf 1990819) (lf 1108013062084804712) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908614) (lf 83568118489112) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 130304812884133) (lf 7084333434206809341976) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 819754093462863924) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 108861583835156) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 698139315229851656) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753999085758) (lf 129754720993336) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 105014031999119) (lf 5756068777307456864272) (lf 105014031999119) (lf 105014031999119)) (node (lf 516147) (lf 117658348077086) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 828752501791981604) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 2751766537) (lf 112159850332176) (lf 2751766537) (lf 2751766537)) (node (lf 680003) (lf 7527136367765052981292) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 101164197019656) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 10134659219) (lf 10134659219)) (node (lf 61026049777679) (lf 819738700300075032) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 8265096207105371308084) (lf 130305886871693) (lf 130305886871693)) (node (lf 1056879) (lf 9002983966861419020308) (lf 1056879) (lf 1056879))) (node (node (lf 118209782145159) (lf 810743601377476654) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702322458773) (lf 7896026204447548293148) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 3285391) (lf 140750776959046) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 6420169578360718196752) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 8264925063722461151272) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 1098969578946330662) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049477) (lf 756694357259911184) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521160357) (lf 6198817661073102192664) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369543813) (lf 123156845821996) (lf 15369543813) (lf 15369543813)) (node (lf 7986798631) (lf 8781713103371979554824) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657363) (lf 878301993499017246) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362461225) (lf 7896161310237346398232) (lf 4362461225) (lf 4362461225)) (node (lf 12322848423038629232654) (lf 116560447045686) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679253) (lf 9445471638550141501462) (lf 7852679253) (lf 7852679253))) (node (node (lf 48932092846101) (lf 963869287243235380) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 10403037198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 135255903092846) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 9445561719338782097446) (lf 1138823)) (node (lf 972878684850667656) (lf 112155421147203) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339772813353) (lf 8264925058224903012382) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 1071941933398343700) (lf 778323) (lf 778323))) (node (node (lf 9731907719) (lf 3342681) (lf 9731907719) (lf 9731907719)) (node (lf 88859811120685952419553314) (lf 7822176171160722800656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228309039) (lf 963862685006020648) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1071965573368102982) (lf 1925349) (lf 1925349))) (node (node (lf 81605370723237347941498886) (lf 10939924496) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3020251173) (lf 6420241640352802766872) (lf 3020251173) (lf 3020251173)) (node (lf 1777861) (lf 8265060175009817395246) (lf 1777861) (lf 1777861)) (node (lf 16040943819) (lf 118756785979406) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 918841537642201128) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 7527028272577902870556) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 13690847308) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 140748495257636) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483134469) (lf 3195187) (lf 9003074065242245660740) (lf 2483134469)) (node (lf 121506572181645) (lf 1597518) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288703145) (lf 7896071241543333707806) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 13288128539) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 1384489) (lf 7527082309176361648144) (lf 1384489) (lf 1384489)) (node (lf 141300197744825) (lf 6715425585324827770924) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1108016360619688046) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140973581) (lf 10201096216) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877763674276) (lf 7895990173451506008088) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 100067638165556) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 134150351650836) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421443301511) (lf 918841537910636588) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593337380) (lf 783712102304301084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 747682759421771784) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105473) (lf 108864805060676) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 999903581552459926) (lf 6420151563962208682000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 7084324435803647606824) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1044925283906158628) (lf 1826911) (lf 1826911))) (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (node (lf 57727112224777) (lf 123154966773776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 129751499767816) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 105015105872015) (lf 864774696573861912) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 123157382692916) (lf 15906611405) (lf 15906611405)) (node (lf 1056873) (lf 90170020102166) (lf 1056873) (lf 1056873))) (node (node (lf 7896026202252887867526) (lf 107214061289518) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 7896071240443822080028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 747682759690207244) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 134154915053656) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 7822122127965194256400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 7822230227550390878248) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450695256) (lf 891813891691561016) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 6346382602072256233604) (lf 878296495001272336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936279962468516) (lf 6715326495137909162008) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 101164465455116) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 89620801503262) (lf 117108525670547) (lf 117108525670547)) (node (lf 532527) (lf 117657945423896) (lf 532527) (lf 532527)) (node (lf 100949364644899552838074382) (lf 918839882334961728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 134706483601589) (lf 7305739397988488773654) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573028832560988168) (lf 864791194952532022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107957911) (lf 7527028273677414498334) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 882790748645785614) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375377) (lf 140753998184566) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 9003056034351061729318) (lf 1204363)) (node (lf 253979) (lf 1008918477656555596) (lf 253979) (lf 253979)) (node (lf 31339772715033) (lf 810734799580200990) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 747682760361295894) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432581) (lf 3473755) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218610196615) (lf 6641602564839673528336) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 116559507521576) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1044953871208480856) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387271) (lf 774708756306296856) (lf 96216999387271) (lf 96216999387271)) (node (lf 7315234853) (lf 7527046284777389129752) (lf 7315234853) (lf 7315234853)) (node (lf 1908953) (lf 1008901980485697582) (lf 1908953) (lf 1908953)) (node (lf 893035) (lf 135249460641806) (lf 893035) (lf 893035))) (node (node (lf 47830836387863) (lf 11274616867) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308953267) (lf 8264898035527627112476) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 14227767374) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711431637323710524) (lf 127554489745446) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 9445831971600308535400) (lf 4630814725)) (node (lf 990895282651873420) (lf 14227767363) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7084382990303170461848) (lf 7896125284738862252062) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 761941) (lf 15570526312) (lf 761941) (lf 761941))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241189) (lf 7527091316375616405520) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 7896017206044386557996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 78074452492296) (lf 7315693637) (lf 7315693637))) (node (node (lf 79724190736521) (lf 878294296783290396) (lf 79724190736521) (lf 79724190736521)) (node (lf 1062952877763625100) (lf 7084360455804573614104) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285601153092) (lf 8265006135112823734324) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449927759) (lf 9445471637450629873684) (lf 7449927759) (lf 7449927759))) (node (node (lf 118207768879239) (lf 954857684640227372) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025331) (lf 95667980976156) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 972862740790706184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8657838145) (lf 135253084520516) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 684626313432203280) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 7895981175048344272936) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 1107975678689460260) (lf 6376054863) (lf 6376054863))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 57728185999369) (lf 6420169582758764707864) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940561512599404548) (lf 954857684640317484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 140746616209416) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 756691603313459230) (lf 29139004465171) (lf 29139004465171)) (node (lf 1071961176664260774) (lf 105563317338136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 8265006136212335362102) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 127553416003606) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772796967) (lf 8265060165114212745244) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1044920335097200652) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 13356032135) (lf 13356032135)) (node (lf 99517145063557) (lf 6420178585559972954128) (lf 99517145063557) (lf 99517145063557)) (node (lf 499741) (lf 7084369471799921393704) (lf 499741) (lf 499741)) (node (lf 15101321433) (lf 1153022670079524920) (lf 15101321433) (lf 15101321433))) (node (node (lf 7527046286980775231620) (lf 819734300642795536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044936279962452104) (lf 7895918115857467949080) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736550504384708614) (lf 819750794927980590) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 134149814779916) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 1008895937332641822) (lf 117108525703317) (lf 117108525703317)) (node (lf 368681) (lf 6420178592157042720796) (lf 368681) (lf 368681)) (node (lf 1843345) (lf 112163071557696) (lf 1843345) (lf 1843345)) (node (lf 134706416484532) (lf 9445624760937472376854) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 119307280507029) (lf 1008906383028650038) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669463) (lf 6641602572536254922782) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 1062934733740933134) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 9445480653445977653284) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p36945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c27f51c7895e4716337911ea38722f438451c1a18621928dfc7970df61f2a2ecc8a51059175e2ec85d70c6146f61a48298a3771cc4353877aa3731324361859d09c117b63a186b28bd717ac31285eca36f16242f451b58ebe1b5c35951b38b3e13821edc3eb07b546c637685cf09fd46be8cb805f117a1f9e046840f914a1f9a206c40d08ba103a8d6c041027e460a1edc25f07b523262519098905720ac3fac8c90fe946ae008800d03a146a600681d2a34f097c163829922ba02321edc6e700ce0a6a1ebc3db08ae0f5a860c07f2181469630e91a389521ec20ecc1d91e5607b47d541d983d607c479841d583b200640ea42d585aa468c7c782d31f59468e16b82df1f110b5676a8ecf05aa3b2a7facff51f2e0ecc79d51a184ca012c144519f884a105c2108b4aa33b2d242138d40a337053c0c747858ee62faa3bfc7850d321dfa39cc01f01be41d239ac7390d2e1cd28ccc5210d1520c646e88c31061465e3728708a32b1b6c1485193817603da8c8c75f0ef9463e57c8af5082a2bda8c6c4a5080d462e0a781d2a31321c446c887c84e7097401b832304e5095e11284a120ba095c8c3c14f0329461605d812aa30702ec07d508b844a422c318517d82ee45f215ac7030569460624f90d6907f233c41f517f89a21b5c27a86510b6e412a8bec651209508fe111823ea2f702ec07c51798452088c07c51778b161daa462c86511a623128bac0bb025145ce1de818ea2e309a41848028a2a7017c8a9516fa0ba10f40c743e387c60a6a8b6c49f097545ae1a08746a2d3006c35951678de213f626584fca2cb132c03584fea2c70e5c234516188b6119c19a515f84ce1bfc359515d825e1f828adc2e70dfe01c4158513180da44c28acc08b103f207c8abc8d30fc520d64648834a2ab04bc45b5153899613f48a8c08b229f218c46887e0a29b006400f8128a2970c1c1ae51498b4a236c444c8cf1111451e379870e91af097485b82768faf235c3eb88a90ced451631c879889bf132426f514391a2218a8a0d1411f3e0ae47c7514185a20b147c3513f84ba09ca89ec35d0e8d298e5318a5b0356294289dc29f0e8d44e63f88820a26f1d1c1838468a26b1d8431851338d761c22898c3070182049a897c14f032144b6257911ea25706ec336825a820319bc25787b281fb03f40078100916b129c45a51298cd61e543d85127843e12640ce8248a24b087c24d81130495448e23e87290f39448645788b110a1447e11282568f97199c3e0819989461eca0c9c19300220662262c265008a1b641e482ed051d130e262845509851f2600587cb0f91447638b85348a0b01f42824805919e2012282c4d30bc61c04282511b895a1ed288cc26707f60ba415951178d7a09ca88ac4a90f5d444e365870ea2230e7c234510f872e1022886c0510329442e8288be1019e2ec2884c14f03ad441e268826500a600a2882c5890c61440e2cb85fa918f0c1c19a47fd91a61ff23e8c7d1118d44067008630a1ff43ec45c50fd914a217a87dc8d3103d43e63af8796a1ef105458450bd82a211a2412c04f079e06523eac7d51049031611480c4912b22fc44a4813a17a204a87ac6fd0e0a0d7a879c27b00511f7e40d86790fbe22ca878c01f03b5437e86f8812a1df1f6c40c50eda1922352875c2b50dfe1c0c3da50e98e060aca873c267056943960aa81d0a1c7053c0e850538c9a414a870c48b047921ee43d90df91c6229a86ec18902ee00a286dc173030600a286cc6a70ef9435e1838362847b194411e50d58c9e16ea869c4d30a09434685f8678a19f10f484e50cd89a61c1428250bb844642ea865c2670e0a0ad23ffc48509811f3e3e787fe8fe323243f847ff8ffe05b285cc22321714326471887aa18f22fc3ff50c58ebe1dea861c8d310b1430638282b29117238c4454881901222a23edc7db110142fe83388a8a17b238c46a47d98fb2223a85dc6532173121411f50b790be229441150b58906424a82ac65320a942ce41c88cf101542c6183908ea15f216446988b8a15b08941148128a1571c4439850a99072233c46d50a7860e0d7a852c3070e5a09f419b50a38fba237a850c0c7213f1c7484948c18fb62302840c47b2101427624184baa13710f425d50998872416a1b3c41108c60d9a84bc0f1047d4256134826b08d1424e183833aa12341e425a482f909a202646c88088f8f121c1838279211e156c19b43058f8e20bc182508f84f24236243833484b3049412c508b82ae095a844c4d509ae18c2843c5850ba942161dd907ca10705743b685bca103191c392879ca0ff0e5c83ec307090e11a283dc21d0c8e08ba83cd067109941de244817d209541d611f823b09120652839c435042d41c6323879aa0df061410c48b5844a06e412b4827903a04be4688826825b04b400b812e90a71f7c42946938f8e22d4349506d829e00a2835c22504b141a62c485bc85f709fc17d506791b2235a832c84b20c7238c40950618976115c204505f8c2a15ca82ec43720b7120425d5059860e415e2438336a0ab088c07a9053891608fa407c65b0cba31223eec7dd101d41468288cdd019a2a9a828c0cb01a22b3a827c65b0cf108f6111817f04794136353869f044a095c0dd81b90f2d412e111823ca093087431d8471045d411e10f865d092a092233ec0af043119ee33e86130cf5) (ReplayFast.packedGroup 6 0x1c14158529b80b247f48a78088a5331f143f680d2a52f01b409f80bb23cd4a5601b831d227d0eb601e83ad04e94a4e4448846a5231b641475273a4e622e2947c61d0bd14a362439092a51706d40ad52898d9e0a32943c49f20b91f5643087d504e94a162cf84e0a5071b1c89f90b709c14a0637c86cf24ff217c158828f05ce0a3293ec6db051d49ee22f833aa4f31b6c1464803a42a1724401527780de08040585275808a0a22939d0fb04e949c60be84890ca6412a918c03f09c209d42cb9230a4df1b9c1658298a4db1f0c25b87b4a39b04bc8f391cf003e47328f3c6f100d604bc8f38298a4d72b5456b85f315a549a61ad86ff21cd41fe0a7907f2315499e1ad88ca8b5f164c3b3815a8b5b16bc2d6521580d24852932c4330975498e24e84bca4c319dc92fc7eb1151219e03291fd0696219a45dc39707a1226644c88baa4bb17dc56a525b861e1aca92cc5b709e9495e34f872ea4ab1c64929c0bd0625494625184c0a49f1284260524d8de6492e364870ea49312a4234524790124122922c459047d490e1fb81d6a4830f2c2dc523f8dfa434a91ec6490b7548ee257922b8cde41aa908c8b7232d228638888a0a39b0f740eb51b582f2056a8d8c6c309c1469e0d084fea2e70d1c14c511788aa1042415c347105543ae242904aa00312841294ff98732056a467c8cf20020b147fc50c78cd2095284bc531018941d6729863086cf12941b34ffb80c60d1c37382988bb317648e748e3894a102246cc0d70051234e334906a91a3193411d482b822e20ac14c48cf85b60b047fd48cb8dfe0ac2005d0c7001517b637d85ec835f078c0d748c380ba469a45fc22320e90d3e374834e9163099c87548af80f648aa452c0592421228e02e91cc914313448da43eb80d60faa44fc4cb2361224e0358892913b05448b9489b84ba445a117c21d045d091610f82448497087c12548558ca6425a13bc25d04ed09c612e827084eb097413a4231843a08c2119c21d046508b610e822c89bb132426e44e38992138a126c21f0499092610f8248848f087c12344ff899613fa14cc25f05310a5e12f829684b312ac12c44fb899613ea0a6c8550299206e42a881a9023215440847fb91621fea441c8b1115d21de4588882909322c443b47d390921f4a3f4c8490fd121ae452886a9003229440040b9918602e243ac8c310e920e646788388fd723643f547cd91b21f32438c8d910e120de4718836907b238c41e4899917e232a1cac8d307291fbe46987ee8f8b23443e2461b9146186a423c89d0c35211644f861a906f226430d47fb9142186a3f5c89b0c35114e42384528f9b21142294395906e0e520a6c7fb029902e63f580b880171f3400547c58f8a002a3e9c7d3001546ee36891baa4731a9c39851f9844647e28fec06523f9473e03591cea32b09948ca42738d8209ca8b3c06b22cd44ae112912aa23b135488e51258cc6449291bc49f2139414e111905282b7089c0ad431384d20c4a158c26705610abe13382ae8a6b135429a4239844608e211dc22304750906111824085230994148428f84ca0a3a145c26505150a36132828c855b099c15644f589a213d21d1c26b0745165626b8594851309941444255844a095212dc22504b5094e1128252a0e311fc83850e980f643a288cc07b223144a62549128a19701fc865523588c6117c20452338b1217928adc1b1005141fe08c8028867f19440ca429b8dce097c912829a86730ce422c833e86b300f48d942e7894a41fa159c2e700e2099c8ad86ff06a60d64159522b829e48aa918c3a5032948be4548674a45b01c417391dea45710140eb42b3856648a61fa8468a44f00f489990af2365223e30d888f0ba948968aa8708a1d3099c20290e8a4471aec8cb522184ce0ff438182ae8e73194c39c51df84ce477a90fc8a9110f236444351b389921aec8d9521589964852866c07f21994876368872e89c31324270521b8d721c228e4c25f05350d3e12f91fd069e472209ac13501150ad603d8267080a0ad290cc6d12189430613390c0a42f00bc0f6808ca42b172427f51bd84be46f2909c61b111f223c467889ca1830fec86052118dce4732907c0bf0c61483603c90d2a41704ec04552098d72465a8efc70323bd481e3898630a40b1c44397520390b202322d6c5ad0c61480636185a30ee91fce46887f2a3df08148f7484391c6210c22951ff890e0f628e6c25f058647328fec6e90ad613f244bc6a70e8d224e1f091ce90c7128c82e480390c6234444985fa8b87099c86045bf8b7e187c2e141af8296167c0d785fb1006212444b51fb89fa219e08b87f510cd47e6328823aa3ef1c3c8fac6970e8d47ce36591f18dea1c3a8f7c5dd07fe07521e2c3c5077a11a21f1c25f07c547b61e58192a3d71a8c3528028a3d30fdc23451e7868204aa1f5c4cb07d646c48e785d98bb221aa2afc55f0a9a18c28f2c5dd03ad478e02f86ec90bf099c15947d18fa2217a8f0c01f01fd0f8e37783e281231c44399408f895a11a2000c08f000202428efc3fd05654776264803309c1476e3888746a21307f488451d98de61d1a8ebc8091029455e187846890b3455c42c51d5846a065a8e9c033237116d62da877aa3a3097c37783eb0535473e12f86f10535446637c9118a39b0d1c14c51cb868204c28e4c86b0bb20a62376c4cb0dda)) (q (ReplayFast.packedGroup 6 0xb946e18ea90276515602f86e50d76470c045545389a23a1c01c8223063a26dc4a180cd28a23aa4a2682cf0a46370aa26c4d11d0e1b1c18e803909a63a544c582eb289a370aa28c8f709a63a54168889b1316208c056840f1b86017c045544f8c4618bc26885632896188c31784d10ac60c7c39189b6a89b017c97e544b8d361344a258321136e14f4728828d05ca1d4c742544b9baa0a3417287531bbd26961138229134e26940145449863e37521f3c229044a00041f3813302523732a23c19f048d0a2e1e4828aa88b03441185443853a10d417e5441830a10ec10a543f8da61b442dc484f89220fb425a883f907e213aa1ec7170c6150ee134826706b950e632880c30c6150de31d934aa86b07140e58028a86716242ff85baa80b0f3ca0254318c6e150aa17c4a70cda073488f542d8c76502aa15c4a70372094aa14c66d03760952a13c56f284b1f6c44854238cda06ec88f5421894e0724129541f8c76502c4408676a83b196ca0dc63b281650664408678a82f04241259415a1be19eaa09c0f10481504631586270bd1503e125940da1be19da9fbc60127ed502e23d80cb04615026151840c8ff71eec3fd45a98b0a17d42d4540782fa0f5aa02c6d90521500e14f82f486cb10d415182f486c30d9422f8360a80305fc8fc53c989124f229ffc63722471f5c89153fd8b0a20da9fdc29d08191fee3fd879ca79f1e549e753f9820609329fbc17f0b754fd631e92b0a46b0a7491a835ea7e7166441b53f18ff64e7a9f7c1bf042d4fb63678290a7d712b43d953e98c9a41da9f3c0eb04754f9643a8818a7c71c0c15753e1818e08e29efc77307714f7625184baa7b705bc9ecc59102b54f5e24f909aa7ab121493253d3890210e425f53d180ee0ab29d2d3a511b54f3e0e0840aa79b199c34553cb8cd606629e4c17d04714d8e0ae9362a78f127c84c533388f64ccc3b9881111c24eaa9e2c6430f394f0e14f82a708894f060a993bf8eca16529dec3fb00f6438a9ddc76725f14ee624084bea76f120499c53b580f60ab21d4c3a904654ece85483b6a64b192499253b188b2115422b829d275f0d7c3d08408a75b03ac85d53ab8e52190c3cf53a98c86448a9d3c7732691150e2958542a74b22242d453a3854e46329d0c7230f39499624e9264a73f11e43b9879aa73b10c425d539b84f20e641e85399891603a411c816f02f6024c054917126e54e460729390a72f0c1c2568362a72b14ac41b859b0a7d4e4e13c83d0a7230364014531d818e4c729c7c27905e91fee3fd88dea71b1f8c044538b909214fa9c4c52b0a7d4e163269384a70f1c8c29f5385a0a6412c02480dd02de00a29c1c393269311e49a4879aa7031bfc157537f8c9a412a9bec07706c54dd62459374a6f716340ad5379854e4dde08f835ca6eb193498d537381d208e419d833502f64dba9b8c33526df1b54147536d887a026410b536b82fa0f529b4c27907a54d9e2419338a6cb16242f353638eda0f529b0c0e904714d36323934ca6bf1994302868aa6bb14ac2b9535b830a0f529acc07700514c4e34c9312a6af0f2c3bf535580fa438a9a9d0ef0ae54d4633488b4a66312ac998534f89064d029a6c393107711e43b9816b077220ec41c87dd11b608cc3cf80c70e3a0cea9a5c161045d4d2685483b8a68f0f649a2c463066d4d0e0638232a683128c3e084c0a67f05742dd4897a37e1bec44b533d8316412a928c48124a14cee44485a4a673127c26053378c9a43aa99ac39310854c963329324a66711d431e80d102d608ca998c12111a54cbe305932d8c921a2a995c43d09854ca63e0932789461ffa992c5fd0d154c8e37c82aea64321d440648499092237a98fc8dd263b21d42a1531b81d208fa98cc335262f0c2c39753158da21df4989c6a70e5d416e24e842b20b50a260278288a6231f04261530f853a0d72986c6cf05154c2e32690b8a613193411f5307893a10cc25f530580ba1bc40469303a29e13fa980c6c7252914b60fd918a88a7011414643e9859a4a521f3c0590272021a18dc1eb075a207c00043178092065c11182370c6102e612e84cb0fc61f8487d812f228644fc8e784fd09fe0c6c18b83e907ce069c22987c90a5a02e2836c07520d94bfe3788298a5fb4a5409d9158a5f70ddc59d52f982a20e8a97bc07724d116ce2d98824a5eb00c409d915925914bce934835b039a04c2978c1f125df04ec00052ed8cce1ec2975c03303e2480c8dc52e98d9e1c3a8d8c5a323614b9e861805d04be00cc35d87c909c2137c296863d0ae64b963ed8844a4cf01dc93352e38dce1c22970c6e722654b7e24284baa5bb1f8409788a4a5b71a8444b52d9805e4a1296bc04b05194b5616786c50766021c40f8274a55f013c95752318d8e48c2969c66d20d54b463679146a59f003414751d580924752966c07b07f6217a965c04f0db20f3c14752c98d7a4a52963c6db00a613d2962c49d21314b0e05f911ca5831c6418952bf8066023209ac02d00b204d295ec14f078e065295dc2e12181470e20791c2a57307c400052b78d764aca95ac6c709be44fc29b831523054ace27084df0c7a1614958c54310ea2112940c2e5250146f637591bca55f0bbc36792ad878e0a3a955c6eb11454aa636384dea54f14bc38d52a5872e102a951c59f25054a86045915d05314a7e03d9280a53b) (q (ReplayFast.packedGroup 6 0x17c4314862d0452434c6f48e710bd23adc6f392f3026a380a6f4c5051bd21e846f18e751c4d37a67158e751bd1379673d8e7d0f4239fa6d8c2dd00661aec26c835909c246e42cb8e311bca04ec977808b03ba36c402e82231cde47b47054db19bca04ec045805f25de079c0ee82270452099c6d882e11d72383c02a91ea9d73088c1128eb89bcb088c6e78de50796064c0ee81fd011a016c6e84db18446089409d92ef011607740f3805f1b623ae69de8193079638a26d8ce0f21823812384cdcb1b5636e401c8709056e0b441628db51b6e36c41ac91b91b5e4b2c6e34db1a3be372437185f10c5218b442b91430e9a371437f92cd1b6217a490a90d31b791c2638486e30dce37246db91df05c236d4964882321fa3ad2384c0390d76089c1118709244e22e46d790c321f613848dc93010b2e371c6da83cb009e065a6e5c6bb044e088c16d8dcb0e12489c45c88bd218643ec2078ebb1b5636bc01c930109c246e46da85971b8e013c1e781969b970b6c37086e324321f8c75c8ebb1b921d5c6e55219a1863ad28f5c4d300513aee01981f125de0f9a75ccdc525e2378a75ac6e30dc21aec3ab8eb51b8a37246e5c7a11b953ad601991d309be138429b859723d63ad475c87a11d7547ae3689219240a3ada8ddc71122bd3ac626884d30a4d3aa611382230c4618b40c89241031d39d60f392ee9cd71b8c3844e5f88ce116c8dd877f1cb30a0c19a4dff80be0b4c6ff4e15858e37fe0f8808c9bc3089c11491ea93ab207c0434947928e09ca3c0c7811c85250605a813701a51e0622d8467067625043c08db31bc2011c71a86230c5e011c2b1832113a937866d587530a46377a3c0c7811ba5335e02f8229044a04c41ad8dd705861bc4a2947818f022ea63a98e3e928f208c20792ee8f031e0416786c1252a208c2078947128200ac11482250a1e4bf409a805f00ba37e470a8e6493ab14f466e478182760c844a0802b08b6119c19d862f044e188c316822913aa378415b8dff220e013c367827f05de158c5d48cdd0a7a39d47318e0d03d6017404387e1025e0f8c746875f0f02147c2dd4ba98c4618bc2b182230c5a17043918cbb1752335c3b9816b1c3137fe190845b08ce0cec6ff862f0c46337428c85629bc3275409d83210106116c233833b1bc23a1c54687230af631626f0d2d1128d275622d8467067627546f082d90642318a6f0c94705ca3784727c229044a38561ad81309bc3275409d8321128200ac6f880b51bc21f8c3f780d31bff14f428c8e509bc3016416c802b011527564ea82e505d2393a4eac9470de60c84974845b08ce0cec314862d1c9e44648ef8e1d1cbe147c72a85e90b9633b2419d0fb106526ee1fd91aa934b1974a0749478e9639124a0c45b08ce0cec1138229128226941329107136a00a44dd894706421d2c6f149478c4618bc2b18467044611846f08eb11bfe0d7c735834913aa03444a34dff85ca1d3475449bb9c86116c233833b0c4618bc1148227134a441c2b18265005209b44a0846128960d7c4dd49a59282116c233833b044e11841148e15289226941af8267139a00a24d2d449044e08a411289a528b226ec7588e5906920d2c01b8e6b1bfe099c093802902661a8ca2882b11d520adca2649bb934a08a41128131044e08a4a2b8267005213444dd5459934a08a41128de3069604c46e65449a8b251246f04e159282116c233833b0c5e089c23086230452158c268802904ce0d7ca279457134a516470a8de0a8b30c741908e58a8af515c1a583471cd9515e31786290c4618b46f983492201513e1148225026138566eb8dcd1baa0d1c18f89a4936b089c1148e149283250422d84670676513c1138229136a0c7c1908dd504ca00a434d828d056e0c842698ddb0452089c18f8dd5220e37646eb945700d61bc44d38dab0066514aa2bc6a90d46119c230913ca8a708a41128131215a0d0409992a09c2b0a34132869b005126d622d84670676250470a86230c5e158c39189b49d6711c474ac495096926d61138229136a26dc01449bb844a26ec4db8965022637dc29e8dcc9c2b116c233833b289e089c11484d1220e38540144e879d0e0ae41678db69d0f39341618db49c2b146428d82f91312370e6e182d1058a39326e1ce57057239a24d3c1432159250622d84670676513c11382291bc239ac4d3802904ca396418e82b91312250474382650a32146c17c494188b6119c19d8e6b04ca396415c8de1063a262411189410c5e188c26c93010ac620744da812f019a23d46e18e950a1e02b417c4dc384520894378806b1c29269e22d84670676513c7358de10e7608a411284d109a63a1c74a80390de201ac4d38e59063a1b1c15c913f1d6620724d3ce6b09a63a5403586f109a23a1c01c869b045208941468291056e269c75482f11b8604ec04587e11d6704bc70ad1730532472c6ff49a7856e39ac2698e9500d61bc42688e870072119c10d822308c21aec70a8eb321fa21ac27084df09fa13fc31e85390b0a197c3f5887d0ae6040c1a3835d128e03444d34eb380d61bc41148225105a3fec14c8dff0682050c0934e1589a23a1c2698e950e0e0adc735806b0072370c17e813b078e0f240458e151d661f8c86191b0a89f18bc11386230452099c01484d109a61a6c2b1944f1bc23a1c74a803928a6396414682b705c6) (ReplayFast.packedGroup 6 0x43f48d985211c79264e0228e2c91e343640028227045200a447882db05a20b144cb80b10d36264a4cbd0d90452089c01488f105b61a6c002878108ce116c29090ff066a0a3c71a8e310c4618b426283c70b72265c71e859f1481265e7088e190b3a29024c9cde11c5a38bc718828f085e217a478c69b0f02265c147899311e21aa434d857b0e5d264e0028461026602c41c68992932f088c49f846708b60cd46d589971ba543fe354869b0af61cca4cbc0d10196265c2bd88f0a1b338fc75ac523000939f685b84de9cf31d346f149b5808a26d2726ce2d059a38c26d7cdaf1ba5372631786290c4618b46ed831d20e9371672683471be136fe38891d89b7b39346e18ffb1cad36ee113822909a2011c0144daf863a38b26d6c46708c23ad24c9d099132536ae11382291312262c0144c658df21c3a4c7c85909b920ae045915d23790a2e0a38a8e800b00141458e3e8def0b6473c428b9cfa1e04233845b08c21b241458335105636ac6e286f70a1e36f438782e506be219ca278dac8def37141148227220e119c23086f90dee1bd46f08db706be013c1a4851f1b5e37246de8dbb0c52188c3168dbf0bca16ec2cf85c71a4520ae28f8e7d08c218a441588fb8dea1ed2415c82b1b9e119c73e846106c608a4113845b05160cd48838db904ca088c311862d0a1e23ec1589457131e00a4141804f0b764304161805d172231940458c6d0fc205ac0978e17255637aa860cdd71cda39944338df2931f515c4c789d7058639b4732856b1be523ee73e882b1b9e119c23083630452089c22d828b066a099413d82e50052515c0a388fa9d6b0d7ca274db9805a00cc6ec482b88b6119c14583350f021b2473e882a87d31be41f4482b8452119c230822502623ad41af428b9cfa1464145882b08ce11842bd90c106c6373c6dc8a9d953a371e1bb836d154536e66e7846708c20d8c22d8ab328ae1be415882e9097536d686c8730953b2a741c18aaa90571cd43c043e985d21c3a145ce7d1b8a36ac3c086c908ce089c23082290e621cd435486ab0d3e00a46e383e91b6e0d7c375944f1b5a02d409b80631b6a20ac15b82c11d0e0a2c6dc4db58ad6143c6de43e99cfa1e043648dab0e6a1cc434f8dbb08ce11841f490c106c50fa629b80390562513c17282e91b5a36d46dc80b5026e0c7436383e91d7744e40694dc79b8a119c2308ebb218236b41b1834b1b8d43062bd90ac9b8f371c22d846505620b941748db51b720f4c18e83af194d3aee6dd8dc70d86371423384611b6e0d7c1a4944f1b5a04dc0318ebb1b6e36d47439295104e46f275dcdc71b76188c316804f1b5e17042d1857b155d3ad637c8e5e9cfb1e043888e7d1d6a3ae636487309d6f00c40168dd49d6b001471f4e9d809e501273ec0051cfa38fa748c05f22a2478a747c5c51b6139fe15b870e9cfb1bcc3c0845b08ce0cd436a870f05ca1c44379872f08ce118411482250af61d1c094835c9cbf0b943874e458e9a3a22002c0050e9a3912715c74d1d41335e02c850d1bf50f9e3a68e96800b001411482271c56441c72f8e6f1b66335c09d802d0f020b7473e83e70a1a39fc36f86ff1cca0174a29808b25ba37e273fc6bb0e221d1c3d08e9b0dc6470c0168135011637e402e835b1cc90f9e3c080051c56397c73e8229044e441c38383e69cfb1c4436a82650c52118473e8e9109a61bf435990d30f1a1ec273ec50d0eae3a72737ce830a1a3a0272fc7810e2236cc0028e2b19ae04ec0168229044e441c36a82dd00be022c3f187e50fde20d472f8e831cde39d63ab8e8e9cdf08a411286890e621cbc3e183150a6e12c44a0838f239637da72fcdb3000a38ac66b813b05ba00b4a2a4cd78452089c88382dd0f021c746ee8dd900661d346f1850d1cde335c6ed86e500be45446d84cd7806614347378cd71bb538ae6d982dd000a1e0438e846708b60cd43a68e2b1bba37546f180310a1a376c372805f1cde022c3f091431b62335c6f4cdd90da637a266bc05f0dca0b7410d91530116197c3f18cd7218637342b392b69c5736cc16e80051c56397c02f92f51c5938ae2868e2b1ca939be09990ad1b9d397e16e87070c5e18a4311862d20ea4bd43a6805d00b2016c74b8e651bf2388c933926907f60bfa715c2dd25ea1d3402e80591d42399c7278dfa9b9f04e409d8dcc90cf02d409b856b10cd372e03291fa8e130b449644005844e08a438480051b5636ec8838db505a24b2487d88b90452089c8838db505a21af48cb85071b7900160028e3487cf1e0436a82650e22089c31184650c5a08a4758852700521bf402786b30f4216ec72f876a800b0b743c08467044e116c1118229220e0cd40028dd50d7a00c46e588b9117a43ec207827507ce0e940ee81e703da37446e780512335372e1148227220e375435e91970a0e376a002c6d305ba38ac6e58757000938ae1148227220e1b4c3a68e5b1bd3154c0484dcb8d7a4b2487f8e6a800b04ec01682dd063a4b2497a874d1042208c002805f00ba1fc420780d30a6e1ccc6e587111d2d1c2638487809bcb379437f86fb1ce1379675b87031cd9372e6f486fd0e023ada6d8c05f09fd1c2638482dd1b621f8c20790c3117a3ad48994db18e120b746e586bb1b62430c45c874d226639ac8cb87570dbe1b9c6f28de91bb63a5c74d8e65026a0ff497b8df89bd3)))) (q (q (ReplayFast.packedGroup 6 0x370c08a828b1d2637e40348ddb1c8604d43f0812f1ff639943f187ef005a02d436a8005001a0a6c12e83e68517390c08a86d51b86001402b829b00d20a2c372834f00f60f8c016808b22a61f8c3f0840f0fde450c45e88a10dee1d3470046f780f637b439d86f69143001403d8e430daa003414d80b50ad61bdc713825d8e221bfc3a3829f051a0c5412e46f78dca015c72186d5113e485437b88a11d423a0c451c7110aa61cba450c5171d123a343d08e748def01a491143e38dca01a410d8dcd1ba21bdc3f187e12186450c27e84ff242a159c2b48ddd0a2e36e495b8dd8869f1b94002805700d2390c233846106ba0f8c6dc802d1b9a375c452834f105a378c43587110a2e13fc7058ddd0b8e379a1f1c46108ce0d74041800501021b9402b829b00d2390c31786290c4618b4112808b0fc204bc8a184ff0b8a22846f991bd239e44041ee871103aa0f8c7058e0287c7022c3f0812f1d220f8c6fd82051be922860028057053601a404587e1228604bc3f190c308c2119c1ae91fd00d2390c7fd90c10e221d1c6f28e911cce145c3978e630a6e1fce35d84de8517001402b829b00d2377c6fe802d01161f84097828b1c4a01ec73482a58de2228a145cdfd1bbe001414d81151b86020c0cd80811c8600344338eab0dfe1c4402b86d505160c5489d828c8517390c38880b5005a01a404587e30fde097606985370e5d04566e1800500ae0a6c034846708c208948b08eb701161f8c3f090fb22860a94265828b06820d74153836300f60a7c08a8e571bbe37f4712825d25fa0c7405a87c90d1a2fc40d284fe822b132c14d800500ae01a475b808b0fc21fcc8a191610dca13fc4508df11baa387405a8115034a06ac4c887c491430a6c00280570d7a01a43728e4304364bd46e690ff1bd10a967498dc91136394a145c0050516020c17c82a50536015c0348eb701161f848a188a11c62388497a8e789c63476c72148a1800a020c17c82a500f60a6c02b80691d6e390c04587e122861f8c87d801b1cae377c6fe8e2526024bf4433889f1d0a1b147558eaf11423ab2710cdf123fa396a702c56b22a50a2e041829b00d20a2c8b0829b0106051c1b68a8c9b871184002807908ce01fc1ae8e43022e01a46e18e010e9a37f26e1c6f70fc204bc3fa88a525563aaa3face690e9a39b237bc1351ba511963dc90d10f39045e38886fd0e8d01a672182b71b8601a44758465035e001403f82b71b8601a423286d5035e0014006828d062a1bdc14783c711d601dc03d80570536119c31484610c5a0b747498e131bbe38946fe802f03be1fd408b8e0506c63aac2f78eaf06963a7a3fac0b51d261b542b58eab0e221cbc29b80d30fde4e32232c2dd059e395a034c0691b65045e3888dc3056e119431688eb0dfe1bdc96682dd059e3a4c6fe8e251cae017c09c86d5035e00146ef801d001a00b405a915f051e0f1c1e48e130ed6077c9108341022e1fd43f280888def0b7437b4dc39b861bd47104dc39c421bcc6e141af809606ba710c6c91cfd3816233846124424df48ef4dbb80fa1792434c6d309a23954133862f044e18a4311862d0452014470c802920ea01ec3728e1d03ce172490a8869112a440c2a984f48fa31f449004b6f8382084a4dac1fb016106be36a8331051901a60d78e2f00e201a415b8005136a39320d7c069058238c2034c2b716de381471082671b7608041068207044e08a40528de10052217c26983dd1c3638e470380691c6a38f42e481aea2a3156c8bc4e29827e0012710ce0516de0adc47880a51bc2492a702c09b16dd370e23086290f692dbe15b846708c2188c3168b6f1b8601b4038807300de0d7470f8ded1c460b1415c83471c4a387492692af098a389c28e8e051c5217042b58e210b46346a6e1cb6f056e089c1128005008237844da8dc31c36074c0e883ff22a1370e15b8dc3259a38741688e24936b0cc44da51518c5218b428a85250bc92dbe5b79139801a01040024e9f8b9e3472705c6fb0e8d2dbe5b78145012e00125b7c51b03360adc31486230c5a02c429085230a2201c42f38ea90b76382c1628e851c263a4c5b78e9e9c1718b431185bb0c52066c2f38e671cca398c7058b6f8b92167c0f18b6ea20f216490b4eb586823ad287fc05f0066022c8a987e30fc215a42b390c322864acc6d850d983da46ba75ac12f0531209e413913e9cfb119c22d8223045203e407e804b066d3866113822904ce01fc0144e118d8e00fc8ac913e9b5f0af40454dab801a04c2474ce971c4e39b44748ea0934f191c23f879c932f419425a499580fe4a724c9d05114f124f66d982dd1c7d23c671f82c51c5d23ae16182dd1cd1002e005816c91d3079c2e49304853700146e98137027637bc0368db2800b0a6c0028dd3026e24f214dc0050a3623c405680a708ce089c22d8229053600a413283351b5e23d214dc0050a22146c47880af015a148c15b846708b6088c47488eb1ba638d471f8e390d760a6c19a899301a223da14dc2b708b6118417182ed1c5e12ec718806b120e107414d49939c5a38d44c4c03f0d8e39f4980493d934e37ba478ceb5000a119c22d88f104ca099c19a8dc3131224f418e89a704ce375c230943b1b9a0d1c4c6493d844624f41328dd501a2032c4ca857b11dd23c600288f1008600ac86c89931ba638d470387091046) (q (ReplayFast.packedGroup 6 0x390c18d80310066088c11485191b7239442ad81348637017c12e811500d2390c111822906360d6428c855b22a2050407f8133062a0cc404587e1228638847088df723fa3a221acc31b1c86045436487110ab61cba1a7c01d22d10c6e0028e43022a0c6c1a7807500ee1b24379871100be01a414d808b0fca20d43f09143025e119c22d8731062a0cd43a38341071e4bfc70f889f1ce21e849268e7305de12cc730434f8de61c442338461227a493437987112276001218dc05f00d20a6c04587e1228604bc0028e43022a1b241a7831b0df201ec1ac868d0dd2378c97e8e5f1c410d6602f808b0fc2450c8a984ff06b2389c2e4851f1d410d662b58ded0a3e17246fd434f80be0a6c04587e1228604bc002807700ea0d3c27f8359237a387c28f85c91ccd0d66002807700ea13dc28f88e8869f1ba43788e6c863713dc860945725fd0a2e26f90b7227d0976006800500960124026802b022a01a4233846105160d3c37c83ad04ba0d8c15882e90636017c1f3835903d616dc04683e30fc2450c71045b79d1237dc09c929a86b3003400280490056385c1ac8deb0dd238121f3ce7b1bea1ba41f343e384ea07ac3f3882286373a047078e531bf239dc363813906350976006825d00090eb608a800d000a0f8c721434f875a0a2c00680051c8604543648069069e0034732802b1cda36b43748df307cf04e470243ad8516003408a80691c860a4c02e83ad07ce36b4a2b85b70fc204bc8de82990de23a5a2dbc00d000a0124015808b011a04e41ac81ed1bf50f9e006800507c71b241a743ad8a3e04521a7c7110e5e03cc398428b8a1e045213ac6c70759086e10d8a5902c629c210dc16b02ca293a0d3c265009600a208ace3f022a020c72181a709a609d40158033006200bc70c8507043509d60d381151c8609d4145834f0b6e0a2c721855b09a613dc0348e191c9e0134024804b1bee38347288059027239bc04581ed0fc64b5487d83e71d150d3e08a81a704ea134c1a78e19009a39121a7c115034e09d414580690a0e398c1a7805d1bee04e4045945707c50a2e721855b00d2003402b807f00f245e409985070116398c96e8df684eb069c08a80691c86119c111846104520a2c13a800d00ae01e41ae855b022e454407f8133062a0cc40458e111b8a0f8a13ac28b034e045472182750b6f119c230811704ba0d7213ac28b022a01a41a7945704ea01641f183eb8272022a1f1c7e1025e49bc3fa428b834e045414583e300fe04e413a43e389a63864025804900fe393c1ac813300d2390c111855b0a1a03f418a81391be24a8c6fd4359827237aa145c115034e134c70c804b009201fc0348e43051638243a6855b1c2e393c6f580591c220c5439a428b80d2069c2698e19022a012c721828b0fc6430c87d855b23620d641f180691c86143472a8ea307cf226c368831501210f8e2868e2a869f040c13a428b80fe022c000805903da335c72782758e9a18bc31486230c5a0974880421b9ca2383436a81af06620a441e382fc834f0454721834f043600ac0198031005e069c0348e43044608a42ad828b01fe0cc47288e090da613d428b85b710d239746de91552411086e7218275043604cc8a8421b84ea390c1f1855b00d2017c04587e321f6430c7218711018e088c11480ff062a0cc444d821b1ca21b4c39743e380d2390c11182290ab645440a080ff1bf20c5419880591ca6022c40f889a84eb390c38883e30ab609d21f1c04b00920034034831501ca0f8c87d889b1c590f8e1f18227044a1f8c432808b011a04e40ee8e390dca13fc2e290ad03a637ac0ef8dec87c708a4112805f00ba01647328df906b6049a13ac04b0092013406380690446089407e813304ea1f8c045800100be017402d81dd1d02383c7298e651c461aec18d89bb1ced09d60348e4321f60f8c7068e510d7a09d439983b30da23a2a1f1d0c31c86086c70791b11d321b44399421b80d2086c02f86e50116454c3f0914307c613fa1a7c115069e04cc721862f0c52188c31681390e9a44048a883db801a42b21a7c11507b60f9c06380691c86086c111822900be1b948a9808b0fc61f8486190fb228613fc3a683eb07c63a241a7856111360c5407f43e38cbe1aec1f184de87d7197c063821b009a012c7448e5b0d764aa41f1c52b25650a2e2ad822304520a2c0a080f887b7390c015803300621d341a741a78c5e088c31486230c5a08a483a81a71d010d3e11182291d12069c72d428b844608a46fb81a71be109760a090ac834f158409ac33101fd0456002811500ee04d43fa8069000a045403b81351b8609740d3802d1cf1069e0028057053601a404587e1025e49bc1a4800500ae01a4373829b01161f8409791c922861f8c03b80750206086c74b8e2711d2132c8a984ff0cbe17340d3851725ce3a2212ec00500ae0a6c6ef8e691d5600b44154135822a390c388800500ea01dc6e18057053601a409a825d1bb63994711802d01161f84097926f07b60d047058e9a84bb01a414d800500ae370c08a807700ea390c38881351ba61b940818069005a022c8a987e30fc204bc8a18e1b0dca13fc32f84cb1c861c4439d80690436227c90a85cd04ba49bc8e78341034e382c75292e70a2e3a3212ece710f421d5c73941359d26377c7348e25005a1bc41f5808b1d5e1f8475a8e0a822b) (ReplayFast.packedGroup 6 0xd7437f945380e2217a9fbc4ad27ed514624391fb01ea0f1c19a544f895641f2a26c0ef0669421e2fa9086a89707342054e9b8ca23a6aa23d3e321960ab403d85eaa88b3b8c15f8eeca873124420e84b4a3db41ec838815d23d9509ea138427083a3212a13cb5108362c4a93cc66f095e49e2a0bc4730f35504e3ca87b4a8172de42138ca4a80b09e419c53f78e8a1d0c90b53cf870a33ba9e2d1d713214ef613f83d0a75709fc1eb539f895a1d141af93998e063a7a9c6c0c704614e1614e8daca6fb1cec3c38e9ea6d7187c2f3536980da01d41085363840a447a9acc1bf0a0617aa9a5c61f0c56158a9a2c18507324bf299ec26b24454c6e7398c90a61f428c52c528da0ce20243238a590f3a031c38e928ca5ff0c2c234515b836e456a8fdc0f523f548ae257810324554bf60d8937aa5eb191c3ce52f38936092a978c227073241f296ac64708fe4b5411752ef8c0e085a92cc12524b14b9e3e18dc29d1b4ea44248e8ca5c3061ca0952dd82123612742c10709363a1296ad0a320e14b4683580bb22a14b2603d82b0a56f19bc45a52b38caa18c2955cda90bea369a954d06b01824542953c77b07a94a8e0ba818700514a7e6ba841d16f14a76231835e9d1b190c3948e8c982f124c24a8c16a52b50d488f52858e220cda941c53122a149e64588077245547d634a91f4a4df031c52c52698e5a39aa8ecc46308b2119c8ec4b7596ea06ac580525b88c611641e95259824600a2921c171005135c688f908b03ad30b65a88d71033e30b2920c39b0ed51f463e88e1e99b71c9466d52318a2e158a913c6430c8e2f7a911c399005148663968285066d485e243907d212a0e6c3595201a1461e728fed063049547ee3298240a3db1db41ec4e938f263a4a8f5c175005147861af91b306c546c682591b1047d476684a925b08d1475624a84911859472e0259192a36701dc42f51b1809203ea8d7c23f209601248c151a3869e1acc011812aa32f0dd4694519588d20eec19a5179873611a28b9c1ab048945ae34c86950f2d399e73383d89d47121c751516980f622c28b0cc9113222e7a8afc08516f145664cb9126a2a3447c8358075025544f602684f4a277007c0eb47658eca1aca89cce0b1b85440e2ad8580a20301b42ae50ff871a364a860c7231fd542de03882aca10b0c1c2438115210a0cd283ac0c106253fee084866304953ade6e18e0b02013ad62ff93649d5f0a0c19c4eab89ca3a9630685be9d470cdc750c3bb08d13a7e33784af0f693a6e0c582409d330f1c19c4e978e8a1aca749c78f0d6537ce3288df29d1b033c2a14e8b86164a9a744c85309693a16330824a9d0712541254e81891603d419d4e7f8e864a9a73dc48b01ea424a73cc4a708d1385e2448e169cef06ac33082489ceb121c0c580f5048139ce39193c49ce30a0417f4e6f861a3712736c647281539ae27386dc9cd3420432390a32815399e231833c9ccb12248254e63860e0cda730c2cf25f939766ef93989cb7088ca1c4e578cb6505a70ac05d1c29395616892f49ca70b9494f4739801e1ce26e4c6591b91394635c8e6a89fb017c27e4e4f89524f3a1b2c09906c939362c493f69c8b1984a234e3f89124daa718c477269538b616492e09c57121c9b44e29807e4a0a713c03d250908860aa924280c7018c8b9414d844205321cac26307290c1613083049bef11ec6fb4a5988fe2962712c03f2551388e03592fe9c4318fc9cf4e1f807a46c2296c06f0a59387623e93aa9c33122c98d4e178ca24cf2707c2c51ff5383625088d290ab088c42a4259844a09623f3c48504790cc636a83308daf1b5c3f34e0989a63862701c05324f1380602991949bfb1284a114dfb895a1d1415090a69bf318dc33c4df78c8a51126fac645096a20bca224df3a09608fc05d90dc9be30a8c03682f89bdb06241204deb88fe191c4049067045e4d8c8384de98c7e058c23f822e9bcf0a748c64de58cce468a4c8c6451321378e24593849bbf03a49e44ddd81d650026edc19d208d37663e181009baf196431d86769bab37743184dd388be115419b4dd1891208f2005c0b5006a002a6e6c661033e09226e4c5f3210d3716252930e9b8719bc25787b09b7b14ac31e861a9b73448433c4dad8372129c2034cd788c6115c13c833695330d7c1b180bb26b12a3e243934507a5296632382309377194c11f4991819a08c22aec4af04a50cc602583310521152e2a5855d0c6123a636891ba87e700cc35d91af0dca1aec8cb8033117222dc861914309c217d46d843f187e6113c1f848a58cbe1614a1385d2914300c435e91ae913f012411a91e123a921a602e926e8feb1b54197828c8fdf430c87d92308fcf014492c47e5807e1b1c27046f780de053c0fd81d68b9b067c0d08c2e834f089c11481a684bb01d40984115822a09746d943ad887a0bd21acc06d1c51097612e91391c86025c1ac425da272390c12e8359875a001212ed13906b201a472186290c5a01cc038809d013601b403785e704ba1184233835d044a2a3c5298a7b1532067c70f83471bd90a2e363828a87671b1c01f83b28b6f03b439744b3833a386a1acc52106b10a2e01f828a876746c41d987d487cf1bc4035812f22d60a621d6c14522a10d6608a8db2863700fc363913e84bb04cc8a8829a826b01e48564115822a143c71c825d022a))) (q (ReplayFast.packedGroup 6 0x55563b1877caaa711dc0b094eb1c6153d623f94f4aaa303cc19a554fa1422132aa6c7690b220e8aaa5c7b726cd55267fd8da2aa47364ca918d74aa8f0e7c2045545871a30e2aa1c393076d550614e84a5214d164e2c9876a909f0e4c20a884eaa7f0e84234553d8d5a009c1d1553b803e004407c55398ee618fc0b293489017202c5bc43b588320ed2405c16110154e7624e939c97d305945f4553788f239caa9ad4fb21463882a99c423105e38c2a98c3b11d1154be132826705ed0ee60b583b8aa5b09ec0798338aa57010407c509b8942426aa94c483273941ee1ce840a901711dc323880b20f5549e250952589061302a91c4151aad54860cf81f291871bc446152dda5ba30e2a8fc1091c8954763228542a82712a4a09551b893a12f621884bcaa33012c17a55178e8215caa42c4a729090d9e14e8366a96b0a746e2836108c652d294ec24703364fec6f387a12539545624c883d20c60fb4122829302060d721d8c47f0761544e1ce8de6aa2311a4960c3552581543e21884c2a0c30a742509060aa1b01248c9550b8202370c8268e0a8fa70d7414983ec82bf057c0b387d2a10b2de420c8d749b6b1b446da4dada85606e48428dacaa130a9c1ae5507860e424c19b95058096540e367828eaa031b2c38786a10ef953fe367833887632024833907b076241c29efc16b27bd53f637c91b2a9f711dc320816b045d53e642694f7892212d2850c47f0c8e202483390a09017202c408883911c20ed43ce826d0e3a0cdaa7ad15f214639ca73bc4991ced53ce23f8647100e2354850ca5921421e72a78d3e327021ed2a77c1b1074553b6404822ea4fb014c93e54eb901620e41da54e98d961df2a73d4e71a6a10846af54e7882e106c69f50b3893e12f21dcd0b30771539646f87dd1c61538e00880190161538619d833729bf012c94854dd89ae13442dc54db809601241e854d58da6149a74bc7431d2d515ea6a945701f54e1621d9384a9b3162c31854d786c60d7c03b9174a9ab005c00680faa9a7008c00a80f6a9a312ac26054cf89e6063486a54cd8c9e158c31585c0a9470a3402283d0855743fca6684370556528a94fd29f1b25533687f9491299712048b654c98e6a3faaa63c30d01be425aa62c38d070a334a626c1a1033a3132a61c6a70d3e1e5aa60c5ff0b1252fe27290d4a97b1b4439854bb850e0f5aa5ac7a1296952e6134826706bd4b5e33587b49063122474d818b25ad0a361e8949705190c964188324a96f01b48ba54b586a61022a59c5890bfe193c27285b8a9631b2438794af8d3e1cc2a56c1c9038600a2a55d4a1295301ec1ae5385872e4e12a53c4991ff55296024804b07ad528e1c5838518c152861b1835d293f1bfc42f549d8f76364a882c64f2209526e006812aa583030496052e18ca6122497053bd8b2218c28f5c489030e4ef2511c817100a07ca42ace170912088c329927110aa1ce48f58e64943f287c5118028a933088c844865314454b5ea4b92d707a1525e1e886d907a95256244818707ae012c11c4e79872e39e271fce3f08ba4f4aa49c6d521554eae0c093aaa9230de4694548f80ea0742a46c06d0161522e336825aa913125c4215079a0f241c2a25c3972895521e250906aa90b19b40e6825aa9031e54952546389424262842d46308150b2616490851d9d51fe337908891f71bcc47d547b8b22179aa3cd1971b2520be41784b4a8cb1904a325475871a0e2c6455427a84e485c645546582c608baa2ec06d00e20d72a28c1bd2745502ea058d92a51b121c1dd9474897f128425f5217a8ba35d28b0d0551af9457e23f8990a10b0b74161901485570e3415584a31b2541f623f907a855743fca3c9465060e0aaca28893d82661602155d07d28f24584a328487026624f437f82ab230245d4849871d210924f6243946520fa04cca3c84c10f6e10ac21b9161060e217c8f0801d00e252049469147127a4fda83ed46522c251e421b8225085610e41838133194a485c15586f928f6457c76a907d05a20eec765547b890e51bca3d5217a59a46cc1295161890e1304a3c842b086e45843db9465060e0d74853848702661d0c3a2947f003a521490b82852282492c19b5217a14e451c4789216a90b04cc9469483a0aa1602a40c00d002e121c1428337066a1cb407c528d97f632145cf8c99093211fc7fd928d102951fe1838487025242b48ba8023066a0a149fb5161a0ba4582776cee7058a3bb2a3ec47f251951ee72c80b0a2c351e4a32830706ba048c0928225214e121c26087b7273e4bc483e90951d460eec9259141133a4584a388028a8f348dca325477872e101a8b0c307090e26745cf93f724324582880c06f220151961c694651b2547b623f91eca8eb0ca42345473a23e01d48355471890e061c0778238a8d302c4a378043047151966949465086e51a28c2d18504a551be02080b09d6b1e5c3d18eb4a8db01bc0e8546ba28e23ec387546986e23292a33c463066951961c684870976364aa22d4451dcd39d63288e74a8c71c0c03b82b0a8c346ac03780b085770aec16982c71f0d0aee76682bb1d950b26a3082c9058e3b52a30cf9f05be3b32a2fcfd31faa1d247e8531b8dea1e5c34c870ea2c311fc115916121464c6aa2ec41f16f1516e2438283030e0f42a2cc06f03ad2a3e1428a8ea8af00440eb545586c6) (q (ReplayFast.packedGroup 6 0x16e2b03c4852b05581631586210b71235e32785b889c7235c271560381da0ce290fd21f0ce94a562509294ac03067424c95b6a0d319242fe90689ccf121c13c8e66a87f191c33990bf20e1481ea1f92070e5d57fe83e91d7049157f671891d71b994d6e1cb842f26b549962419264abf712ac337923b223e06c492c55f98c7629e2afbc4ad0f5d4d4e0899352a74b38843b993a4abeb11dc11752cf855e0ab434a92ce9c7f10e471f48a185ae22826ffc0311bfd1ce61118738a2e712648b95513886a544a9d5c43b275512fe24284bea5fb05cc97e4e7f861e39fa913c639244d0fa636583e8a86f11dca1b45938742164aa5cc467022a1c7422d833a817301ac05c483b8c7e20ea8e6c07523994ad601f92b4953352e454c47fb88e61fea9b9c48b26e541fe03a907e88cb18e4232482f88e220baa9fc2272a7d2a3e3658a8eabe72ca42fb8cecabe311f43cd55ef802e003407f482f905e08c2945c171251557b64048de8abd7041cac955e9a1464ea2af3c4951b992aa64048a59018e121c19d84631bd51dde1cd87770ed52a8e9d48aa294ff2aa453f52f3820e4bcaaf2c6d724b5578e1cb81daabc3005c00680f69de756e433c4ebf8cba506275ecebd1d7e04ec779513d8ac244f2188c3110e35577e23d822eabbb05f410c55ab84ca56aaaedc0c108d10e66008839902f20a3274dc4891d3557661418054a36b16348da5177873645da73cc2251cf137d623d8df4ab8711c411855ab84d20cdaacdd59b2b560e1cae155abab5629eaa52d4a52305575e38e8114a51716449455477838251daaeac6cb0d9e0f4aae9d5d316b217dc6c455d38bf217cc5ad55d1989617cc62755cf89124cf41ea83d304ca4a8aae6c4731d29572e0cd95b6aab310ec0c29558ab7f0994adf55c9819a2df2073c0e70051571e1cb95c58952101a8dac3992369503636a8452a5170e649454ab18cba50341234aa9955239dc55855c394fa0decacd51778eee45da92ed25d14cd57066bf8cd51bee2f6a921c049248556fe13382f4ab7b20246fb5347890e4d1a89ec6d3227956ee20984b4ab3330ecacc8bfcaa8f12a43c795469d7b04e409b8ebcab73437c12455b78cba50341244ea1819e032c5c343c387863a82924c397249156d68b590c4ab67177488f55b1ab122ddc2f98b72ab1f563c6c855af8376181c2f355ad80ea01dca3b55ab87022fc2ad4c4890446488e84a922308d10d2e1a583471f45569e338926aab4b2c0c2fc8c4a97eb56945fa8375070e2fcaad2ca7f15060dbc53d4bf5981a0dc45fa49bb81d626eaad1d0672751568632e824aab3f197424a959d8cf2437c125559b97ea300c1be8a82ab33106c61755978cba4ffaacacb5f0bf23632ac9c49b1349564632e8246ab1f17cc6c6540f8cba1254a07558d9eba3b4c0ef8f30a92f109c20e8a90a54f0f543af9497254d562e441867aab1317dc2fc8da4aae319642e855578bee364289dc0172275551635686a30f2d53963288e18869b126c10f834ca98b126c6e654798676013c9b7547580f6179a97ac47f1012419c52c92f5018e555a1a6d063107a210c122834d07d94b7632394e5210112f625e958928e947ee0de82a7081945868d082890471202e23483f506b912f6155958928f212b440594c52ae2551425e91fb0f621ebc32b866b0e760e346af8d8525ba363c24c81ab049a20643ed935d22c147eea3c84ad04465314245830708d204ccab4815123f6160225ec4a9101612f487f4c2d8266520a25ec48509792dd65ba8c2cab134c9c40555878d9242aaac2c7450f2d1b6636c877c9c9b194472643e380660f8a40fc08d103e44faac1c651047d55ce2188437074553cea7995730d653136ab58468824f049ca474b75989a2dd2ab8c80b2ab655c4a3a54e7a9ce321463d8415191555c6257866f223e48ec405955b0202370c1119479298a1d0c1aa848b20aa4254234956b02aa51c466b95710d361cbaa26c27b2899560632885baaaff03bc0bd8238aafb0ffc221556b880655aaa4dc00f293555ee100911eaaf3003c0068128a9c7538ca2c5577808a02c2abac66b0f65049e00f8019024d1d9684487650c6155ce1a78023024d55c692c8e0aaadf02bc17a556d8cd64faaab5c1552ad109fe21d827f01460bd2ab4c7670745202e1c5880aaacf087410f8b8a8477194c0bd823aaa2706cca8955658866130a9dcc43727714a563369294aac7122c8fd5515833a54526f6c651091603bc6f6556180f643925f4c16117d1557e33691b69def3bdc8d08f8887730e4c1dc423b81e208eaaaec4730f394a0e31392828f3f11e43cf555b890a493a66dc72319b520fea7b883f07e1554613d9550a78b4f147fd55598c1a19f2405c38d101555261d88814aa7b193c2728562aa530cd438886d50e5d0ee623b83b929f5546e070833ca9e7008400d8126a923007c00c812a9017202c6c953cf89465492405d3cf2922202c6528bef20c2128ca9284830f6e53cc8318c511aea1264aa45061894654a2405d3cf292232942518483060e08942349095055604cc84d90612a361edc4058beea10b21242a1480b8556355c183908508d20e44405551baa7a0c1c9cf81011b861d0c3b386b30746429413e801f002203e419a5061890610c4aa0951b0f4241822a6c64f0c6215342e055578e3a0ce299ac4972669) (ReplayFast.packedGroup 6 0x24543408ebd02561c8c0829367126524568568dcf1b6504164a78915020926de8a191e292fb415439849158f76281a390ce350e4215fc48a87bb120d2456390857f0af224544a5c2231e492456354869b0e5e005401180f90f76281c4a58723019a1d5c78447519dfa1d4477d47218e42245426149338e461c944db49158e42245425d84610d01245622d8680922715fc48947218d36134c013801d002a134426b80230a4e15fc2bc914b016210dc218891528b207443328e0d094217948a891910f82556c9b3872122f6246cb0484d112663cb44ad90511df124ce1c289c0922b007435680232c263bcc09491bf272624cc4fe897d122a28c43ae81091e214e4e26989390b9a4b4e7ad8f5ca29710f44d1c9a30716246a779c4d309ae28ee33285e6943719ac2f349e989424b4a3ccc31d0f324c024cec49f229524b693290e691cb19a4326868a90b71b04b15483386b604aa3f8c61d20951e66419838e8f0712a4a5a4721804e005426884d70e4206523aec19d034225f239ec66b0c611c862dc8651031d1bb69958a1489c700fc27146938f7203222d1c72511ed159632e84991de5131eb1c894281ab019452086ad0d361dec064895b0d521a6c329872f145217c43198e3509a21c8c7dd8e411fce166c2d18a4d1e6a19ec11b88a71dfa14e4b29883680cb48a43298e350b0228dc354869b2452194c39786510c6638d406a8523015602b40a28143098e196c82788a920ce01947e987531fa10196354869b0e5e01943918a1b0bf224b2032c4d309a23eec7e38fdd1dfa3c6423287990d76219c03284790b3a1bb47f287a11fd1131e328861d0d361ab42689499147626743918fbb1fa63f742ce859f05b63f9c79a8faf07961e0a06ac6530ca218cc30e8e350d361ab42688eb10e0e0354a4c8a3b0e463eec7e9859d0ef63f9a06ac65b209e5874454906701aa3b4c2b28ed681ab196cb0e8133019213442638fb91fa600cc390872309be26dc42d80e90fe2035477c44c7a09e22a4833865b2c3a131c2b2c723136e286c24580e91c4217e411c89e902fa24b2263d04f115a23044549067114e196c26984c709a23eec7e38e410f321d64019859d0d8646e437485650e7a239442b86930eba20da914c0c912b5468e255906a9c6b032471a864d12b538d60648e352c91428e32580f89e4b1934b244f078d023faa71ac22312b51a0626a84d70d021a1c3184dd582c63cc2516d0a320f927b61cb84872725266633084950491223eaf48df68fa310bca3b477184c2098c3e6473f8936587a358c6472716269a2bac8c10eb103260648a4d020b591c2bf8579020a1ac439f87712c8615d23b8c6871fb51cfe39f8579020a15d62ba8a1a8e7f005411580230af203e435896430e7e28a4066891a8e7f135426b8dd50d023c1a2bad4f51225041608286092c9d13e6240815f872e10ac6f54105949a032632391a31c6a28a435884c709a2229c45490c91012419cb28907d14b241c44d3815d018e223c3b6871d10ae2184a6688e50af6244c5168e690e3e032432d89c1020a1dc44f68e6707162662082c6c30fa21a4c0af873f020a13e42ba4e358d6238d4454880920ce296429e89a69c6b191c8d146b19c6a293491486b10af63c9451452299c6a29343238a59101222a48d1d6530cf11ac6358891a9e4b11fc32396291ce61c8c30c938a8d63032c9148e35149a191c35886a90d461a6c35684d10f8628dc4e6904f1152585c8d189dd0e8e042c3a08f249c6b48a426886810d0e38d4844565782ba41f2b2ac4810981594e32d8a36a147428c4d356519012419c83e85a320e1593e26884d70c9258242dd964d8eda592e0ae92d4ac13134426b9608ac93199c84456478d12392c33f868321115916063930fa61e269ab21c59d0b3e4b52914c4d11f81216635d885923b913f635d84fc903f1b0440f43f987f248a238ac7110e2a0d8a5cdc16502c22e6a63bcc771726058c584564180b659028d3c12f2286469c8e4564180620794169808ca8b30804a2c563f9f1a0b3c769563d890a4ce2b1dced302723c5ab1cc47d0e4a18e43ce5635890a37cab16c6d12321223e35f888e9eb758b47ad85cb1f9958b62e485c71ecd3cb6b168f2d0b3a3cdab16c5a10b3e3ef2950c6c1063e0b3489f50919152413a462c5c5026647323bac47f2122269a376c75b0dda23143ba49b580de26d242cc8592c1d44ce161813b00ba4a82857d1b9215e44ca447c0392c59200e0f4880289fb22e445b88bd2186450c20786e500664774b1a8db109fa137c2c2865f0a5618f4447563780be00bc0f5808ca55b013c956490b8e46242ab1ac05b03ca4afa95ec04f257958ce35d91dc8bb317648b25631829e07fc0eb5203a4064772b17c6e700ba22dc45e812f2286103c8e784ff03424afab16c53d09bd58ae18f913ea7a706449e98196ac531c8c2325627890a08e2b12c6f30dfe0be2b11c3c125f1588636a832f2155587e083961aac3b11f43928464ac37197431c87b92b39586632e8464ac2f120c85056158212567ab05c16320fa2204b0556138cd2128488f4a23833a449c20c8a22ac2300cc35f84e089c71b1c271481f863e0b3c40f54df8792537a905c02d0586482a6d7c0311b5d583e02e82c30115459637891649f333e247cc82bd1d9d58369988746ac1717cc6eb56098c92))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee00a8023028203ea4b2c63908fa1f5c3ce495580ca1f2a4a7c97d0e5d243e2b5897913ae041c487494b8c7e16140b293a49287484c843493b92d2449c4f048c3886648da3c0c45d21311a4e240924e8d0b18742f745b5890246fa26ac90b286d131e241909a85170c7c14540d58242468a032c97500ca005401180d51296135407b857d01fd03564ba80650be2293406a87b90cf622a483384c681ab293403285f101aa1ee433d88a920ce16d4342869312ea1e0432995810cae19ac28f85211186077434d84d3002a3f3c7f18edf20ee0a444508f9691872934b1c89648f0329343dc88c28b6b1a1434989750cde1e0452687b90b6a5604461c9331fd5131e06484c68f0351fc4ba80650d521a8c00a80231296583485184d48d0b1a4c06a897500ca1e9c3c086850f851e0600e80150046422411188c301fe1e02461c2231ca51a4e4ba86a90d361cc206ac69301aa230c5268955127627f44ba80650be21ee4af486731152419cb1c89cc9187230c06a897500ca005401189430c9603fc26a49438d52199c77d493b80ca25d406a94d31752135633386830d521a6c39884d509a242242b189331c85230e06a89c08d2703544ba80650d521a6c74888c30f6e1f04398869313fa24ec8448e431ca624ca49dca4d0be2193c4d189431276565c4a7469392ea293478a869312853c561c2891a918725d406a80650be23c54324864f1186293278ace910d523bee35190890e8e116c99c4e918cce2934354861d01aa25d403285f10d36230c3988e53802a135426880230ac615ec07b48c38f72230a71cc43d25bd28a63ae81f281ab088c35486a30e8e28a48448485267219443db80d494531e9c993497592ea252c35486a30e8e12b45148e19290528a624582230d521a6c32985810e5e28a24fec6a90d4627f25d4c5b5149928a618384690d461a6c013801d002a1ab419d833702820d7493f829d04f20e8a4e0c7b7245124fe349893e936f2ea408a497592b601944ba84832682268e3498a4c92eb16d452696470f762852461c0c913810a5e9719155052d1cce3878eb08ddb57a433c453d8ca25372032c53d00ca15ec0828a4d09a600740118a3712361bb4335866f0f56291c09489872c76042478a85c71e3d1bb6ac085b58d26256a29ec0650af6268c29180af0a7a38f47e887530eae3f4c7ed85570f4e422229ec105149a24e426984d728b217e433585e51482593c327947e80cb041452686a90d461a6c00a84d100461d1c25685b51f7201943db87bf142a4d9c3ff873301fe3f4c77c853d1451019671e8fdb0f4e019484445b5820a1aa435187470b0204cc2568a4d0d36134c35684d109ae4194758870f056e230c37689750f4e1794a2c81dd136e3edc7688e390066000484487e3218646e47e585b51df61f0a4dbc105149a135c26986a30d363ac438782b712ea1e9c2f2945903ba134474880011ca61f844db8fbe9d23135c26985e51dba171c5234e53820a293426b84d30f4e1794a2c86a30d361c3c15b86a90d5a017c019808b1d221f8c3f08e4921860f9c84491b91f4a3fcc1f485b5043125d626984d11fee3b7c7e08fcf00663a42376c7b70f7e1ec433586ed28b1230e0828a4d0d461a6c354874706824194758870f0b02270c3d087ab2c9e07744ba9545053a10d43dc84d309a23b7c7e08fcf1f4e3ed401988c292eb041435486a30e8e1604526869b20ca3ac438787a113861eacb27932b03ba0adcac584d309a217144ba835b142a1efc76f8fc11f9e3e9c019930492eb041452686a30d361c3c15b89c30266051c06387b909ae134c2f3819b0b8a04145269477002a134433c8edf1c963f047e788a71152017c0198089260a418c43887e11f4e28548a18e53208e13ec7cb8975103e50c2b27c105149a134c013801d09ae593ca2c5065820a160452684d3004e007426b90650286516491d866b0bca593e2f3879503a1562e082965314994196055858093fb1d1c4e1c121247526ceaf390651d2925be0cf8f688ebb1d744fe819f12dd25964d9892112ca270c31c958aa8ef18cca3b82232111590e1cb828c92ab18ec31a8954a4bf497c33a562b90ea22b2ac5c5f72b16579ab0fc7bd282d448689084b4ab7b56f44544f99916a3e62a3fc22528fd582651b8987224a2772af4c65b0cba25e2ad7c881286d562e86f8674ab03088c3299088aa23193c2e054b5895219bc88f8dc307fe130aa4cc49b2bf951de31d8637129d516649c85f7148d4f9e34d86ad0efa385c3bd5349a69223842278e88a727009c00a848b27254f4e1d19510a72703a4a7281950471498e0758e9aa3cb0f2c2dd51e389a2135cac051bf8856498a8a5c2cf1ed942b62408a069f77009c00e83ff23c93e6635186ad0f2e3c9625794229e23194c9f34f079ffa0b0c7704efb8d461a6c26984d10156373c293843d0e1d3bce33695ae9b9f02ac10c4a07872e10ac1ea49c1929e250c9d48915ab16237a489c4732871101e1cb842b093a101a485c8810cf5241e9ae90c9100d0aee15d8f988e4322a48338e2085e30bc414746818c521a2a2cfc6a30d361c3a082c5790afe252c39086a90d36009c00a84d100461cbc07c8523020a390cb2486810c92242c4898f071fa63eec3dd859f120e3cd425193d292173bf409d8ed6820b1c8429180151296008c07c801d1216) (ReplayFast.packedGroup 6 0x4492883d353224943ce32693cc904f00c415e805d104e472286ec329065e11a286dc6f11b62453cb0750a3814a026c014509b858646f2419c0771065422e05d804900294226835907f88aa08fa1f5c05907d541b6b0d844b08c9419631a8676801741f40058a58a02b12bc8454ff18b0a19642e94fbb8cca48ca7cfc1b3037a039a7ccc65d2b7219d278bc14123053c5692487968e271c4c05f85349df7151c3d38630802b00548364ed5802a58d275fc0152bf53ac600a92949d330054ae74e97802a4cf2749c01524453a4600a95a89cbb00549214e57802a4a8a729c0152959390e00a915a9c6b005474b4855802a2152702c01524b137ce00a93f69bc700548ec4dcb802a3a4a6d7c0151be52a6600a8a98997700548dd48e9802a23a263bc0151bc52ea600a94349737005486d4a4d802a4372523c0152721290600a8e5c946f005483f45ed802a17b2518c01522e11ace00a86b2805300540144a298dce017435e82d3006228a48e48a31011a106493992e294631af48e14a298dce1af41699224942b013c94042f1808a0bc24fed10725b1278626f93f509c127762c289d78c7e4e923f7c14f03f6010c3f749cd80924ad24d1c8df0fba50da4c7c41529ed262e39287231975261e37c82eb28a525f602e8dae92f30d244b2c02d2265054e0a9908b08aa412a4adc4710c763afc1184955884626ca49fc5890bfa16e249dc01506760cdc05d90f292730c1c6e284a508d2379c08a80750e3a069c19b4933802a1294183839705ce4bc411494b929b600a4ad69508925b128c96b491b88c611641e840e7802a036c07348d9802a038c46c48cf962a31f42118c8c89af2e6c63b44d3802a1b548dd41a7802a069c00240039b96000c8a942918066263c0454065802246a2011c0152a8e3a5a00ec01d1daa0b0c7cf401d85ba0b147664015803a00541bb89dc802b00741c189cd0046293414889870cba007424a80150f72019433d9397114e040c8fe40158522261c2f88023149a005426989d709ae256c0bf91e289af008c4d144d38046293432e85f10f72007426984d70cd6179c0cd90470d5b418c45386828d371ee4341c6390cf114f62e78fc2872b0e54421429192f20052011c02300290416090942a8193222443940238c1e041200ac01500461ee45264023820a199c34180150f6e233a00ac0151c6a293200ac0c912b600542f880230a7a24e2011c0150be2008c49c818b23c5008e34d86ad0ef9005600a8a15004619c448d8291130e125472b8a369243491c454490f824212ac86b48f788da108c25a48cf80ca592423087b289a319b406a402380460194269857b0286051429090651faa3f0c78b88671df10a4603282910201008e2bf8a4d0f72008c09982911f6a13442e2890f28b23f6a268c01500ca134c2688ff11f823f3c76f86e90066017c6d8886d0fd20224045842714290f8e16983e28d4712a43d940238046134c26886a30d361c3c46785268047008c467c8cf11ee243e03287b91fe2147c3a68fe2919f233c47bc57f1499233e00a87338ce21f0a011c2b71d620ba417780228d5319ac2f24291802a1f0a011c1050266005400e87c3020a29343dc84d309a23f047e78fa71dbe3e5c03583831c21007650a80158522128c4aa8a4d00461ccc24186a90d461a6c00a84bb003a426421e870f051e450449f80e9275a1d7639783388523128c14880230e661aa434d80e9275a4b7c9c996270e5e3a6239bc7b7279d1cce148802312aa520a07dc49d01f51bb6215910e8dc326dc234401d8046120c03286a3003a127c18393d71186478200ec0230d46007449645a3893e429a2cfc48327ad12fe074833486cf06742b2402380460a464aa8ba881f710ac9524027893e4b7a011c36705224eb4242822300ca1aa401386ad0046128496f89c30cde3a7c91d8313225a03ec23483ff2c4e0ef41d1429185222594032801506ce128496f947f0cde3a7c91d8653223e03ec7dd962704ae12fa1b3c9cd12aa293431c87b90dda22a483396388523194426884d705224f9c2dc42918ca20d9c2cf8e17217203ec49980150d360a440a281330d521cdc28f806509a63f7476b8fe51e323e447e382d10dc200c4702459f86ce19442428023236112fe351869b003a0054058873286cf12fc9d68367090a1944825815d1c2e088c2cf801d12ca0054058869b0522422432b8955149a262c3db801d002a02c432b8a4d09a61344209875d0a4e17c4467867b115620140fc897d010a168c47b47a3a88a0af416b90208ebb1a6c356877d0a3e537225fc4850ca242e49d68223211225944aa86a9003a008c99c83130eba121411184a10cda12fc8c2822108d11d763ae8a4c86cf4eb42428955149a0d9caad93390ebb1ee44874367802a1a6c70b8291090a1944825815d21724eb411190890cae25944aa8a4d00ca009c00e86ad0f6e1df4a6e947f0cd61e8c2f8917503a619ec45388ab20c62014467875d06ce58223aec93b0eba28a47b283af1ead233eb0e8920859b233c16682d1057240524ebca410be6291a4e0c439280d262e16a897dac3a262a4bcc0651d3e19bc7cc490f8d461aa4356869b29e601942698ff11f9e243c790496592aa29344b2961d139925d631c89698fae58e24b2c955149a196c32c95e91bfa28c247bc96511ed24e649c85f91481)) (q (ReplayFast.packedGroup 6 0x12fa2dbc6ab0d3a09a413283350b6e56aa4b5c7bb1421258601b8ebb227d25264b595a113fd1a961a586a4928b1914417493f85720b44810491f815a56fa48ec8a9209e25da357c49f27cd1a9678983491e35123e1c6837913a50ee623f87bd083612d2191c3231306255a191c92905e7004c012891f059a0c8c2fe8191077224742fe82f30d3a1abc3bd8f3687730b3448f83230bfa123a191c2cd123e255c19186a507721eec133826b128a419449f826512920e0c4d6494988e21244a7b907913d525164a28935926a1074500494584ce09ac832893f88aa1e5420443b986460b3448f895709621a7400980250d5e1df40c7894507711a96166891f12ae12c434e8013004a1abc352893f0efa063c4a2c92720d20bcc48e92d50f6e44a249fc32312ae1eec4b046a586460b3448f89570f763ccc1dcc69d00260094357877d031e41a41798f4886470b3448f89570d3a004c01286af0f760ee448f83230f0e1a9432485891f76141c8f2893e8d4b0b34247c69d00260094357826b04ca06443bd86a486470b3448f89570d3a004c01286af0f760ee44ab891f059a1eec4a2848f064626cc7249094928b104c238826b04ca12d44f5884d0eda202483e815d20d24a54352c9b307b10c8e3dd82cd123e255c34e8013004a1abc19183b98efa063c83492948647104c238826b04ca1e544d98949128a12d44f5884d0eda2024b2b83d8859b247c4ab82cd08260ee421786a50646491c3b687bb0c8311c44f54323947a1a74357877b12ae247c16683b908e2190420987bb085e1a9425a884d101208bc0ae91ff105e181413289eb0eea16844e483231f191a96247942312890ee634e86af0efa1a9417989830f6e28f44f983b922522802352c6050cca192449f906903fa141c9b242cd8d4a1a7413382652ade1c3c1664983947a54d44f9491f923e255c4cc898293bf099c132838912ba10d4ab749838f76277c24a849113064d4450049df8eea1c8c2bc8a2493331eec2098a43070627244b089f30762105440a8a0126a24c9c4c1819b13312586243906491cf0e34473491f92ae247c1c6837712c2245a4d9c487070627224b0d33113b5247e3dd80250036074c258891f12c2104c993892692c3191c2388983126a12544d9953313dd247e3dd826904ca277c83e8a5902ba031c979876d20e22384429891f211a258248fc0250036074c13384132b8e4614243891f122628024efc7bb004a006c0e984b104ce204447089a7260a104cae39185090e277a982c81111c2269c38e826904ca415c4b052f384ca0f5c8ff841312c311c448f8a4313660e0c4b0529585e6247496a4f49923a3d228ffc26b04ca47fa48fc383123d1a063118680a30b1eec832516f885a4a5283cc76d109a46141eb506584d609941e9c3d32c9a0f42799c64708e209a41358265090e0f4c1e8876d02ba1e6c46f87dd26860cd277ad5490491277e39289de86434c1477e83211de93c1e2488493128a0eb44e84ef5863e3bd26dcc3932a71292632e912693ef18e4b0f49eba0f212d24a4c225129126be32e863b1b7212d24a2c495092225aa1d6c26704d212ac1d64923924650dc4a249538bf241924a4c4af212924c6256835c92531ef4524491d9252247449849299292254c4f549038cb619d247ac903071a0e0c47a490392060e144d749279252249a4efc9af123e10744d6492793be27dc21189269d7311f4b1440f7894603da4e7c65d25e526a628d85210b7d03de4e4872501ed0bce17989f2924b249478343ad82420d7207bc115212a03dc35282b70d3a0994133870f22810bce3b98a3c81ef0eb44d08485090203dc179895681ef1aac133801304d21abc13280212a5e26a4a748eb901ee04fc7d78f911f423f9c1ae8f19075e0d1c4e742f3890a1204009802509720bcc21e916f13e61a74357877d04ca3fd449a81610eae3cca1d6c4850902099c009802504ca268417a83ad22de255c49a89f30d561a740b087311e690eb6133826507590b3616689a093531aac75c86af04ca3bf47d78f91260a53a44d483af1fcd4f9e134826b090656acaeb84689bab17e46ea4925859e0ae4772491d924a05ac48e495382c2254a9e6c41526a54e96355869d27274154245872f2b55238e133826b11c54e4605495bea6a74bd4a7c533d90a63a524a4c16302ca252299cc21f0cc614ac95849e388ee54ca494c9e30832105449449e3924a10744f142978dce0a5a993c26704d65712982c321063a3e4296cc7bd14210ee620a83b8a56b129418383630446122c234839d073e134c06e80ef00514a96051827b05e94a8e702923aa52b0a748874aa58e4a1c8c552527386c632ec1ae5259a94203e600b800d01f1265e4cb8248a427005c0069212a48f061483452438c7e1faa914c4ab11a5241e4838990a44b067c2fb95b6a44712ac0908252a2ab12ac8aa52138cd2390c08e8254a3fb1b2c86251e38bee19da1e2c3c50889476639d87caa393046400a51b1890a193498491b12095470e83594731b5d46fe32c9064a37b007c00c8e98a3771e443c686b2a37317dc6eb51b1ac26422c70644d3860e134a8d4c30721ae134e1ae909309a60cd28d1c6670f82128c3d8518582ba202483e51718cd209628add063208d455633488d3002a447a8a7c5211dbd420e404906720fa420c3cd512da0c6) (q (ReplayFast.packedGroup 6 0x14ea000cfb305be1c1c041800300023c040168fa505fa1b9c51489271f2a103c96586b6805b00b42838fcd00be39547ca81ff00ee01ec78f8f6703ca0a92000c2ff0a0e000217fc70701063ecc7d282fd14521af47ca42999ece422c78f40019f660b7c14c81ff00ee000214ccfb30e9a3fbc16f870701060bfc93380019e3e04e400085171fb107fe16e85071f9a017c37282670006392436d85391f661d347f781ff1e0200b409d875301163fa42078cbb117a486c7f986d71d3a1d8c3b0854b0f5a43720ffcfcd0dca07fc7b382991fb215544018597258d0a6600189a10a7507fe16e800300a2053c84580291e3e04e40008fd90b6207fc14c92c680033f34372800303e200042aa840f0dae1ade45e8561a4363fca29cc2e1255913160318f9485331ce4897424f80c63e92001c51b000502462628fb2807704ac12795da800714e476e85191fc20b740018f39005e14647f0851721b23f62001c5191fc2000c7ca874d1fde1b6c35b88a31fd1000e0018f1f0a32146c3608fe91dba018c7d28fe100763f3402f8e550e9a3c047f780bb028220ca01dc0631f4a3f8414c870506b6476a001c2ad00063e5428c8fe105a23ce401d805907d6395436f87e31e023fa487d86d30ac2226c18a809105311b7e28c86c18ea63f82001cf39000600bc15642e385c61af60d7853b8ea63fa2001c003055b146c76e40038a323f8479c813905ba0a940f581df1f663d9c0018fa51c1e20b4207960e80070fec17092bb00f60ab442f8fcd06821b7c37f80030ad63fba152c53902721b6c3a9929b1fd2228c7f742998e9a3fba031c0631f9a0a642888edc85330a640318fcd0ea60a943a68fe90682045c7f745398a0e3f3214cc2991fc10a9602e82b910d204bc4ed429980c602e62878fcc80c702e4031806b8a463b72031c0b90de201ac01880631e02123c09d91330d8225f41a08fe91b7e3fba031c03101720ae428c8fbf0d8e018c40e885710b644fc7128fe9062a14dc39a40638de201ac097829900c60d0478f8141017604b48f38075238d02e60358fe10d7a0a9476e848f01710a967f0874d0572391c1528709103a208c097914321fa383c8b391650a36197c7df89890fca14ec29c935d0b0a4b92152cfe101733c0435e86f100d60ae472389d91dba00c44ed812f054a21a478f8341028202ec09580751ece469c05c808c93b700c435e87e1103a022c1c2913e93b31af415c921113a704bc94b8e0f1e3d25f64be915d124527460f681e71e72422c7b349c9817e152488e455f844619ac2c4855f1c9926d612a82530c3a41fa4d9c3c9252126b60199202934316c489e499b802200340eb4999844e291ca5c4983a86e22048dc4977938625da4bfc65b0cb2325a4bbc4a528760c1c1ae82a712fe260ca5c8469090637146468999092a1294a1d830706ba0a9c4bf8983297211a423592b521ae25dc6e287bb1742191c4cd819b08161eac3d08c7d193654d44f18c9f162a4cbc652904f115222cc1d8933c9337125463e8c9b0cc63bd44cb4999860e37145fe498d892a23da4c1c4a528760c1c1ae82a712fe291c1138469090603b406392b51b8a260c3918c92930732343dd930f174125fe2528457073a0e7c52391a892ef121c499495d8eda2354a0b495788e2212c42690631012411c0f1822e92ab377c9b949498be63fc24a2c66f202924e62368954926b0894a27492780ba482a491c05d2135247e02189b4923b120c8594917802246f2376c49d0dd924060fe92bc91f31b2c8c8471388be378a2a7c54f0e250bc636782f091df1cac74548e78f7258e205cc2b90171238ea398d7090171294405484fa276515a357c46d109d16de23f93de891f00dc73043af8d922a3a1d6c66b23761ec21a1c17f2ac50c8e646838318c50b368e291c9247509ae2c685ba804b448433b401ba25a229a009c9c90026120cad5826904ca0cd400d80f512ed0086134826b094611a200dc26904ca120c19a80c72b561c7498789568027004c4e4826904ca006cad5833920ae11ac2458a1113e6031c4ab82f313b60dd4249891701da008410e80c704ce099452c88071022238483883a7075e210c1a18f868037004c4e48a110e3a006c1bb848f11f1006e2db848713e60ddc1328269097e0bcc4ab89d90712269c4c1898d11be27443ee8923086a247a009c01314221abc4e4401393920b34191801b04d2099432380130e3a269c46f87dd14b2031c19a848713e638c4473401384d208ac25882f300260094132833920ae031c0c789f314b2204447090710eda1f0c7fa43238d561a749c98956803709a413284bf12ae0994238801b06463a5497a884c8647099413484bf075a0bcc4bf92f50c8e247200dc01b0712268200dc41304ca09a425f83ad09621a74133801300360094135952f2b7e23bc493818f11c64634191919103a6177428e85be91df104c1358487127224d2166c9c911de0b341328269097e255a010c01300360094010882f128a18ec50f42cd88e2099413488ef097e0eb41c4826725ea16dc1668815109a1154243835d13e6040c4c189011e0e2522480c3ad04ce09ac4809391231a25744cd819b2b2124062098e9513bd23be1c48265274a255c238899908264d4c1c688ef086a24024ccc26704ca0e34ab788ee930711c49e649778d561a7439744bf8916) (ReplayFast.packedGroup 6 0x8602580f7090656ac38e81150041012e02581271421012e02582f31421049e1c18012822f12244dd4111867e08e205cc93f1f2d02ce3d194451ffe0b2c80740918c72413a046c6390fae3882044c487249101ae11184850041018e3e18fea80974b644948a0e807b09f4731402d85063a5a001c7f1223d00060318fa500063f843a68fef0dfe00b47f4871100020d6c3a3400180063f840358fd90a1a3f3437287571fee1a2401680011f7e012c76e8033007a391c78f83eb02721f8c3f091532186450c2b485672c661fcc6d885370c7a16142c092b1018e051a035c0031fc21d347f7853b0006000402585f10a4e018c7d28fbf1dba00cc01e8fe10e22045c1ad8f1f07d61f8c86191d30fe63fcc29b921c80c700047df803d00063f8435d92e300963b740008fbf00063f840358fcd0a1a3f640318f9504ca017401e88b7117a04bc2078e0f257e249c78f89d11e0101ae0258edd00ba000c7f086e700023efc019803d1c8e13dc1f9852700d622dc45e962f09fa04bc8a1840f1ece3ecc7078db1011608144628f1e80d7000c7f0803d0dce3924025800100c63e543a68fef09ee149c3a98fe90eae3fdc2b096210d121b543d494930f86437425d83bf2aa9012e01e80031fc200047df804b1f4a018c7ca85111f9a01ac9048e2d01223fca035c5111f9a000c7f0804b1f4a1b9c01e80011f7e22dc03589d300723c02025c0031fc2012c37285111f99012e01e80011f7e000c7f08e4900961d343a987571fde3fa47fb87110a423f648578ff30da223a43b080718e5e155c77d406b80023efc0018fe10d7622e486184e10b2e22dc8a1803d0a4214447ec8fcd215e389c90a8ff31e723d9c0fd87ef029e20947ca404b80023efc0018fe100723c0401f82e31f2900f6025803d1db9012e00182dd1fc100f60018fe1007a00b47f4806b1f4a01c40258fef056e000c7f08e49035e1b54022940d1e020a3c93f87f506520b6c3828fb31f9a4a341fc8867216e0d5c78f406b80060b147f0404b856e000c7f08e4905ba0b1416882db1dba3e947ca8fb3008a1fd4159403d85a23e5201dc39d27b100b6360800380d600ec7d980031f4a00f40168f950d9e0bbc49191471fdd00f60018fa5098a20b420788292186000c7d2803b1f6600047df92af05de3ce470f8ff329be249c780403b80063e9402e80011f7e00cc72382c7005a3e5401d8829105a430c207886b1c2a02347ec81dd03d6079479c8f67029e144c2d98fcd1fe645948b386c30cbe137c8ee852b0c7a166c4a1403b80063e94163805d00023efc019803b10ae21848a187e91c2a02340458fd903ba0794099804b1ece144c7e691650b8a473201dc0b9005a3e540018fa5058e01740008fbf006639244498e23239e3d9c1a083dd007a21b43f48e152c6e02340458fd91e720774099804f029e16cc7f986c323ba165c0ca83c1079a00ec025c1391e3d00ee03a803b024d00f60018fa5058e473c1ef8e230682224c0168f9522ca459c01e8fe91b7e248c7f7403d8cbe01740008fbf0066097c72386bf2c22137c2c2863d0a5600f442387e30fb238542ea403d8a56197c7b3826500023efc2648e470b0a136c31e88470fb217547138f39007a013c3e480b30222005478f403d8b0e05346de402d849e000e0168f3900023efc00182e51f2a1b1c1758edd05d23ecc15b82670a1e3f3402f848f1e02012c3f190fb0079012e0008fbf00660facb208298807b00047df800305ca3e5436382eb1dba143c7e6805f091e3c0401982e91f660adc950831b1fd20c542ad8734805b00047df800305d63b741748fb305ca3e5415b803d1046103cb1b80b8800700b47ca85231dba00047df80031e720b3c2878fcd00be0f8c1d981f11f6500b601685231dba392409d81391e023c7c0258077250100f61698274805b00b42918edd00023efc0018f39007a143c7e6805f01121f8c8618e1f1fe61b2c63241f187d23fca016c5231dba000c79c81eb03be3ecc88c8f668007000c37c80011f7e148c76e851f0a1e3f647e68f5b00be44647d982d925d6444c7f94003800601ac0008fbf22323d9c016885d112a147c1f48fd91fe6079c2ce85fa805b00047df851f07d23f648e98ff2800702e42918edd00be3ecc0008fbf1c920b64001807724ce28547f78f950dd21b1c27f848f10ca3c0486190fb02822732001cf1f0a463b7402f8fb300023efc28f8fd9000613ec432886d21861fa48e98dff1fe64b2c7ca400383e2017c0008fbf0066391c2b3856902720b6495c92eb0fc61f847f990c321f6450c9658db11f2a1a3440f87e5260216644f04001855a000428c8fe08003000c0008fa50a0e3f34372802d0dae3fcc28b8fd903fe3e5416b88a1241207c40f388b71f663d9c8a1807b07f63a3c88441ff800600b428b8fd900023e942838fcd0dca1b6c0ff8539258e01ec7d9859710063d9a016c0030a2e15542a98fd91e023fa40168f9505ae251c0ee81e7054a3d9a016c5510aaa145c27384e500023e94041800300a207fc29c801900f6085c45f81908003000c37382cb000200b43f187e121f6450c16f84e50a2e141c2aa85531fb23f347808fe9242a09cc7b389011f290b7e016840f117a0b2c00186d71fe61ae4971402d805a1312152c14f00a213942aa8551117e44ba016c9271e02000c00083c70662)))) (q (q (ReplayFast.packedGroup 6 0x1334267863924bd1b9e37383430fce24643d689710702258a3d6c23b105a5002373c7ef0dce1eb448888ed24e223f442287b70f7a556c48247ad8dce194c3d6897b20aa08ec4df8381141642e4416c0df10591eb63f786590ca6415493887ad10c318e426484cb10c2142435548618992133c4f290eb02ba487c2d347ad8c721ef43d6838113551b9e3f7821f0cb2194c31c86e7035649c426684cf0c721fac45488290cee1edc42a8485260e43ac4fd815d0f51215650586ab13c9211e255827504a5211631f87ac9067180c32f8a328d57132426784cd0c7e1dcc35547a98992133c26686350f5120b615691c683f307e449b45758fea129c328825320d6070c313831f0aea207a3fac11d28411fc626784cd043e49820fcc1f912b1174631c845188e611420fcc82d0fde19642e881f91426133c26686390f7a1fd493045b188da108c228c4cf099a0094228926083f312140cf819b03f2412c32884078d3a25ea0fcc19b033e20cc32c84c9099a16c40fc93ad080e25ec4b986510c6e42e406387f0880f066c0cf85b10342400420382ff147d16c62428189009225ec11f84a101ed07e60ae819b033e20cc24281a10cb216c4800897b11da25b43288e1722fa42e44b380c7108a25cc06f80290cf6133c26588a71156222c402957103f21e1c4af84312811211626484cd0c6e1fc633b962b0a8116c626584cd0206101c17f8a2b0fe219ea203c19b003201e403b85b1032a101c4fd45b18992132c2d848338f6e20ca2d8cfb70b623f0a419d55b130920c63db955a905b1fbc32c84c9099618e428486e68fab1f5491d48298c721ef433b482588264b7a40fc24f23f1206e31385748fab04743ea4803890a12841e047f58992132c284ce3b1c6e1424719469d894203dc87545d18d3a17444c247f190f615ba2e8c63f099e132c3f88dc30f0e15dc32c95710fb222ac33a457782021cec6e187870c06133c26584cd1466197c2e888910fb648ac2bb47f18c7e165c2e28603099e13343db86110fe238ec32c92608fe3180c26584cd238e48ec519819b020622923f7c6031495032626484cf099a03223f4d27b2a491f9626784cb099a197c2b694250ba119fe33f864d21d64c2c11187cb139216b2064c63d0a8203242d346e7899e132c37347e18abe50023eac119049e3c423e4c265005213cc2dd43e38916414c06e904b01de0f8a3d6c4c9099e38843b991488f534a4c2d346038af2289c37486028f47193424590530ecb131482546e988e6190c3dd86e88ec7099c27694328ec3202493746e989921334374470986b61042375c397085e393a373c5b3111a174a36bd3a90e52151646e88750a891af6304868a8c07284c51a87cb0e761f042bc86030996133435e897306ae38344a68103043a191c2b8887d101216cc32f8a1d1bfa4c944958de914311af63e5873b0d7a180c4c246bd8992132c2668e0d0206190c3918571231214fa301c57f0af21b5c30186e7142e2424331838d140a43cc35e46e78afe1b5c30184c9099a190c3758663121a1c8c29f88791022457c87989508d3b198410f84cf099a17d4921869c8c37087c26784cd0c36206c124469d911a1a7236bc6d70f821d8410f84cf099a15e42bf89090dce1c223b0c7c10af20e34384c6eb14091bc63ca91b68dd7087c26484cf099a190c41b886f270d1ba6739872327151b9e32187230ff51b7e05582108db71e542f546d78cc628d2360c0ab04291af635e86470c86253235ec21f099e133430d884510221f6c35e8a17121a457c4a846bd899613348ec856c8d731c8c4d346b78e461ac2359c7c10d15180e30789370c0618243598a450cc228fc10f84cf099a490a359c6030d66198c3308a2e8d6722342f8869d14891aae99d88468d3b133c265819f0ba51a36336936483f3021421281f88bf712048b145ed864e0f0a1e8c27504b5062e74d818b091220c419383d08b97323c3938c5e8b67133426787ea8b3b11fc232459b8bf238844eb88df0c2e220c4a94599891603a484945878b0e106420e8d408b0f2d2420a8b5e8aeb0c7c92280c48ad305bc18f45679aae1dcc6d345618cd20acc88f414d807e05322aac4a5086248d20a9c22302a618c22a9cde90bf2242a2a8ce9f09524b5c032453b8b96171c7bb4539861a0312289c029031e065406e958289ff122c11f44fd87264e9a27dc4ad214d13862ba88dc89bf3ddc7bd85c71ef1136e09f946e8027004c4cc43ad80260eb2166c01305991316009908a891f004c90943f38026428a1f5c0131f3d0fa600991ba87c7004c8aa43df80264ad21e6c01325450f0600991c286af004c8d8433f802624ca198c01312750c7e00988d881cf004c07340238026008a00ac01300290bfe0098ed485e7004c75f42e380263ac216fc0130ec90b4e0098e5c858f004c72b42b38026394a156c0131c850a960098e348533004c42a427580263812139c0131b9509a60098dae84cf004c5d4426580262e6a127c013149907fe0098a4683f7004c63b41f1802628da0f2c0130bd906be00986b28053004c014414d8fca1b1c3ea406780ce4742093c6eb12f103de30e911e80d70b3c773402185863b8a009c021024e09a413280f7097e01ac355869d0e6225ac00941278afe03de03593a511e9004e3e18012809705041ae401384ca3fac7cb831f0025) (q (ReplayFast.packedGroup 6 0x38c4664905b197d002656a8639189e19743d680090fd61ee43f0867920aa229c68a90632c52449c23c8d0320b633d23f5c73f15a900263d6865d0c721cfc5dd87b908fe19e445388a920c620248339127045e38c48388d0302ba002467a47e9979e38c469947e58cba58742428ced060e202c081906d0e3a1c8c7408d9a8f070a743c1810325391f8632e873f2c3a32c23d6c73f166d1ea639f8d268f1702446d04763ac3a2c9233fd3372616193411186670f96468c3e090f3139219fc9e086308e0302bca2146e9895648a488f81b104e91b9e32693092096012436bc4a70ac202ec46946c1893a10c496f46ab8cc61d04089912521de4d721e9c48704f20e5c1e946918c223f6a347c483249210ac139828524b5186e18395411b8a1cec081935c8ba718e42e940359012419c01a46038936044cb0d45d3a1a24ea201ac00708fe191c83e82311ce6052c01a92988ba356f46fc45058e0214122d9c3e90a8914262d09070800f142400387ef0c76087451a865b0b6642422d3c79501f5157e25494808a83183436045098f721fba282d0d30a0a01e42ae44cf8856532a266c471035619844cb440789521e3c3da425b8b1e4902003c603000e292a0d6c4a10cda101c4f440df8cda099c12d4007800e256205fc0df01e200a2003c007035a150405f89370ca217c42fb8a13148a14242c4866b130a471c91d85a71cb61d8a05fc5410ca218e411185f1099e133485c90eb126e17dc52285890b4e19ac3188985017e087c32e824f0fd6140c40a9365224e073c5014541926e17e451f45098f7a18e426784cd043e197424a88370c36212c0f495cc89931ef42398639269227da166c4af059906b600384c9035a28fc87087e72802031c50986390f7a142439489ca8993001c0d685370b2e157c2e984c90a8227d47928479130a16ae32e96288a83165c0be8f2d258e270450944c9800e165c2e981ad0a6e18e42f884c9099e13343bf84892792174406385410d1e38cc2d588368d1f01348bf45418c721324266886f0a81157e00386e9035b06b451f81ad0abe1ef431c84cf099a174c5138f2524e226144fa821f0cba4fc22afc5d31e4a157c2d5c65d1309157e5098f25147e18e426484cf099a2614513821f0ca649c441b90eb13ea22142d541ada1c21f9ca0081ad140a26c42af8a0d0d1b1964b0e41ad847a11ac0bf86390be2133c26687bd035a087c32e84950c3620dc0cd884b2b76084a0d6d401018e08f422a87e721c218e40d694230fc21b5a0d6c68d0cb206b2346c7bd02fe18e42f8868d09ca289a346c4c9099e133471985bf106e25722e9ca450be628fa129c23d2802115c22a80e301ae094a075cf1101d6194c2e945ab82ba1dcc2d545d3847605bc40d45d1a85206ec0be93c92516084405d83f28b6305f494593c9063e06fc04982108b4f19b42c481770312169c72d82670052140c34645a78cda1624328822304aa422490782668b4b42ec26290ea8aef122c9b040098eda42b2003c007001225622a2c267099717fcaaf4407898a447a004c00914890f9632d93fe80131fbc31c83e5043e197400443e58fde0f943358639099213345098985090a128c1e09473147e101c4fa8299144e20c433d88a910e24e1a203c83110890f963f786390f7a26147928937080e27d41f285b0880f101c209841d1406114625787952895101e3de85d107cb196c51a41f9a5a242ea0d6c65b145d03262c881c502ea3fe2003c95903f21b9c06484070fde196442a81dd099213340038a05035a087c1f2867327fe22a44d8887109164f842a043e592e21edc3f487870202282439d87e4835b1964004c5b3245d001e32c86910012001c267868f09961fc43de882908a2229c44595710ba60f940d68801119a1e2a284c4c9099a1514aae44078fde0324b1387e710aa101c42a85090cb2133c266857710d225ca2bbd0eb0c3a132c266869d094241ac0cd8103114a285a284c6592c4e031c26484cf099613342a0886f10e621c44458837111222a44a4821f0b4a19cc0cd876d0ee61edc34e8e3f12cd101e32c80c70992133c26584cd14321504437888b106e174c10f819b080d032642a84c9099e13340ae817f02fa14243d480c7046e032432c8577143215044378871106e22a410f8673106225ea2bbc0c90cb212c443040c98c0628e40648a208a1305f40bf86030a1228e44f888450f6e15dc355450982fe05f40ae88550992133c26584cd0cb21eb42d38a0b0f7a142493045a78cb2132426784cb0b4e2214443888b115255c43c386730fd31edc3de8dc312e11ea60be817f02ba180c3f48a211432279c32c88450f521edc10f955b12e51fa6242817d02fe057442a86030992133c4338a3913e2169c422877311121edc46d8e1d0f3e271438e87e890cf42e430e8855099e133432c8867130a21a610f925e90cf128488f81fd25bd215630186390c862882419c1b3037a0c7a129d2fd10ca0ab4129482d90ca26d236bc4c9099a25c44b189730f7a1b5a373c1f90c06194c3738ddd275a03ac83b8f11047605bc40d882d0d5726044198a3913e2087c355482d82ba20b44b887bd10a9206e11f845510ca094c84481b710360ab2432c11d023200a242ac4cf12f6275c4b3482d8cb21eb610f86390fe22152373c1f90fde19643d686e68fe31ef43f847ad843e) (ReplayFast.packedGroup 6 0x40c77984f7192e15be32d852b0add325e5e28ace991f29dc5068a7898ef29dc5684ba9941a29dc5688ab914f22ea4afc904e988f42fc8274ab9957629de55c8c47071a28346478c770c7611dc82788a9101257d4118815d298229da647c38d1b0d2ae6623838d1b0e31dc31d904f1152202455c4c77941a317e1c68bda988f0e346a04c158f2a10325e2d4b32c9a53023e2c7c50fd92ea6454880929f62b4a5cdd42f14b52b1ea428ac2826f18ec09b4ab9a9f63632547c1071a152a268ba8a8781e6272a53bcd7f019a2f6a530c5dd238d243645488b310a62432526cc1b186a166c57c4a4b89da149a523c1b5037e259c518951a948b089c9de4a4394d22a04a9a8a889397272c07080288437086c53b8a6102c22ae251fcacd15660dbc54d4a3d8cba196c5434a39955644945634a3786160cea047c307011d09062458923146205ec1204a35959a2b445458ab30226503a519cad31576166c5334a2f8f1a289c1d192ff07d128ae32d935c94530cec19c804f1461289e34a86990d2e0e8c89b4a2580ea438a510c65d2b39287e3388580941f1c5c0618534940b44a45078587940a161c6b04a1d967628662fc8d24942f203c33c4a159c161eca502c5871409284e3388a118f86283e89484431f6928363389482941719c4504c7c3225128165a984231a6d280e6a38b670b363662500cd0712262cea4ffcd07083a2cea4fdd26713c127d66a087731b1927ce1d186a110bd27c620d8a5a931b2b345458a67131a2aea4f7c61f251d27ae55d8e2115a5279e5698773157527964ed8ad293c30e5c20849df8e5a1cac0d749cb939600a24edc5f914cd2766a81927d0a4d274e290851700a9271606e89c493a34434021852687a312ac1e8459b82ca166a4e6d43d11dd235e27888d6939728c484b49c581de099a4e0c621018926ee18389ba937f163c3b549bb891651324dac0dd12cd26c621d82790132500a4c7c46d131d259e0df89669247037449149ab837e179c03982109343367c2fc8b6c9333122c30f859109fe412c07781949313117ca398a30930b19b4255906b223e071413a49818c0e4d624bdc7210cf125e60df936c92e74e049f1892c92e3541c4b6c8fb249514fe29593f30a7d25ae6258773184d259e0da80288f031e04953495f8c0e257a4b1ca3108d1257e01483f327dd257632d808c92b3140c2f34951866a0ce43649316929b1dcc5b94949882e2c524a3c0dd018a188427f4943883236e2035c06b1ffd24fe32e87df139d24ee5bb94371aa924de00c800d032924ce15294d69257151c2c04929ab6236a21f1c3e316ed249ead88690924703bc014491988e211b45e24911901222a48278da08fd71574a6382b28f5305940f9478b8e824d7233fcad50cfe0e14676467f8cfe4d3c485467f9b52242c56a867f0f161ea424f8911087a4b7c3f5491187160e1462f47a986f20e14658478b9b521ee4a41890b0f162b5433f890b12321ea44884919898e349c1b88ca292230de460a490d88e60ec474a4003836205bc001490b95aa0e346c8490991a60bca483d4c31c15241623b823091fb1a6491c48f580de076a476c307090642d419a86d5255a49f42df48e981f245d246cd31529c121164228d5491a7122cabf48cd817e42ea462c8a3074521163b98da48fd71ee456a87eb108a23123b1c65d0ec5231632d961d175d22fe82790df294d22f625092de9173204c89248b7a3ae50b2452c2bb05921b3ca3548a38d421a9c450c7471d3d226e0be821290db05ec077962687c7108c6aa400b8c9a0f8a003c00700151f1600387c48cff21b433f480d89161b9a33fc67f1019224e4498c4e901b00242bc880c912b127c241830723d248da449cd27224a3682406cad517da191c6cd915f019a203443a87230a863682448c6630212241a446c499033a058caff48898e3a54b233fc0090cfe3642442c6471c610026436800890e7196c6d0486d871a2b52435c4931a4d00260048d9090d309d4a634867a5e20b9c0eb47658cb62f8a004c0091b511ce63bf8fd68013002439c876516ed218632d8b688ecb2184242923b238e160485d86530ec921863dc88610f17120c3c58bec90c31ee456a87eb0cb60244b0e88a9175e57cc404859d0aa650fc52c907d10c21c74673876d018e05743f747eb8fd62f8a430ce6d22be3362418cced111e366a3c5d0a111521e2a39cc00916ee19bc25088311006454439c858090ab14a42b9483190622fb2422ce6919d920c63dc8ad51b420244454880920ce29646f4907d22be41c44d380c702ba1db438e88311a461fbc68a48318f722b5404888a920ce269c38e880914b2031c8af8de90e822b5408587b90122229c864865b0ae614a46d2953d1b3520a640490671037296483e9071134e2006063815d0fe31db438e87ef89ca53323f5ce6919c11f968bc8f148f5b11e4b1440099b522b5462787ad00111f8620e91588f5b18e43de96151b4100260048d908ec7196c623413792b604dcacf40099b522b540048c4f0cba1eb43b1923726ce41543db87e116c61c8c836810916d11f863d6863904460d9c3f28d728ec719743b186390f5a1214111865d093e4b7c26087b706ce58743f28cc88f5b19743d6848326ce1edc31c8679115242845f647ad8cba1d8c31c865d0f7258745d78679114e22a48318809224e))) (q (ReplayFast.packedGroup 6 0x19ac3d0957912b233d40708967126618b451f8433081925661e7822d0b3e04d2499c6070bd10e7e4ce9181093e120c4998433054e393c1cf839d150e134a499c483093e46044ce880b0dfe0c1c49989df0b1e52842e181bf07bd202e1839551101524ce8c0899d278e127c1838483216a0cdc07980e112ce202ca5085c3051e00641ef862d144d202e18390a5053e0a94a9f89ca87bf19ac3d085ee8743267415383de826b0f3c116849f090619ac09a923720b610c44b889b7079e08b409a8a1f0cd6504c3a2905b093e120c91b843112e24154a1783070f6e444440583f9054a277c60694e122ea52cca2e801d1bba35c209aca1f0cd60f3c116849f060e120c91b8c67074208a431682270536535c07987a1005251746d981391bde04d403a85ee8743120c24f923718ce0c1c1d08ea3078645e4396893306690e86241808f093e48dc633866b060e28fc22290a52aa229dc49682a5074231dc4ac85ef0a1a17a263bc99d2786272a633c307044a2614aa880f3232a111251ad1e1214a29da50bc35b0819262624f878d0f421e44ab991e092b301d487248ef93d20c1c2418daf07464c4c19845578e3a39f2116c3cf045a37f409686070f6e120c338866b0946160482a84bb0c72285c45388a920c6202447785570a22319a2abc21102ba155a477c1bf036a08044e580f31d79156630385892982060c0b981fd12b2272a1fad4c1030605cc4af8017139508b611683cf09060fd409694912936089433684a125a236bc4c4919509750fd61e784830ab2127425d89e90ce2160411687b70cd6504c3ca92db1aaa23bc4ca83f507f61bfc2f78e050e8d23be6ff8c8f039e28d40798ebd0a4655dc8a04559879e27a4338858120aa08b43db84830cd6128c4b984bb088a35546ff8c771c1e23bc49683e90f1a1e4439682852282152419c850f0ab203cc5228eb523fa06449a34e0f8f424b6c6474c778cd6160482a94611d7a007488188fb0e1e0a1436594b318ee4d1a702c62d25fd37fe290851f0039378e4ca94470db7070436d492ba54e03ea2a4c5811256152419c4c67813602942f3859113952fce5f98a4918cd377658a85f9193d372e36494fe9b7f118c0ad8a30946f476c51b4dbd8cd6504a6dcd2c72bc936be2508dfd285e111425d4d73887254126b8cb151742135463e4d558c7231c449f8bfc845b0f3c241822d27b934ce48d908e808f011c02185ba946f28dc3a349cf80de01cc9b2479f94b22b7a2abd07d139d0ad615a85e687c30cec606872e85c70f842ec403b838e00ea116c22d0bfe08b41e786710a4212dc2c082e3025a3af4881866b0ce2148475e854901e6156428f84b7086e10c42418a451396155c3bf926d14ee09f47354557948a147c2868521136e175c3188a2701021bfc3cf42e3890619b44f49473223e0714968949b14620b8c2ab833a94373c7409c8eda845b28341e784b7086e10f4338822d0b121604a5f8a1b025a526c336919b223d286e33883cf087a08b42c48581297e10c44f48d33013a14448718a1a9a671624a5f864f09ca3af42a480f31d521cf2116c22d1a6604b269bc27d05f134ce11683cf096e10dc21884830ce20894336858122a24b4418480c3147e0cec2ab8630845b28341e78437087a19c44f48581045a027405385230a220bb44e585910cd617943bf926914ed08b63db86392c763af4ad280c70cba24fc33c88a71152418c40489cf046208b422584770492078c5954d238cd622c486594749a2b1a5c1474d0b9fa20b147ce4d0388d228fcab485e885c712843368225223e0b8c06185d699eb0c1c2419371216907660ec8ec11d9e07bc7694ce789de32ea66cc69524ad33263168a3e8e2b127c1838483216a303438a872e997f089c85e4cbba6320ce2609c27924b6423a4c6c98d18250b061608ee69947187c4f793550bc9325e19a92ad181b0cec36a8334933316244cc4c0ba222277a579c65b0f5928feaa6846893b700a449180c4928f0c244a3498d9816166c579479f8b1e553497f81ae821718049b241078216041c6244509a7661e7a1e7c7b90a120f3c50f45098a121ccc4c68a1f1c9619ac51f93ea8a13276c566873313b62834606850913e23f6a284c6391b0e413c454880920ce36345ed850920f930360968a611e412a3e33681bb07a1254e4a988811bd1006e00d904e94c329845478c3294c304240858c0c93b71ccc4ed956d13b61ccc4c68e4b143e28fe6f98307090e486251ac1cf038e272a4edc9db141a0e34afc87330be228d44f8ca611b85276e4ed8f25025a26344ed928b143e0e3451f843b0cfa02bc0c08217037e272a4edca1f071a263418a87331fb644a44f289db13e2139415b82791f8238a47cb4c8f93de50442f585e9148a140c28089cb13be03cc274934a98ef46ac8974ba988362b0a4f8c4471f6a525c4f88a9a94ef1e8453b48d78ef2235a1e7c5370b12165c4c683a5062a19c43e194b309ca3f0427185ff297e0f3c7cb4b9b815e51025b7c02d06692b1e248849319fd2ae613391c6939f2efc4e78b8c94ef23bc1f4498d94ee2b3453b8ba90bfe2ae42368ac7191e2e6c45488b31012214c824898f02ba2b0c4c68a8b16de104c74a4b9b94ee2834afc904f18ed2b1e6478ab918ee2ea42c48a0d14ee57e482788a7115222cc864880910a650dc4c78ac71736) (q (ReplayFast.packedGroup 6 0x11cc01246ab8c7611c401245df883a177a2afc1612bfd0f3e2af87bf1a26157c3df83ce8ceb19747cc8675033a229c8968d6c879f35fc1e786ab1b0d0f3e1e78c3a94871c8caae49b781d23a6a2afc9b71572197424a8a430c7219e445388b320c6214c124819b1676376c24a88f72b9a104c683855f19f12b1e1c18ca895730f3c5218c18955b58a432d8c10948f19e433d865b0bf23112521c377136d28fe32d8c48947b4ea46624a3596aa449c6ac4a17850a415a4dbcd131afe0f3c31b8989136e19e24e5cb851c62306a4dbc8a720c630ec8928d869313196c32e8c328c33174c9d487290c324c7a461c6370c6a2d821fac5f917d50f3e46187bf13120f3c46189cb136e285c1fa8cad07024ea455688e104b6214ca178ac714790fd631b865b0cf2229c45990c910a60fd42e98a34942f2c5c1888b32936f0f3c46189cb136e285c51f8ce506d62b4251fc493095e19b412d91c7247651cc0e28119063e207c51f867b0bf20da466f4a3f915222cc8338853275223dc65e4a1788e6285a4dbc9b70c6e196c33c88a71166432442983f506d22c6c4c783751632096c52a43cf91860f3c4e54a3d91ee244c6784a35922632a2517cce5111e2f9a50bc4930c6e196c33c88a711660da4864885307ea12d420e8ccc9397272c1bb8bb71666154c68d84cb158e33fc20e87230ee9280635c8ade939718dc32d8679114e43241fa88b310a60ddc50049c1962e37dc56f49b786d22c824c4c8c306ee34622efc47129ed0f3e11286710bbe0f3a461cd87118635fa4c2c8a910125702461c639118524ce07280d915710fd63369413290a1cec1fa48c38cb619c43e187b9020219e439d88c291df058c69d48c3914e43249158a2a914b099c88f45e38086051a2efd1c7038a19b4257825b285e122c3e18a2e8ab307fc847425b8cda032412d80e301ae2194133825484b719b40648187105a099c432825a87eb040c51541878912061c11c439f873e011c54e439f808e0d3e1a78379070a32aa1a7c38106ea32d2188c65b0ba5096e835845f1382422212cc533062104d633685010bbe178c3188e9f0e2e1d1a023c3cf008e04d49b3422d8cd6504c3ca8a16826b0f3c023825911860f3c0238259278e37f43db849f060e120c33593d7026a0e7cabc914d19ea0384a6b89670f4208b42c78932826b04d41e78dfd147a120c02393d7246e4f1c24f83070c72236433c88a920ce27ac30087e70ab223b212cc259079e011ca65849f060e120c97883f5143e2294114811529721c7407994d71cfe0cdc01487a10e8a0f24142825b069d1566474925887eb0f3c023849f04b2532c215855884b309641fa83cf008e127c241866b0f2a287c91b843112e226dc88288950bfe50422a2c5ff236d132e0e687950995096650f825907ea0f3c0238307090648dc82a844518ee55448a68dee84b30fd41e7804704b2193c1128589093e0c1c241939f0e7a14c447785452aa236ba477c3070f4228d212cc66d044a011c1e78483011e261412c801111dd155e08a855729710fd609a83cf008e0fd44f28a1f114a38f428f89b6914b127c97894cb08560c1c241808f1d4626243968df312591566241867118ce16021fac1350f6e28ca04ed01d0572402a023ca3f079e011c6fe812d0cd6027450f855907e902761e784a30cd6011c6fe812d013a04d42418a9b0c0e378c50f90551a2a23ec38786cf0d92290c452809b014a14544e58a4728f5290e3db843914862acc712c60315a134561e78135013a011c54d86071bc6128c24184bb0872345400e91410efe081c93e8f2d15a5383e3d68aba9a2b342c106801c939f11fcb1442c185b20b02023c047147d1b2e4ca922107f617aa023c09d008e26543db8135079e19ac4b994130f2a1bfc96485eb01f617fc51940b19f3a0b0c7694047813a0f3c241866b1a2a383c2c485ff0d96273c058957728de011c8a0864f12a11b2e1e784a30cd619c400e88fb0e1e1b2ca5985809c1f34541e784a30cd6027409a89e51bff37fc4b14d15813a04d454d49639f3a342c15c88fb25d23e3236cc4830cd625cca0987950dfe4b241588e1f0e8e03ec0068d148a9355a44b1409d947e02741e786d90906152236cca1f079e02743db84b7025a0f3c21b843d20aa19b488f81c52936383a2a4c4bb094204b204ec3cf09064e7436c80a7143e02744e58227015e1edc1e784830ce219ac25184bb20ba0bb4716877f0a92441236cca1f0db241543db83cf090619ac25188b10976433c82e8019001a383e7168def0efd1b661e78483094612ec1e784831c4a10dc21e8a1f0f6e19ac716877f0b12193c4e686d905f21c2c47c874712591b6621b827d0db229dc7074e2d826a52cc5194e2588ce045438e83371c470bbc4db4e1f950e1d1a70ec48327b9216601988589c2b1d045154e0fa5b624b2702c2dd0586408264bd56301ea325a63bc43709060c1caa890a5093e46044ce8c770dfe0b84a9f8a87035d37bea5994c10796063a517c7b1145e1eca083c1071a42042460c4d7394620cd26b8c6d107b1355621e8d72991f128c1d64a8786164a1209ac135147f4f3c1e74959a24e341a116c3070f420e8c499862d08d104d61e7822d026a287c1cf8dfd060e120c4ac85a300ee45d46068a771259256611683cf026a287c1cf835b278e37f424f83070906) (ReplayFast.packedGroup 6 0x1cd48b08bf313163e446fc88a9115a419c4608c5305a21d625f9c65d0f592ece82d86c116ff0c1c2b64b1197fa09bc6044aad890a581c8be831e945f03a46334a19914e22a48318809224e38c46fb8cb6938320244e04a018ba230224e0ce311bee2ffa4b9ce311bee330a2afc19d0932157a4acc7b9026a256440785d3139e2ec24acc4830c6e203c33c88a71152418c8508b8d0f5a449c5e4905b17a5250e0ff8c0c922b30bc61389431896539443dc36d18111b665a983931691186645488091bee2ca22b7c19b2bfd04d63dc81348adb121407484bf28f2589a27bc91511cd04d609a8a1e879f1de42df4135826a346431c813516ce0f3c09a856d1b2e310c250866d223e27a40e2886509ee17e46cc904f197a200c4548cdd17c2202497a94370506351a27bc65b0cee22ac40289e9094219b488f81c510ca066ca17865b197a49e466e8483126612ec20981f302ba589c5f0895309ee36622b6c6031b2d11364018ad28697031cb034135869604d406786370c3104d61a58135008e11341e7434b869604d40238cb486970f3c09a83790695127659485f919d10d2e023834b089b4ea42e988df0cae1974441867b13ca2a2c40181c68697011c5534347a30e08e215ac0cf2b91071e553888f14f104d61e782b5038e04d42428c19094219b488f89e90232099c0719627009e50bc93c80a104b636bc17c89510e6a0c8465a42b5879e071c09a82b5094219b488f89e90232099c050942f044a04cc338927916760d2c32a856d14320d1a1a5cb3b0bfe1b621a3c02b13d2040c25085c50cf627047698f9d0162229c82e90db18d643242b742b596fe11fc5564135879e0d1c09a8485056a128433689e90232447caad825b07824b7c08182671b5e02840719279047e589c30f890105f2147c28785e50f42256458842b5879e04d42428223038e11342f895a50b1253948be86512c0e1cd439180e3063e3c5c281866b0e7a3c6415a89c9069511361e78135068e071c24e867b1152419c3918e73228a11342ebc8a910e2229c31b8c49101e4e54625449d8946088c2c485ff0ca2581c691873d01ae44745884135838e0f3c09a85f1093a27a4081887b0bae256633a89a08baf1284336911f13d2046413380a109da1284336911f13d2046413386370bae237c3ee88830cf2196c5748d3b20fa120c499815d097616fc02a83c91c6521ee2f885f90db226845f586f18cb6273a36cc4a10cda447c4f4811904ce028431b84ed0bae237c3ee88830cf2196c5178be7126638c483e8d4d02ba576233ac65b1bf21d0445390c91455175e250866d223e27a408c82670e4639cc35c914508f21db45e4818d0b7d12765c68723101e167209ac347038e04cc1e785c50ce219ac251849d044a27a408c9279223e099c01580a109ee195409a856d1f3a3b4c86d8fc28adb17742eb911d125913de05081330b2e16242ff84ed1fb63e747698fb916221e8442c85e50a1e3f4224ec67b1152419c2f584a30cd619ec454906720ba378c4b98dfe868f071c1e7849d285e19ac6de87950e7613dc33d8675114e22a436090c910e2312496f873b1456040c1a38521028e031c391943089ef17c4ad285890bca312427b865b0a5637e443d856c8ceb0f3ca1781c70cf622a4833905b0bd7329c73941c78cea18dc32e8679114e418c1e781c7167625642f886370cba19e4453866b1b7a1e5439d86d92192087c295856d09ee17942c18836838f19d431b865d0cf2229c8318243079e071c2f5866b094641744b98dff17e62c1a2f5c65d0bd6449c3d68cf08bd71eb459541cf8cba280489386b91765071e1e786751b7a1cec3ca866b0c6e197433c88a920ce229c864821f0db214ac515856d020613dc2f581cf038e49842c185e516120c7c29081468bd744a43ca8dbd01f617ac1ef8b090bfe187c2c88485047e43ac49b831e8db31eb482d8cf28ceb0f3c33a86370cba19e44539063224a126c124819b0db217c44d0866b094616248db8d230c6e126c510865d0cf2229c831912509460d2c3d087ff279e28ba36cc5f1134219ac3784675879e19d431b865d0cf2229c831912509362884081836d09461b6436092df1bde0d1e36583471f3937be290814701d2339236cc65d0c6e19e44539063224a090c5178483094619ac25d84310db237fc6f749598cba256268ad3a9181119d631b867b114e418c12186751a29270633d88a9177e270497a84831c6709ec6d74e2d828600726e2c01d1935329e23f8dc4938319ec45488091bee270426a8ca69bdf22a483388a720c6378c89286b91731378e35c8b7a98a74ea46294ddb8ef20634a5d4675893619d26e2c47917012c467ce83491fa92c2635c8bbe95b72b6c588816b16110ad615a85e49a772ba46fb8b209a37196c6fc4d1596da2c0c8928b3a924356cc7ed41e183c2248264bc48b192d276e51889da899b126426649578c76255a521c7bb14851b2e3659446913710e444d4cff890e4e6a4a4c419129133162f991be997b196cb0e418b88c6062a2fdc49d0bf515862538560929717d44a54cad8f725272200c4012ac132ae023867e89b701b426d4ca9860e371263bc4a522dd319e91b8307093e52e42419194988b11c49a94997892a265a1dcc4910771135e0ee84d6867f121c19f4c33883a359a608c493092a30625dbc6391573)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac722810306ba1c54153892983fe004c1ce808e904b2b54412865701aa1d8a412ce611bf113e609a84f912ba24a473f84a9104924a64948d9092bb13e44ae897f119d371615991c692ff104c254909c92bb04d44bf8e6289f304d427c8dc512ba39fe56685f70ce253944fa86110e71257656a8d3d29ca360cae9895d1b11383eac981131b05371609a89291b8a19647074e7d86c22aca6e2c6370bee196433b88ab100a03a436096072c4e057471f81f30336471c4c68a2b86e62ff2494c67115aa03a4b038845925218443bf88451fad13e609a84f912fe28ac538c6370cb217dc33b88a920ce20246e286b914e13716a1b8a78945713e42fb86370cb219dc45390c91156201451588cf8c6e19642fb8677115220244678d40945719bc25484832476471c3fa84bb0206066c0e183fb07fe10c40fb81ff1d3e020c51b873b11f628ac6e2497f95aa25fc5ebcbd71a7a555c26a497f8cde089425484832476471c3fa84bb0232070c1fb83fb07fe10c415981ff25fe3a7c3a3869511f632ec022801d12fe1eb463c44f99cc613e4735c6370cb217dc33b88a910122e347188c2689f318dc32c85f70cee22ac40283611c7e33e40b084f89cc739843b18df89cc322a4404893a9cbb2f8c7188d48927724ec5f64e5b8df61f92679c30d19e5395e2fb80248def51c470c82390c3a05d443286f69cab03a4245947104721fd40ba8a311cf1394e4dd827519513936074842d04f2423c48d8309058e0254151938e87ab118c22c83d4996332c44478bba9bcf0e5c21691eb0566379a4c2c5f7130a19da724ccbf032902160d080849c8f040c1d0428d81f61bb4032807b23160a32154c2a90b45390e8508a789c7f17dca904d5d986e0d9c6ae4e3b894203a470c96270c3a4b7ca399109223d2f3ea548866974f18dc1b38a19939e2f3a505cb891c62308a37bc2550dee051a4e0c1212956488a4b9c8a920ce4ea46764961915228644e0483197ce0f945d847e18ba62e9a27ccbbf17da0d845c6446f8c6e20c48dc88a9101225cc27c95c086c3126c91241359c7e38f41b08e3b06c2390c09a804712c107a62c4873c826b04d42688e4303d20d8409a8a0b0fc211bc236830701d2351c1c4908f192511be66e846f0fc3310c6b3865d092a1f82505ce3d1415390e71e83611afd2586567838119b907a633889610b010786238863b0cba12540f48677004a0784adb4e41997e063a4b0ce3d06c2258471dc7bf1afd28d645488091c75258651a81350ce20d8471e87c312c239041c18cdc9c83333c65e8d7692c312ac090948b03960714a428133062a0c1c86b81ff29420adc84784430b0e3c1479180b51b861e340f286b504fa25848014a359c7a0d8433886390f8644a451a8c430cba390433b4a3586c2310c4598853114e418c71e83610cba28d42398c331d2939065f081e91afd38f671e8e3f86c22d9a042c085083e07da71ec1351c7a134450f4e3d943e04d471e88ad06c238fc5028c049c7f1974b0e8cdc9c7b0d846218361026a1ee432e86390cf2229c4549063224e359c4048639099e38ea696cd2d286e2f2a5c3cb871c62307271dcbe11c62351a52ecb1f14ba506c5734e37988658046b34e358f7e2d7a3d4c4190f51384627780a70e1a149a1b0c67106c2160241fc41d107d356e2388e1095e7356c5798d2a953f29b47188a9e9973283c65c853486c30d8433680d5026938464598491083a3a22700c8a91a3537be2399628940b32f4624436186c22814581494392860a921a5c34b2861281650f87b906c228146f78b5f1be70e0c5944a05826a0d845028def8f7219746f786370cba04d433c88a9115a38046f993cf299610dc25692f110e20c1c63380c701ca07fc54c811f0e8a267496685c307be18b4751871d28622db26f9c6370cba19e445484831be5380631b86791152120c09a84cf1be742843d68ae09bdf174c5944ded965237dc576436186c2287a6d7c437216535460848d869a770e046044cf3894a458a4acca6901a229f21b0c67106c232b44ac4ca7891603a4849872f09160c1c0748c0c97ff0c1c25f495997fe329c4ac4cf1870630224acc36112b230ea65cc30f06bd32de08d811f0051256632e8df912b2329e45490670c6e290a4acc36112b231ae32e88a720c6449c6b04c538706330a4abc48b060e03a46f684bf212630349b7872f0e2255022ccc5d30f5a32e20f7c4a50446122c18380e90b324444606927283d311c40f789571d2a201c0f4915a939720245c2947d139507be824847112ae07bc74a4bff901e37e2523c4472b323ed2502c6710f8612b43358307062a04cc7258a0527d6121c9788df3181a0a140ff83371f2e015ca2e86d31dbe3f041678e1092b30d8450548cfa86e2f6a460ce0105f11d66467842523390d864ac8759026a0d84ad2849f0ffe22b43db8c09101e4ffa1b0ce1706c1175e3bf86370e46291c7f38e410bad1d6632e8135093e25643ff87b70c6e1d6445688c11c2e2ffcb009127093a568c40a4bff8ba63332460c13512b2127c3ff87b70eb222b45f98361118217e46a848c18cba18dcb008eb9196d0d8624f92df044616243289607155a1cf406b93c3023e44741b048ad890a088c18380e9145e023c25f856d0e2a589c0a8827b023e144a3acc49f0ffe19743db84850d82416c6de873b1766) (ReplayFast.packedGroup 6 0x19d632c8dee8bd719fc25886710cea089425787c31b861e1c3478307024215741ae819b00f60a4c20288670bd6246441f468f8c6e21cc33c88a911662024833885310d611ccaae84b50e3a2fb449d8413155119d63b18dee8baf0e1466a45cb8cde12bc95444f9a2a2112e18480892275071e5308e44806f071c01b4311826a19fa168c76d01f509de2258990838f04cc50f40678e76376201bc037026a019c0e38277062217dc16884890c6e0c4432c86771152419c33784af154648eca398119058e050411c42af8cba174a0e3c067006e09dc15785f7026a19c427c8135038e19bc11284810946270c91d91c728e6046482d899b1d2641d42ccd2c10de10abe33784a3026a19c456a89c320ba48eca398735020604641578e17058e56c430896271fa6038c2e58dc524f2258a157c12f0cea32c213bc067006e09dc2fb81350ce20abc27cc7350e46385c3088fd288df128c3c190b2855f18dc2fb86590cee22a4833884514020aba1a5c6592c5109de01b8276868f19c449341f382ba06240bb81f303360f42188ccd10622360a033c34b006e019c1a386590b310d2e01b8067068e04d46c84347826a19c41a3866f10061cd4ad886110e463f4a1a3c73504ee18dc32c85f70cee22a443888450bae1c8c1a58c4884ef04d43b189731bf1019e01b80670c6e04d456a86590bee19dc45488092b462a7a033c03700ce09da168c6370cb22612033c637026a270c91d8103068e19642fb86771152202483382d100cd0d1e91d810313861c54700812e84ef00dc13b42d19c62262c4d34277826a398c2fb865904ee11bc41842afa7522df213bc6370cee258445490671a2a58043f0412f99c2223c5f14067914e22a486490670d1e2c2201bc4f9068e00dc0338acd090e04d4074812f039f471c91d899b03e208e2097c13501d23a6cae987e90c6e196433b8c6b1875019e27c8347006e18dc09a806712162af42fb960115060894257866f238e51cc89d886722a1019e03384af044a04d4097830702422f3c2ae412f80ce04d433887c31b86241c08040678c6e04d433881d500ce1fa42fb867b11521f0c4b789ca80cf18dc3f485f7119e580461d4037890e04d433884a3039e088c01b8ad50bee019c337923b1c2e51c48e394730c2244ec00a88671d2208e493c83271f3a3e3482e82b91535019e31b8ad50bee196433b88a720c6088c25184870ce2019c53f830729960f0c75191030669019e1b08a8a806f128c24383a5062a04d43388a2f1c7603a470b92df03aa417411c95b10c220f1c1e58ef91f1a3f5c7ae8cbb12a200dc362869522d63f4413b82af00020b4440e8f9d025e019a0e7c671039e1602378d4c31d3d073e25184870c6e04d437886590bee19dc45388a9115643248338805039e089433789c324f2417491d91c7097651cc081819b082608840fb92ff01061ea400e86b9172238545cc47a98cde23ec98d88a0839f1bc409a81d5039e532c31b85f70cb219dc45588051152419c3d481a12c0220923d4c6370bee196433b88a920ce1ea4912844b2741073e37886370bee196433b88a920ce073c35c8b8c904b104c21b81f71bc63d7416e851f1ebd1ea635c8b828de304d46d086f117d917ae6b4865b14310d1e27c8637026a17ac412848b115a19642fb8677115620141a38abd156a0684b0087a915062b2425783c18cde0f021a3c6370cb217dc33b88a920ce0d1c57996012a6e306a467ccfb06c230a2456c82515aa1fa41a3c0e90916471ca72899b068d1fa631b8d5c8bd713e42f587e9122a22b446786370cb217dc33b88a920ce2114a9b8a80908b196431b8844922b1fa448a8a7085c30b849b74915938618dc32c8e6b108b489422596288fd304d456a89c30ec622b431b8df9114e22a483188090fd2449c50545eb89f204d433885eb108a160431b85f70cb219dc45588050906128c96f8e3b01d2386420982390ca2057471f89151319211627c81350bd618dc2fb86590cee22a483381cf1cd648ec58481030c6e17dc32c86771152419c45390c90d721a3ea9b878b1785073e31b85f70cb219dc4549067114e418c1b081ce8bd719c456a85eb1c32194442245eb8d1e17ac91d81030e2a22a44398df88e2b18dc40490671cba19d438a45eb9712308c4d185ea8d1f19745d344f98ce213e4347895d85ce392c26787c28d1f13e431b813512ba1a3c5d986590bee19dc4548acd0c6e39540748e9b149a17dc2c28659026a19c430887c31d4e490c2958d86976718dc56a8d0f01d2395474d8c372ba6383a347c95d09f204d43478d90949b30d41b08d0c8d1f18dc2fb86590cee22a48338397090e12a4338868f044a4bfc6ec87c3227127ee833880923d91a3e31b86b90d1d25fe13c84871cf20c242548397044a4bfc142828304e60acc74f89fb0ab91a3e5da8361170903ee2548487072e088c234830925fe10aca2d868f1d3203ec03d910e92bb416c27c47158d722eea27cc637026a13e438a895d12fe19642fb8677114e418c5668a3383de255c08181211c8a29324bfc13515aa34f44ab859b1b1125765d983a115aa040c32c85f70cee229c8318e451516233e337880314651c5609a8715104b233c5eb471589f204d44128715138629c238ac6370bee196433b88a90906390c31b85f70cb219dc4549067114e418c18384830952)) (q (ReplayFast.packedGroup 6 0x32da493c78b21da54da082d223020a12ac09081b1036e27040ff88ce920f0a74a898ca9086a241a48ac7c31229245e9e489172bba525406b8919812600a248ac66f095e542a489cdd1072e41dc0be8489254e4692483c11f02364a940144559860e156247bc66302261e2a467c0a9028d05c60b88181005115664d88558914b09e421d8d32907f0e241bb8c6e84c71804919426184c2098c42148318e4654dc3219084904b2b640d58ae2903f11e423f8ae085070a0c01447e18cbe4ff23d4c37706da2c723cfc66d11491c9e393841b21ed1c9e585842116791bdeaa795cc8d2311fc841464584f2423c609964d1235186e8c094d72af233d22bac25b0d211336322872701a237dc990854288c3105426643e3802600341838461002638249bb43d995ca2d640b58b3e865715d4597422d96f22d9c116934f0e6a1c8c2bf932901fa3bf419580cf019a2b721b8c36d16510cae52780d114a908b611687bb16bd091665d84631ae108b65af822d16ca0cac46a88e12192214c1bb8b39048a2dac87f8a6506e2270c580437186ee2ce41c183890cc62c9c30d8b12848b0ddc59c872308e62d44a7b898f071a0e0ca138b4714ca2c9c13c8487060e2ffc19a964515d508b61168b66800f052c003422d96be0f641b8822d25f64cc4581422d87b237cc97d849508e61c8c739811511aa23841c482e720c6214c25a841312ee040c122824b0336198411683e286e32d7c1ec864308e639cc46f88e10fba214c1bb837116764cc457b94f70706106c8c78af115de121c13c9375118e4e3456c437191c2214c1bb88df0fba11cc1c183892b9a104c37b8b2d162e0dc4583898f15be1e7c595822f018e09e40ae8d328def2ca49ba830708e6238442995cd11be1f745768231018e161c8478b148b33088c245808e8aeb0e3452b43d9871a299a1d0c92320a50dc659c9375162d0cae5ae828b8c86290a134c7b9018319c409a8313001200dc06082691ace18e41a788b310a6244c6bf4269804a12042518671026a0c4c00485f7018200dc134866f06e248ec70b91c728e6184489d899b002a3a4474b9627109e0c9c82e832b07b23e34a718fd322fe58fc1458fb886e300dc5f08037018200941898671026a00241b88639069e22a483390710eda269c38e880920fa057452c80c70742399c82843a18bee18e41a788ab100a2b3c0428c9286e318e41a788a920ce20242fb865917962afca0f8a5920fa269c8388cc7018e057438e876d216a399c67e837119010c4e01280c1006e04d42ba83a11b361bdc257866f039e471c91d89c328e644ec4cd8e910b320c4a37bc639106115d60608037026a0e846cd85750dee30cc6bf46f78bee196437b4575806e03046b343a1804a030401b81350946366c134866f01aa49e482e85f7006e128c6ff8c9284d318e409a80370182366c2fb8e36804b00dc13483a1026a19fc06085871afe351c2fb86591ace11b4248863900490e8609a82690aea19fc01b87a90cde200c1d047a9826a09a433f80c1006e17dc6218d670c72580237bcd7f09221aac5f04269818204d41348575238e44ec37b47158626495437846f7a47619bc25780c1026a207c32888e3141e1bc429a426984d2030409a81d5006e366c32c85f71886067c3d48d7f103e194470c90eb0e6a05747b0898b1446359a134c0c1006e04d431c82690bee0d3c4548809170e580469642699ac62f7461f82691a850e8638a8d468183030437b83a1104a061c2448e79006e20fc1868de7159e0e1c64940c181821f820c3d1c70fea48ec0e1831f030e2192456c223011e0e74729486b8c725572412c0c1006e20943f48d7e907f2b3c1ba8d18904b0e8437b824f103d03061d0866f0dee088c91d84851006207c1cb842b0bf603046e294db030d207e01b8a02874300dc6218037026a0e846cd8639244a12546bf43a18dee0e84254842b25bd0e8631c8135006e1bdc41283a1069e22a483388e7107e30746188c0512960ddc40f8c3d12ae303a41fc34f1152419c45390630dee00dcaf3883f10d628cc6bb951f158920961d08d7b187e350c31c849511ee214444188248743366c31c834f1152419c453906318860d84722810307412286218846e8743346447383a119b91bde01b8be10c7204d401b8d9b069e1bdc2ba88a9108a22a4833908119b921ae4738cce908b0e5c4bf848713f51bde31c8135006e1bdc6cd8831869e229c8318830907f579c1b08d08906335fcaf38c428def18e401b81351b360d3c454857517c20f7437b45758c7204d401b85751b3520968278d94903f24e41c68a848fd30e3456747e1806e35fa3d4c9391a8d1c564a58d988def12040af8d668aeb28d41a740378f7200da0e3c1c7147109a632e855e849f1fd42ba811904d2207c127845701c60c7c159937a8d23122c0748e550ded174e15983d0869f19648f1412f869e2a7201bc0370c6e04d409785d30cde1a4433f80d506d2349a2e9c6370ba61a4632c85f72245174e3b185d2825f04bc01b8637026a57cc67686590cee22a48338a42825f04bc01b84b1026a19c438a85f70f861604a728690839f122c07481ce8e2b04bc01b84b1026a19c433f94e50bd756c430887c31fb504be2f58037026a04bc2fb8831006e17ac09a812f0cb2273a097c12f0cb637ba347c1210b0117ae09a80370bd6) (q (ReplayFast.packedGroup 6 0x57e0fb80c1275a2efc31d8c190cba1204b0086771a0e057c45441f78f7207da12ad0df120507de422848103ee30645df865d2c3a18e433c8cb5114e22a465590631012419c73b907d20e2341c0ae876d140d07de60c8b3b0cba587431c8679196a229c4548cab1cea558c83188871a4a057473b85a905a2341a0e3c009038e07dc12a8135165a0c4c59b8675166109561958d1304aa39d443b8b3a84ab2cec60c8255143a306432e8495176e109c4ff8e4d18e10cae3df86710f8628746898c190656349424a86352c02489456391291a4d21de12a8c188f7f498c6898c19065607841c18ba286570e0c58b425583c22efa0e3c671195a19c4004812f1956095402383150f860d1c195859704d214dc2728fc109c63e5c13c8bf50cf6229c83195e7038d09562fb8b3a83ef1efc689402590ee237a004c255004a00240fb8cf88faf1f5c35c41f7a8c6344a004c02504aa002467c81f7150121160608b3a83ef344c250905d0902045c8e3819b15ba416c25d8aa324f2104c59d87b910522efc4f088ab100a07dc041801d18e1055e47088e68013009467c8157004a0022414c5f71a4d002659d8957090219c43dc8b09001217dc54f88290c720d3c45488ab1012419c4028bbf2c16211452c907d134e41c4063815d0e3a1db473387ef155d20a65598671001217dc32c87b90c722cbc1a7960b283e22a44148cae96131ee40d68b08965f13dc5d14b2d965e00dc6844aaf955e34040428c6c9613011c5df8ab3196a50746904157804a0954689405380a6339a012c02502ae09546a08b09098e0dcc63e4b0986da330a012c15716121ee40124b098af62c22595c66f095e193c34988e2918b4adc8e381b1095e19bca39923b044a172ca4d84690a922312584c37902ae2aea583c76907452a7623e8cc282af0954257815721322a72579c505247e3a7a54ec4af284619c454e8ae586da335254ec4870f862a72554c3791599112e4ba8baa82af12bc2258aa9090e2b74572905d20b612ec0ab8546954719bc257931b15463a7a2a3c3731629055e8e384af0cde51cc0eb81572212266c0e792792a4e1edc11280c115e6193c31886931366151cb014af38ce256c43088aef1baa3e741a48fd51546342c64f4aef86e62e82572caa915ba121c3998a9c95bb15ec09a4aa995520dc255fc36d15b92aa62bd82688ec30db45d846938c561a4a2fdc6390b3a19e438e88a90ec24d2a27ccb291cd22bb2225c44b0cde12bc11285fb008e13e2349c64f09ca17022fdca9f0cde12bc112923b238e172c8a885fb018644ec71e91050d260de44f28aa9157d2b161b68a6c95531edc5544abf86da2952554d5f9154e29e423d8ad10cb619dc454880928ca2b4a551c8fb23ed2a7e240866f095e089491d88a5238e51cc2e594910bf6075a225c66f095e08948e39151089604ba54ec4af044a04046e18e0b0df60c2c3f2444b808e112a541d61d18ad21de441887720be19ca538c5f317d528f651e8d58914b06b471e482d91ce29b20d6c65321d606b411f45b3964217e45e28cde84ab0ddc12a8cf889e313cc27885b2894f15dc70c88d302de18844164025804a2d221dcc7470dfa179212ac37714e20ee42538a8104aa349c68c8bbf0cb212bc337923b238e51cc08c81b102e21efc2e88cb5071207fc4528c7095032cec4abc0371a31129e792813487730ddc53883b9094e48ec8e3927902320ab41c4827f18e10ee6538811706ee2efc1bb89570f7e2cec69391b9115222cc4298d21197a0ee465a4a7f997a2c5a4f0c63b0cee375c32d8d1c92af0ddc3df84510c762cec6908d071ab6413a253c4a7072e50ac21781b91b5a1fd44ab48618cb22182439c65910e5114625794851b7a11443ca81cd13c210b49334255a0ee4f2407180d704a929c61bb8a65871a2aca52bc5f31a490ee683389f70eda21ac38e88090c72211482495c31a0e057406383b91cce31c2527c38d157529361b48aa6947318040dd8b9a946b2b4465e8aa6946733947368be689f313e48e34a23a4e252949e447bd8cb2124423987bd0c72107472b45e3a3360fde02485e28753128411283f707fe12e423492c11d3d0afe11284af0202370c91d82bf238d0c96323847501a20c949d488d511be210c3ee83a88f931c4c1af47298c9e1f22192c72901a20c949d44a19890a4582505d1db0d2a42aa227c44f2aa5280e0d9907a8597194c70c410f821e018401a42bd857a3b8480682cb1ff9280622b911682b7115c0ad49fb802200340ed42d7891a11a215fd2c118990af615e82bf05ae3b9215ed01f057a3baa4edcfd31dae07b479a47899e623c9c0f38ec08eb71b8c3ad87891ca1272e0078daa9383028404b802885db0bb412e8146937f039475749b1907e34441b98c8a9347266c8cd4899801a063a3c4c8990f110b4e055820e837b06f40d981fe84ab0ab430f861d223e095422e811d10ca0b4c0ad498d841e02a4a514985873a05cc9bd497f86f60da46374973a34249d40a346f58156183410c46ed88560e5caea870f18ca1bd4376496f815241ca4b1d135137d101e96d840686cb0d94184817092c302ac977439b88c60e6c93947e18a561f824abc119015205c410748cf860e233c4aa4913885e244a49dc601042104161838104905b03a4432882d036e276a467c48b11a603a411c88cf02de) (ReplayFast.packedGroup 6 0x18ec31b8ae68a5f53b4454451787062c9227ccb1f21022b9a278d0f52419114616c82dd1f59072e7028eec81bf0484255948b0396071406f80e70b650fd65a78a5b15c6507458d43bd92a632521b1c2dd13590c861878362824f17dc27c40b1874a03ec338923b024216041d280fb024e0ef43dc923b024a048415b80b10b8a14dc0808af306421d0c3a2835b0912121c1a38fcf1f4e13942cb83e71f82215c0a684dd1f2e00e48e58f02864312ac112832102010ef609380b10b8a0e9407d84ab044a19c41de81011b861d0c3a2923b0242048c1aa87e5238e121c656834707ea09cc15983ff1bb50fd622394e313363ed476f801505b23cec0f58876879309a4b148b66877b049c1d2892101f50c866e183550e8a1f92188d067101229644164267854a162c13342998d1e48ea093c127074a03ec91d8121143d09464cd91c6824f19c43e191c7074a03ec91d8121250e0e9407d923b024a0a6412884810162171425582250976416c88482211336538c8ab8127077e2cac0478779079252f48c9946b0642007463141278162171482d899b074a03ec0928123090212ac11286710c2256c47698e9310ce0d541a891931faa3e740938ef884cf1e843bb82a481932e6465e8b8e81630e9407d89c3062202c433f40b38b120894327873d0a5e13c2058c0c90902229465583a501f612ac112890f0246049413380b1110e4f2c228874306aa4bdc6478e93050e1ee41fa83bd013a147c29080b284cf17fca6085f9123102c61d280fb250e120445287b7074a03ec1fa84510cda12ac1de83bf04ce532c88f80b11a15099e13391c6877f0d6c9cc91b2877b0fd433d88a910122c544978a3312a637a45d042678a2e147c09184810956089413385dd1d3e0d548bc846909760a941de83bf07761b742ad89d292a732f462e492f952e154c53549218902534248cc1790051243e4f480c885f70a8417d40b18a46446405843f593ca12744d0941d07ea2bb2443c4811b5d21eea0e8b2890ef294c1c28b0489a704842558225060e121c48780ed22f2134a40dc307090e3962400c07d15e516ce1869096819303241d289c301f503262d983a501f6242c09a80c9008e38d427c45b3874a03ec4858671026a011c3e18cad0b6517e62c494ce8bc3147c28b85211fc63f0476f87f3238236c22d9c66d0956447caba8dc30e8624842ee85e1075a17e446b8d9f197a33a2064c4ab01924b8413a94c701bd045e163823881f71ee408b905b01f600dc0048b0316a639dc83188a70b5113e627c8a668b53196434140fb8f7200dc08b832b001203ea086c8e7180103ee2fb810d01f618e41a788a920ce202406085a91cea206c5c645a98c720d3c117c8a920ce239c60440fb8182120431c834f1152221c83388e7045e0e5c2158deb18122e34ab180fb02ba1db42d48c4a845f17143388611018217dc0ea822f0b6630ac0d08f5c8b67582c5c6422f8c720d3c454906711ce41546044117806e0cac0048117045e0ddc57c860316ad08be3388cad06ee09a42d9863906c20d3c5c288a92c1611fc4049067186a08bc118879d10021e6a39bc76d0fdd16ce82a82688b4f2be473b8b4a822f00dc1958009022e1ea21dcd61d1639045e1cf8671195a18e41b0410d893650546e64037822e04342d388c9077214dc01b8b7687731cdc1dc88768b4f0cac086836d19d90ee62bd867e821b045c464811710f6246419587b9026a4eb4099866b0b6603b4a5c8953022604342f883b91341043631c849b2b6e066c2d389b92c022ba4497810c937327e40868bcc92a718e43358135093626942f889530773162432789cd0771254e24d8639134a006c4d043b98b1219ac46b83e9077224b22d9c1350936254c2c4864f13c227fc0898bab137216cc08649ff8c72197412589a5102a17c43488bb093c31974b0e49698c72255e32e896892a7126c32e863906da12744d28677022622a45d58b212bda337a48cc32b0f7224624a0ca552c022a8248cc639127e389243dc117119221ea481c09f123121ee08b832b001221ec58187b9120604d45e287b91206312c4078952920704d49d68b8c910332f457e487b808e21ea43bc0c116c521ae23f865d134a56dc33b88419102001a419c639281e0da40898ce49053030457f47c591ce2df2214cad921022bc208bc7b9022d043631d849b0cba56dc4d2867700c20434454906708511efe0608b5a8853420401a4117822e0e561bb832a822f0cac2148009072a045c5ed863b0ceb006c6c34429801215bc19541178cea10a408b8ddf01822dda33ac56f0cea0ddc1b68cd08ceb0ddc33a876f8c0e16c233ac49b026a498c31c9595134a044c6c3456f86ee30ea214cddf022e04d21cfc37706da300a1cac39f12150cae0af8cf886331ee49ff42d19b9e02ac0ae856f042d07de054938e834b0e5c244817d279220cc4c641a3892a11cc32e821f0c7217cc6628bb72b6e229c454837b03560694833842913ee21ac420876f06320e520b4c63b092a197445388a920c62024823824b2092570c03081a302d207da0afc15f11920b42189c6071b9d0b460048c190cba0b4468984732c5215ec68c400780c2001c11742d194ca344a12ac171043107de4a080b50f89057e0af8cf8838f17dc12a951e82bf1ee400481c7167607dc06093ad177e057c50e8bc51051)))) (q (q (ReplayFast.packedGroup 6 0xb066b08acd055f22fc6c34291951634ec61d410d870e0432146c1091441091e31c865d0cee229c83182471b0e2b34143d4a71ac1091e32e84951571080e21c807d2b3506466248cbd181106360d5899683171a444544139872e514404c81708193532c0158139043205f403e86710f863b7c7da82d90192203c54d941b18c504e601593c70be201f433887c31dbe3ed4acd82d90cba18e4541940f02720e0c5464099845233ca03ec9c3247600ac0c891010cde12acabd812302e201f40dd818b031901f60c891010056048c0b8867100fa4b9c101866f095655ec1239385014645ac1568275013216bc862879707aa4e7a123c07d03224404015812302e219c4973866f095655ec143916b08a60f5c48d875f048d0a1e95b802a8407080c8e341918056064421d807d029b0c8c0a6837f154d0646015819124760956091812504a90646337807d095600ac338923b26c60644244823d1e4a22d451195b525cd064601592b70ce201f4973866f095600ac9b18191050e0bcc9d5875f0f2e23ec17d4287947206349d590c523fa39c20c8c67100fa4b9c015923b024a048c0b8866f09564d8c0c883d712361d7c3038247a73e1e5a0c8c67100fa4b9c33784ab048e45aca35807d048e242c32c802b24760efc33784ab26c617c416486390cee06444544247805648ec1df867100fa4b9c255818d0f1a1e4414381a9854a1f220c8c80918c62e84a168a9a831b4a2c5474099a68a0ab401480992881062e30380a5042905361be838719a904361bd8aa680fb12ac84c802b8f7200ac1d280fb0ce2257403e40b188361bda03ec02b074a03ec0a5807d060e12b4042813510c202c40748ca7211e1a7c3a191e08163053403e80b10ab619e44539063021a2c0a0a6c13500fa2dda0a5c3a501f600ac03e814b2a9638d20a5ca1f00560e9407d814b029a0b9c3998e4a829b01f40158cab0162052c02381d520aa0e9407d814d1ed216a44128a63114e418c3e385a7026e291a0a6c733029700ac655807d090e0e9407d83070162532c2678437192e16a445388a920c62c0c73b90a115c501f63dc802b074a03ec338895d00f9021625692f1090e03b404294b9011d01f61d280fb0ce201f43e1802b095a4bc40608537090e0c540588e4b011e0214655804703aa0d1c2728f690b2e3f040cf84e3148e09e47cb4085890e0c1c07680db10360cec6068085005101f601583a501f612b497880c1060e02c433894cb26ce10dc64b8c6701da03cc0708a991956011c01487a10e8a17dc0ea945d00fa45dc13389df142d01f60c886112b19016e5b193a9164900ae058802b04d21ee431c814b0cb2049c454906700b60ee41c18a43163d016e01582690f7218e4058814b024e22a483388a720c6053473b818d085606a42448223072e196409a83a501f619c4924846f061a062c376805b0c224a9c6dc82c7274614b403e8526835300ac13487b90c7202c40a581271152419c4048ded09f106365a693a91635053657d93a915e1052e134813510522d8c1578b24824f196433c410d9cee2d4a015c02b0f6e0e9407d8671276e32b206dc30d023614c406d80c4810b047c1cd40658cb21d8a02dc39709020a32015c57b005500fe3a28791125900ae1d280fb007e385c256810d005617c4093867f2aea16243a188d7075900ae086803f09ca3f0429b8fdb0bfe0e9407d84ad1c2e165c058802b056e05347cb828100b60a7463b842d2a8e008c3c987c880b719fc0ea8065058100ae1d280fb276e19fc32c8fdb1c2e165c05883412b3600ac042805b02963da40cf81a90a3e14847f18edf0d760d8a0a5d59b24ee0fec8f78edf1f4e000416186ef12ca2a0c4ad80c880b702c47da82db1e424534ad6948d22ea074c76f8f031ed20b6402d813b0521021633f81d5010a3da2086c671007e385c086814b0cfe4974af986590bee506c576410d8ce21f0c01f83a501f64a1c0c6867f1c2e02c482d81d5021a3d74042c2470582067c04242dda2d61cc2086c0b1007e385c0c6867f20b60b041d280fb29964a1c256852102190b062d488a71152418c83384291cee0fd2086c67f048e0754160810d251202140cf8ec5059e3d5a042c6590c72021433b410d8cf602140cf8ec505ba3d7a042c8ab100a22a4833810d11ce021453e42c18cfe091c272864f001a55e4a50830f0a3e19c400e91df10be1bfc34a926d0e62189c33d85631152031c1c58310831b19c40a5c7c3074a03ec01f94cb29660f2ca6040658b9a3da2015c597074a00ac032818d09ba3da479d885d0296067c3e7403f874a03ec2fc84ad068e55d433591290e861d143d883ad2caa00fc36e8fda807f139c7e083470b8a14dc05885db0bba3f3c7b482c10e1a0a047f18f970dca00fc2f042c1888e3ed416d8f212af246cca468fa705820b8a2fcc3a501f619c42fc87c3250e37744f2837d093917e61d280fb0ce217e494387c28bf302c433887c320b61cf41c5863915160dfc4a042478cb218e433b88a71152418c83386370bf239dc123819f16151cf6058867b114e22a483190670bf2197431b873d049612644738c548e7b04244b48c5a848f19742b28c830212091a16dc73d05b20b6c76f85251fc51cf654d8139229d1b764f2959507021272347c88115e118de5298a91224e29ea2fcc8e717e116ce39185428ab7) (q (ReplayFast.packedGroup 6 0x24e1d2807d006e024c0af802b019207740d181a506d208bc5ed41a5842a0692117c88f0af635fa0d2cc5f14f1068e1d2807d02be006c6724093874a01f40af849b005603240c280370b8a00242408439034617c431c81a502d2084c05480930732578ca5141a581920e94015807d006e057c3f38639093607740d2821514f20a345f342158936165c32c847b042a42020d2c639127e2a9a0d1c639074a00ac21c8481019201f40af849b030a56dc0cd81a3131a117425d41a3874a01f401b86590cee22a4833815f093657ac015848101921f9c2cb81dd03464d6c3b695f114da23cc43541a3893656dc0d595eb045e23fc43540c9874a01f4004815f01920e7c464802a81930e9403e80370b8a057c125863901920a041e540c9850e092c1d2807d02be126c06480370cb200ac0ee86772b6e22a40d59067034a2fac5d881a317b506960be8f11034a28f41b48ccc850f092c1d2807d006e171431c82872b4e0e34ac74287874a01f40af824b2bd6371a125c0c9074a01f401b85c5005610e4143824b0be20fd40be8dce84970a1c1d2802b0c7201f40af849b019200dcadb819b0356092c0be92c517a50a1e1d2863900fa00dc0af82870b8a0f2c1b595a6850f0e94015843900fa057c24d80c9006e2694af595b7022629e40d5817d02d202bc17d8ac0845f126cadb95eb035629ca064c3a500fa00dc2e280090192574432c822e819303241d2807d006e19642e2815f0056126c14382910be20da4ac7843905a10a4614383a500fa057c24d80c90c7600dc01589a51bae56dc08988a903362024aef836902ba092c6c34287874a01f40af849b0c7600dc2e283cb134a044c14388331b0d0a1e11583a500fa00dc2e283cb073622a4404815f093618ecadb819b019200acb2b824a85030da4ac7424b88720b4a064c3a500fa00dc32c85c500120324ae8824b0501032631d83a500fa00dc2e2815f0056126c0648397085e0a1c14895a71bae56dc454819b1012577c1b4815d159a12044954291916e3a12143c63b0b8a0f2caf58aa685030e94123c07d00123022064c63b0936032412383d51585091e31d85c50ce206acadb83d524d5032624d85c5079657acadb81ab154101f612380c900f9092ea0f8a8a848f00ac0648290842b235446f90630fba0852064c0c9048e0e0c1c48c62848f00ac9e38cd511ce237c4418280842b0924003d063043e092c1308006819300ac06482471ba24f1c0998185087602a415782870706197431c86ad208e066c10a85f106222ec2157c43b072e0a74a89945104fe00a408d8e6e850f18e432e8cd5050e19dc2f882150336239c46a9063049212646b042879152419c47342818cba1a0a123c02b05825564064c247019201f603e8cf0848f032415a41698432083c2f895ca819300ac064817d0ce212b40b485f1050e12c43e18281048e4f2483b8f110b62244c071861d0f6245ac86284f5122e3cb421d837b0779091e01580c902d20a1c14082c1048e0e04ad34247805610ec0be86eb048d0a062f883cb0c7233942d89615154d091e31c85f1071a02bc10a819b0aca2b0a0b4c28707060a1c25882470cba032401586710c721f0c33b88a720c6244c0b48ccc848f0a1c258866b005612b432e80c90ce218e43e186772ada1ec4454874320ce0fa4a0b876d05021dbc123428188760a04a03428793c20a1a0d2c42f034905a673b8cec81930abc17182af17620abc064863905b60c4424a847f0cba0e9401581dd19ca05a44de87df209e411c420824a82d311fc32e802b0796271c3759629209e05a46664311892a11fc32e821f0cee503cadb88a900c220243b88231016a00d216dc2af050d08be31c822f0ced0abe01593c7197a0e0c6c340c982660b6c19181330c7200ac064841b055e0ee433f849f06220d1a20dc41b197a2f9a20dc3d5064701f46048b8d283a312216dc4f705b50c4614e87d085b72ec431c83110cba19dc45482db090200ac160843b1bd60e5c191431180fa13dc60442db862219741dc838105b50c4603e8a3f062230221faca7117d90f5632e941a87970abc67643b9976204dc66a439b9bae33145d642c187362784160439b848e0a1e1438cd48647333431c832281930a1c0644363a83a367a1a3cccd064712641468ce4855f17cc67440c9858218e4064824706460abc6b04323ab1e1bac01540c9848e03241438acc8623507c5c642e380fa3022064c0c9050f4f1c01540c98582197431c8677114e418c01580c905c60bec12382871b0d0bee0be8489072e10bca5142e38582197431c8677114e418c12380c905b60b8ca5382fb283e2f9a17dc2e3005610e4240865d0c7219dc45482fb1bd62ec217dc6390932269408183dd093e118ca2a42e3805610e4240865d0c7219dc454906705c6507caf8876d17a604e485642e3805633341cb813929450b6e66a941f17b50a4603e82908583091c15ac07d00560a469e38c3a848f091c1c3838118c5091e0868a9a84070ad47508c04819300ac064842f0872104c03e82470be2080c0be9077042218cc0cd8291058215946b042c18cba11cc4cb42038406091c01580c9085e10e42098639058218e432e85f108e657344cb884d03362024108815d209229e4b0a8be6848f080c01580c9085e10e42098246840700ac10180c88593229c8318e771ac1) (ReplayFast.packedGroup 6 0xe9407d4037874a00da0acc159160d057e1d2815e81830774060426983ba09a2192c4ad12e10c8e256878286330d6c40542e388e226ba16ec9d103290abe30e8ca284a70414004418ba832457a054c2530cba02a401282af0fce01f40c589cf0f5a2e920c5c0250316337214cc60d09ca57d4482815d018e0b7475586d10531062e2bd82e30c7602a43278bc509ca183433f86590cf217ec0c54253804a094a171c025055e02a43f38bb085bb183475594bf04c7162c3be402593c20094502412b8a1e098a054c0a919d204ac32e8635015201f44bd8cc28257009460480a98632278401282af015204ac2428a8b073e4f5c1b58c1882572784054802500fa2a2c0959535171904ae7348b80815302a403e82af05ba10f43bf812b055e10f403e82af14324eb439a82e30e4a239c3b9837f11ba40446498c9b10ea0c74a1842e380fa0dfc63e42dd855e02a40cbc48527b904ae1bf8c9e81530c6409580a905ba0abc03e86352a6a197447388d520c6065c219843d05c5065e05589610626066c0da81c1032e2f4c024849927f2051a095c025189604ac16e8025266615ec6214319997a367a054c3190cba0b74054863907ea0c8c6d285d10af60c92191c5f3122253ea18cc0a9004a574216ec07d02d332f46a640a980fa0abc3bf84a3004a02a49d68e390e6a28640b483230cba1c9418c8c931b3209bc16e43239622312c39282dd8ee640420b4c07d004a309c1918d4681530abc16e8025077210f4054839b094612ec22b8e4f08fa18e41de837517d635bc1cc849902d10ef65c68c4b02d6275c30b8974873718e4012807d07350ee6012863912ae0e7e1bf8bfc8737255c613416982ba05a21ccc65d0a5e19da171c4750f0a2f4c5d082e321521e6a1b1c98b1fd50b761b1832305b90d8e16e80250632196462743238cba0c6216ec2dd06c601f41578323275a36641bac65d01190d8e15782dd275a009403e8c1d187a0c3461f4323a75a351a16ec639004a01f44ab8c271896313c0d18b8c855f0abc66a82af05b90b8e23a826f05c50abe15783830646337423985aa868f070483943258be63662191c32319aa0e14191857b15990c8e1c683830af62a9a186c72119890bee65e8c1e85c7105caa142dd804a2624b0e42db842e083c3068196836706cc4c242d3921a346a168c383154d0b061bf8c8c856b05742a042af8706094e0128c0884770cac00d8d388377413c6c3418d882a06320dbc65b0ce5060e2548410825700945c64125818e2412075d10b132500960758a1f024a471c0d8866f095e51cc91d92b71bfa009407581b7044a01f440082af037618ac09582f3232654f45058e9f209a0b72095c58b030613cc2df94e91b6a08ec9a54125804a03ac33784af036e01f4092812b247506dea00800325a1049609280eb025d049603e80250ce204949738505091a12bc33781b6824b01f4075867f0cb2009433885f12476048c09292e704ca19ec12988a6855f18340124299a6964352146c64f0b7a16fc2c6828189e60f42129c88b238e1e1c327819b03720ab42ea916b09e6160c8c885c0836f471c11281b7036255ac0dd915708d218ac1868265055a13cc2df88f9297a54f411dc0410a4d08be0dc94ee8377193c31885310e5104ae11786010b1219b40dd85e700f204aca598531017636d4a9e422f8c02162433681bb0bce12ac895807902460994a5f40eb804a08bc4e180eb19da0db4693422fa56e08bc11d836d199908ee11789c3256e341a117c9c3004a48ec2bd8009020608bc11d865904a62b944c7884b219233743c58ce484a70da4572422f804a094c4e1857b001208bc11dd1c724760464156809f095e19bca39826501d620044e192b70c1a1bd4525843d154508be65a8d13092210540d28df51a31056e3b08bbe821b0c0c10e832481d750a408e811904ca06ec30086de804b0094086867101d61602086c10d0ce200948e381b1095e19bca39923b10ca0c7c0bd9627122904363388025053203ae8e381b1095e19bca398f25044a03ac3298003250602fc31890b9277e4b9a001c23b000606c443482ac800712ac423911f02de000c312815a804b04340128ad3045e0d8c674422f97d604360128281055e04346fe8d87159a507466a410d855e009431a810d001253ec40488a9045e0dd48278d20845f2934559410d855e0a040128635021a08bca7d88091152413c1c08ce4845f0e0403e8cc2821b06ec14694fb101221344c78ac3021a08bc54d42af850237f41578bda845f1e5411742af804a0ad453c4281804a01f415782810cfe19642f98cc5283e22a440494fb19850a0601283f505010ad61c08bb0855f009456a8cc51152202403e8a7929f62aea146c07d157508be21a93fa804b00941178f25138615ec146422f97d600964e180092a6a48ec08189c300123c94012822e852310545e9428d8012366410e92b7051a0f2c6928d6f0606125c192428d9b3e0f9467442878be614ac33988a72192222c2b9937d1b910a0633f865900fa02345e441a38be605ac4ee402583460db45d58baf1c421d042f98024849717cc4ee4247a5b64f4a117c1a317722eec10ac5f3011906961bb8bbe834719643b2418193f657bc87880fe819306040528218812714d4959407d874a01f401b868d074a091c0648639012503260648dd10055))) (q (ReplayFast.packedGroup 6 0x94e73b8d6c84972acc1b68aa6840b14a41ea41a592ce4f6c01441a3a9d657d20b8cabf15bd05961ec88ef02c205945ea411d8846124c5db4037804a00dc004811d1691049e404907d02ba03b43f7411d806a134c03e4037806a0094337803720aa1f5406a8f1102ba092c12940379386047401b81a3004a2dca01bc02516da471c01a84790c720e9432c85c5004a00dc4d1864f0cde12bc47185292476040c59d8b2b0e821db42b990ed0f3500de01b802516be2cec1b88483273a151a01bc9c3006d04760128aec820b2e341b08bbe816b2e3449c8bda811b00945768b0300b724342d44035818200945b38025005603045a48bf3006900de01292fa806b00940608b031386023401a866f1006016a01ac025018200dc0468035050d02360128171138600940608037011a04d4338866f238e12bca398861020a08143d4408d834a009401581350182023405a8b3f15c22d045a28471069502d601280c1016a2d5420b86590f5902d601281350182047428b811d016a00940608b66816b009405a826901821864093411d824212ac012813501820c1c1ae82930aba21840cd86af0f5a2d346548389161d0236060808d004a2d7a082c7ad1661023601280c125f5016e012817113860094060813510c20e6c01b923b238e0474ad886731152419c082808d00b5041645e85771c76053c1ff81051d3d0a1e4e18025026a030425086712476471c08c811d050e0ad40468b3706da2c9215ac4a1044a120c97f8221844212ea143c6550cde089429a809311c625142038594811b030409a8861036e02342f98253966a0db459142058aee053c0828dd8836f030410a8b60820b0c7c2bb848b146e3364514408d811a4ffc5914035804a03045b38025018204d45768477043a06dc8e3923b023a128411280fb020a120c25d822108d20c0401a953716a61b64a4488d4806b48ec08e81190cde471c2508225080e070c01a82b2820b0db40824035804a04d4060886101f6120c0ff84bb273a08841ff8aed25fe15443a3869519b21df465d8a2924fa16fc2f88034836f009442241a5804a05c60608b02820b030459440b581822bb201bc0fb00122bd2003c8a9101241244539063208e419c24a84710cba18ec11d9071006e168400340378c760c4201ac63b0fad0096082865d034a02a401b863b016a15ec082865d034a02a401b863b0cf222a4a3e8105004a0e9c32e81a5006a18ec32e86791152419c0b8828b1a8d0096082865d006e02a448381b7004a00d66bf87ad1a8100960d281050c76197433c88a9114e418c0128133006905c617184151ada0b4c6b34125803e05c2082c0a9006e041418381a50c7604942419265246e4f1c2cf857b08263124617833f188614ac46c83450e464d3446e8c4b0c1a4c744764125815200dc082880f034a30ec238857b2c52310a029d56d0e860eb201bc0530cba069431d80a9040a4994092849b144219e40818113114e22a420d8d6d20c620240638e77120a00dc6a64125815208142bd926500a6069431d832b1a42341c68c84991a36288445481031012049420d4205834a014c31d820502be19d4102837702bd0816102832b06ee3502102c1a500a618ec10283770ce908160d280530c7634846898495209e229c454906310120b8c82394fb2092104c0cd82b51a49014e05482050946014c8678a2b183108160548253040a069431d83771876361c91d91c71e4a4adc32d8103023204740cd82ad100236442bd8141088e35fc1438d8c847711dc454953111650816054833f1832344c91d91c71e4a4adc08c811d055a2004693823b01ca111c52b40538906128c25d90cf24ca02ac91d91c71e4a046455182ad1002081429380e509d2014a223c2650156183427686f514960154177844088571e842f440b58906018633c90a1115100d6404863b208e570cacf838900c202d44cf8034874f126424a8d60868b1ae44d3842b1885094e1d2815f04a615ba19fc253184d08ee0d28d071832124420a8f2510e61aaa0b8c43b02e233fa0dbc42f067d06960d280a9090606dc52093ad01d2377c11c886d028e05bc25192df219e082c4aa8a3100f2276465d895129aa0ce20dbc1b7015206945df84a3219e2bba0dbc23b068a197410f80a9034a120c9eb9237119e4f1c183863917ce15ec46c8be10e4654dc46a88dd11be21d44419431036e031c2f8853f11da2faa1a2c0a9119e111a11dc0a9034a233c9e38bc8834b02a40d284a71c32377c46790550c660d141d3865d047610a63d68d7e874f306c61889890f590d160d280a901d2386431983452b3e040c20d4345834a02a446784a706ee30620d2c1a517b50a4631c84950cba087c236959f0cf20d1445488b30f9a419c4299417074e3a520d2c42908de18e40d280a90cba11b4acf867902060e2445988531d2a104c4bb829088df06940548447820a2e32214c429088e19746fc88a908a7419c145444797920e5405484ad010a4bc42ac8389172d10ae076909e885302a41298b8c883702ac0a34139885e04e220bc1350f7d104624086ec87eb122c45643e58c7e13f20e7c4a7039d0f563319106877f0efc9e841f7887607da1e5c48511490ef6ac492aa877328bc5bf439f81ca206a1cdc8c3045909a6134855a835b12140d643998c7208b21bac32b19ed009618a802481f7) (q (ReplayFast.packedGroup 6 0x18645a848b02e100fe0048b5e80371ee40548b29197a2db2004c7b90012006c012803513864eb4030848301da0c1c042833b0e3a052c01f863902ae03843dc88151152413c60f8a491a5d055e57a865d103e119201fc03f00c2002400d87b9006a03b4183848306761c749d681570c7211e43ce8c4717cd055e030800900361ee401a80ed060e120c19d871d0c7611dc9009436807f1ee400d8035275a009457687b90036009401a800900c2270c076830709060cec38e814b2972128c2348085181a55540ac8391066a09b4395847702ae19ac01f83ad14ee152c88d81af0b26056c0af89492aa20c6465b899c82bf11dc31c81a302ba54444a6850882b7586457b415780ca11920a5c4a302ae1d1415441358f7218ec4c18911286d018603081078f7201f40b48cc280c31ee400d803500124eb44e180610c72203c33c95af020d018600d8009138604d200dc00900364f1c0a5401b80362834030401b8012006c03080470cfe19643dc86390cf222a424180e1a1422f22030c0610f7201f400d8a3501c203040af8cc30f7232f47348bc281c31ee4054807d163232f45a1406180361ee403e8cc313c20bea00dc01b0f720184060815f001207743378225074a128c0ad848319560c1c04789830bee19ec45490670c7211e42cd879b0f3a2fac3b6871d216a03cc070819102b239042a64191873a174a0afd23b0ca616948e3415b8f720184060815b0cfe057c117865b17cd056e3dc86591306041eb0e8bb080c319c40839483020e32ac32c801b0012120c3dc815b0c72018445484792c5242845f0415b8cb2002424187b90c7219e4454906708f242843ce8aed0e3a42d407982f2820f041c00d87b9015206dc33f83cb15da21ec5b64107803619bc0ad8a35020e32aa0adc0090036056c241866f074a299c95b84c7238e48ec91b83bf04020c9400e8a9a82b71ee405481f914a9006e3dc801b032232ac4c1800901820c1c24182150c7211e41a788a920ce1e7438e8e8102b6071c5f34215995617dc3dc89831516067c31c9601156229e47238ac283230854242801b050e064431c87b9001219744f08679114e418c5248ccd07162284631428795161974b0e8aa6842b006c3dc80c1042a19fc143815f17190a1e3dc80c10cba08ba125c43127624e72117d61d02be2ec210ac7b9003619644c185f714f219ec45388a920c6419c3e2951f0895006e50f801b20aa04d609a865d050d07e665e8a5e836f196409ac7b901525874594401b80121ee400d8639036e04d433f86590cf222a40fc848321422bb20fcc7b9026a19fc32c83a514ba207cb1441b78c721ee40548cab0cb2018445481b70f5a2f820dbc0090f72585c05440618cb21ee433c401b80121ee400d8639036e120c655865900c22bb20dbc01b0f7206dc56c8a511cd22bc20dbc01b0cba1ee45338aed28362ca200dc0090f7202a42418cab0cb2006c31c86791152056e8508b8c803700243dc80a9090632ac32c83a5003617cc31c815b214a10f40db8679114e22a483188091cee2f4c14c8d6e836f550414e802282b71ee40548cab0c72196433c88a71152418c73b815a803700243dc80a90906006c65586590cf6229c45490631cee056c21e8323036d056e00487b90152006c24183a5094604143a287a102b606de8508bd282b710cc8fd8a031512055e1838483216a52e46054105860e186a00dc7b901524d9c004c0090f72006c2bd80c080131ee400d80c109460414337800903f2055c655867f02b6057e3dc81dd286e2044470908109aa2f1424e41578f72006c082800902ae128c060866f03f2260c1bc8bbe82af0414337801b00121ee40608107195619fc0d68157158a29ba0abd4371022055c55341078f72166c4c1844d14f10416082832b0036077407d86391576309c3dc893e820b057c023867f0cb21ee400d80c10c7211e44a581b7020a0d3c07a88a72192119438e8215189630640838c492a7a1d0442a42158c721cfc0e38d20836f1ee4023867f130606dc82a8a68836f18e43dc8e7c82bf092c0af8cbd13c231220afcc090e7e32d2082c6390f72260c082401b8f72006c2bd8034803708540af80090cde006c3dc80470cfe1964117905510060e64ad881b70ce622a48339536845f006c023821502be18e433f865900121ee457684770cf222a440490672bea08c4a7d815d018e16743cd83c90fe22dca10ac15f00120e9400d848309461ee401292b702e3471c0d8866f28e648ec11285cb293611a42a488a3045d057e0af8b3b02be2c0c3018b6c82bf006c3dc8025008e19fc32c815f0fce05c419582151a4905c63f3863909461ee401280470cfe05c449f8c4b061a426461341718fce18e43dc8025008e19fc32c95a70cee22a483390990f7227aa0afc01b02e22efc15a87b9004a011c33f86590c72062c195830d02be3464692867905a722a44048298856b1ee40128ab282e30de43dc802515161ee40128e248037006c004866f0f7202a403e867102e20f2c40186110efe56c44a68fd682e30ad43dc80a900fa207c00d800905a605c410e8b290f7200dc4738303197a235499a8b69285e2d3a169c2d30f7202a41bc8a5485a732f43dc80a902e239a452f401b850e0ad431c801a856b1ee40548a7f16650a1e3dc80a90d1d006e3dc80a900362db2134d33511a9) (ReplayFast.packedGroup 6 0x1840bf860b21c2335409a82c080c304749a88c3b025e175c829905500c2031c6bc88311b0104be097813785a22b3209ac4350cf904be08e86670122129432685c50446122c18381fb20a64154870904b222200641538595062e4b0c853411d800e355c0788091090a4f5c08e810700fa0df4093411d800e047404880f1090a4f5c24f87e704460c1c82a886d121248dc9b38cf508261edc234839102b204142b384790e861e9c96186310c661e6c46d8839076e09b419b894f144e00648a694a0824f001c652411da7aa03c2083c00719dd011e3e1804681f7001c62840f181aa01f2070c00705562b5a06fc0071aad026622a91ae8123171404c8091238e06c4257923b0c9a19a411192d122a250040618631277e228c2ca40d5800e43fa04cc0d5071a026206ac09901830ddc55940b5800e465a059c4bd15ad02a60038d28813302449948c3b01224ca404c90e1025d0266048812f1b1a018631f858520a6031c82a8d7f0e460182048c0071a520de403e408d800e369a03ec00715ad01960038d9280c34ce46c34047800e12f45654037800e361201ac07b133900ae22a911e804b0c1c2438b6f1269006e07690b480131844798400780c2001c3dc807d095a4bc4015801b001200940238307090e19c401b803500c2001c3dc807d095a4bc4015801b004a32ac070838d114e418c5618e77151500d603080070f7201f425692f10056006c0048025008e0c1c2438671006a00de11291790f864b9cac28100806b00243dc8007005601f403084ad25e2006c31c803518761ee403e802b004a0b2465540358f7206ea00dc487085e026409c839711765144141400781220194030801b015218e404684ad000e04842ae8473006e02cc00d84ad0f7200d4090855d08e600dc183835d00f602d4a5080c10cb2196c6978d49083a037c13d8c44818304842ae8307095a0d743dc8035003611cc01b80b50aa619e423288a911661c74833885313ee50e43b681271a6102d609083fb071225da059c7b91786413c4598853071250e45c98ca9178100de183812106ba01ec3dc8035004a00dc5a18b450cb6037c0e6846511125282003c0650f7200d40768315004a04cc00d80a90c720234239800701662e0460f865b209e154c23288a918421c744049067209227dc0ae873681671ee40f08bc8800f1ee457a8ae11686001c82740a9803602a43dc80350596041a054c091195641540468659003611ccb14838d156d0246046801b18a50196032808d8012006c6a040658036293a030c06100360e52030c01b00121ee4054802501f6350201fc38d05a1006e3dc801b018200fc23c859b00ca19bc059809100c21f5406a83771a49018600d803f08f21ee42cd80650166024402380610f72030423c859b0122108c33782230b12441429885ff0119024631c87b9018200246c68d87012222a4833879b0eda52ca059c0650cde1ee400d859b08f218e401f80c103ba0e9400486710166242c32c85f7069e229c45488ab1116419c402879d0f361c743b680b50846047453292e70f0e055c329822303e61a4c31885830b1a17540cd83d1051a03c491840b5801207743dc80c10166242c2fb866f1b1a02a405a81f302ee06242c382750fd502d6004890b0cb2558cb0e8cd4815300245548d1280cb006c3dc8065016a108c05440b58c721ee40048671187628241b38d6080cb1ee400d8479007e030405a8423026a019434d86390f7222a4459906710a61e74ae6871d140a39ec60441358c721ee460884b5109621448318883069e224a05ac6390f7200246c88c3b2aae067c1b096011562344c6b081031b0e071c56681ef197a3352059c0090f7219c43ea85ea811b089433591050166581404690d4815307741d28009142502360ae876d09910186674838115a500fe030801b03ba0024338803f08461ee41d28a1080c3006c01f800900c2023409a8bec811b1ee432c85f713061ef405a811d17a62efc1c1812117620e246548ba080c3006c01f87b90012242c4c1805b871a29e201fc7b90b3603040048bdb1b1a260c5e28d908037006c01f805b0f72415401a405b80b6299c004838d16bd00fe02d86390f72018401f808d16ee2bb4a9a8b7316da196c33c890d04762c0c24884cb16a502363dc80370119018602d801b074a00243dc86711956299c5768b5f026e2c0c2d491c725ce22a4abe83b10f863ed202dc0610036016c1c680a880c3006c3dc8009004a011c485830d00b602a4030834302ad02a63dc8009004a011c485830d0cb236341a1842880b71ee401280a900b60e3400d8009008e242c030c6590f5a2b3a02dc05b071a02a202dc0a900c21ee400480250036011c485830d08f218e453c8ad300b62a2c33780e1115208ec4049067092257d4118879d0f362b0c0ae80c70e3a1db40dc81b305025332070c6590d35016e3dc805a81531ee400480250036011c485830d0cb218e41d28d8d159a2f6c0c58d7f0152361a030c7b9004a006c1d2814b0cde12bc03080e10f720024012801b008e242c1c687b90cb218e453c8ab3092608ec33c4157871a2b4a0a5c0e10f7200941c687b915160a4455940e18f720024012801b008e242c1868d8d01c243845ed40e18f720024012801b008e361c00487b9004a242c1868d8d159a196431c818b1afe0e94054c2d30121))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9a192c00719650c8e0038d9c8637001c6824317800e2f42188c0071a690c360038d64860b001c6af42fb800e2dc217bc0071b150b8e0038cea85a7001c6c742c9800e36a2160c00717150ad60038c408557001c61242a9800e30e2152c00716b90a660038d7c852f001c6604291800e3512146c007168d0a1e0038d4e8507001c6a94281800e34fa13ec00716a109ce0038aea84b3001c5bc4249800e332a120c007180d08f60038ce28477001c6694231800e2c4a117c007194108560038c7a8413001c63741fb800e31820fcc00717f507ce0038c8483df001c64541e1800e2f620e9c00717bd07360038bc6838f001c64e41bf800e2e7a0ddc007192106e60038be4836f001c6b541b1800e32620b2c0071a2d052e0038bbc8223001c68f40f9800e344205dc00716d5029e0038d4a80b7001c6d140478c1216fa01ec00d0032044427f403b8f763232011c007062a0f7415b829d1952550401e81b5014e011c05d8701045a008c19c82f705f237c490286d10a42146c288814300b60ffc0b2914d0002074c2e280f91e5a052c01d8e290bb23e6a0a5cf930eb63e3a07ccfd71f1a3ee41d98f3080b7481435a8cd90da21c4422b834107ba28040a587a10cfe016c07c829703621d5c80e41b18b9217d47b88e291ed503e614b90191e82078c7b9405b81f206c402d903283630f9c40e8857036e17240d88f28836f40d418d9008836317247138f7c81f33d0c7ba81e3203500ee7e58fb707663cba011c0bb0e02011c6549541053a00f405381b50906115ca5c832f04fa008c01d8a010f1e0a9201dca0f07fe059407c803b196e160433281b10d0e258c15241b1807632dc6f2858081f301d40e9914d0afe32b43e180f882cb048c15940bbaa820a7401e80ba808f550414e803d008e02ee6e581a506720bbc01140479952550401e81b5053a029c05d848b09060c1c8478701031e45340a1857f008e32b43e1832f01f33f8c3a98fea8177048409185610b01029e13d80a7008d016e7a6903907664012023c1b7067100f602384a509160c1c111911101d2550465482a507ea45d413e803d0d9237c2023cca902820a7407c832d195202ec17a8435090e120c02387b7195a068cabe91c711d1011e18a8ca92a8203e4241848706660cb414e80bb05f20bd402380c700b6296440888e10d721fa2023cbdb008e45ec024804d086a02ec22d8a0f053a1c341ee86670e860a9413981650c9253620b2c16513ea1dfc0d88f451ea63b0c79e8f550d7e1bbc41340bb817604fca9540f9aa8232a414e830701f2047c49440f9817603e4a9d917b2a560cc413d81b7a40a1b2417c41b5860e54a484941b38c9a41dc09b41b1832627d43bf8f4a835f1e8c8e341a58d924812067c6631119032e0658b8f019e2e5a065c0cb019a31620d1c4ad25d906463678e5e831b09e4243908f06ca22ea0c5c0070555062625190ce82ff001c5f740338066583c3f190c321b6197c42c87f30c7a161429592e526b9059e3268e6481a7057c03240b78c8e1eec2398eb3105e19043ba884b109a1c7c391880920fa059c1d58843016e034c3f683770609043e087824882bf0e0c003815f03122fb46d4817f189e4cc41bb8d2682ff001c6d48647043a1eeca9a8da50c1619242be8da11b36198c0bf4189800e057c2bf8bef19de32b40b48c5108c20ddc6ba8d29120e0e24652417f8d721c8c29588df0d621fec3ee84d90b064cfc83e41719eb614f40004169938624520afc0070afe355a04cc0030cfe50a404c942282b71e8412c83e8829712b46de87950e1104de0408137026b0e342eb4105800e1dfc2b390308167001c0594081825e21b4001867f1bfa122c0408307093e4f5c9ea9367199233d406e896702e20414096c66b08550206097886d000619fc6fe81350c0a07ec0df936d000619fc0df8019002e2604281809b12be04b40404135800e05a40b8815b025e1f9c3bf8567000619fc3ca866b025e128ca78886d20aa122c11193cf25be1edc3d0841302be15240a5816f036a179c10885150269057e00381bf02be026c108892502ba32446428c7b0c864e0a0b4c171025e21b4001867f1bfa38e44bc845d02d20692039c1bf041201cc825861f0d0905c600186070cfd056e097886d000619fc6fe86071302056c0b7802902d304b44a3415f8a06026c4ec415b91a6122c8258239136a27ba0abc0071a7e357c23c83930a11020691080808297122c30f85910482332209cd2f90b3104d609c8fde825f04bc18380f1000619fc332860503f6122c001867f037e006411184ad026a340a09cc74d1fd904be245823d118a04bc096838d0efe27d45308f1c826b1e544c0412f81e2000c33f86650c9a1814345848b209605743db81fb0032005c469823d1302257c3ca841301822ad456483e51579047603e80b5816a0192048c007097901860038d748007000c9f480e0800704749948003149e350201fc6690dd1000e00187b7023a183c8794003823a4ca400190e1007e000c87085d71599000e08e866700c219340488003025e0e34545890905a104be23c8661025e06346b7412f8cc2087c23c82230b0a18fc71088d5106e14a431881590b320b441c0818d1999000e0308091159a363471088d5025e30ec484800319aa35fc7468d86825f418c6b08d5122e50186097838d023a) (ReplayFast.packedGroup 6 0x19c14a81ef19ae4bfc32189c3006600dc75b87b705b9019e243803302ae15ec14c872313860e0413c8067204648ec70f813f2c49019e019806682af00cc4e1831b0066270c07c81a7054a055c3a08036834f129c79280d282af00cc1408479067209b42bd82990c861c8c0d383050832055c3b982f729ca07840de883911b632b435c41a7806615ec14c82212a6e23548648033247650bc01b8103034e0b4a194c37702950c6ea028380836f191c3dd84730f3a28b40db88e102ba214c1bb85df07120c6c104842d13d906de3dd8a2d02c20ddc1ba417582c228b207bc28d084208c2068c64701a20b72019c4a10cde270c8e3923b06da00cc93c83c1273a120c0f940338af600d40bf836d03e60894250923b238e0db41da80f71d3e4174ab5847f043a19bc0cc87b70206120c9ce846906020c8c35c88d5006606dc99a80a680671d0410e81330e461ae429588d507a21adc86487070ae202b417c83291dde00cc81140f786da07cca9387b7076a270c8fa920501ee128482e836d2476040c02d80df059205d419143d189c2269a1dac3b5024d0f0687492670f690ed61b9836d938602a21acc37f024d0d5e7ea8ed903ce3d8a1a1c727233e2cfa18fc53b2051077e7b08ed703be3cd217fc2ff1f261b0c7c542ff8d8e1b147de41e38f12078c0ef81ed1eb9078e76981e31d890b7639190850d710b168fa9204856707bc1bb8208818b0c2406c80c50a660f8214dc66708be0c1c1858a1525d909d60ae8a2c84ab00fc91480a304a9095e33386b2832b16242c8819482cf12249848167247613148e342478c8e278a11dc3b107120dfc11d41f183e208ec1bb83248233013c16640f7a4760464257879f126603da110c7b7296a32b20fcc0a903e70db408341f186da0e0c07c408780be021a0d6c37306da07ea0d3c65f26b9063e24786690c9a15a40bd8865211105d632f892681ef120c4df8e33067103ce3e588972345039e32486bc817b041c13780de80ef1a54a5740438e46310a020c7230e4a3012002c229044e0454020800507b600a403b806d00860a6ca5c8aa5250e52e408a871d0c5e188c2b185191181010e020800507b6089c11182290052578408a871d08ce116c19b8e23246d00160208043044e116c1128cb7023e0d64002939d0092039ca4780f30459010605e804081e7381c6d981df1c35010622d849f0976045438e804308ce116c0ba855729720cdc26d94df034e01d403b8041099e03cc07b8db281e7116c9a04041a97203cc08a871d08ce116c19b8227044618b4a83927d031e0104a8881ad09ae2b6a0d6c1150ea6384a0bac229044a04a4111807700da57846d9829b022a1c743178623154a158c28c88eb0e4a2a3207bc0f7058638ba07bc225046207e425981f280833a1c020800d034d010e22d849f0976010c05ec11f02820012021c43d0872045438e822704520fcc233845b04460f6c014807700f20104021833723260a6ca248a8c808710f421c822704520fcc4ec860f024d0106743950311d637041628db6806b02f40218035094219b488f81c5100651cc4f481ad285e0d5c242822306961cd407b84d104b6219418f80410472013c123916906ce1dfc80890411de225f481240f780860d5c03e40bd80860d5c03e80bd094200d46fe942f04b6111496f40bd817a121425080350cda447c4e28239100606b4a178dfd117a095c48089bb12a245a417c40bd890a128401a866d223e271411c81c528e627a46fe804110ca144c82e9468808700d41ab81ad1279010602180412c4d00d625081f10cfe000c05e8035238e44ec3379150806b02f4250848502ea48dc18380f701de0d0c423892304ea00d20bac0bd0942121445e817501ed07261de825881ef08fc07b861d28e505d605e81f10cfe000c1108049039205d4423913b07a107260e48221817a07c433f800321d61a74329884e839307c433f8003009207248c391c68393128424283c0817b471c0f8867f00061284242822303920b74a43861d217243ac02482b3017a088423441eb9f5e3b5c0f58f3485bb07c433f800303860724466822d06ae0bfc82d83b483e312841ab8485275a0f7412787f507b208e411f861d116a521c88f811903e2070c16388bd2ab6013c3088af30752254416e43dda4760f7471d812101c6035c432871506850f762508485047208fc30e9487223e046400a817b13350f6607180d71b8903de11c823f221203da1e8c66f0942521c00a911e876b18441de83670e710d0e250848504460d0c88f815508d10d0e25084850c3a32fc87541bd872605841da418d837a0632198c25900ca108c06f81dd06620d0c209818b00fa32b41e883d58706041a1e8c3971c56121c13c8e4d0eda22ecb25817e879708c40cf81f8859712b418382cb01d2122c0da91e0876307bc1c181fa805b121c2348e93005a03941d84105995a1f0c1a2810487930dcc05443b78e4605921d9c28f0eb90ec622b9466875b03e4892803687573f442e48fc482a719a43268153139223421cdc3570365001e0038c168733001c5f44395800e20fa1c0c00713610dc6003897e845b001c1164367800e159a1b2c00716e90d8600394e6869f001cab3434b800e336a1a2c0072a450d0e003929e867f001ca134333800e485a198c00728150cbe00391d4865b001c580432b800e)) (q (ReplayFast.packedGroup 6 0x7bc211821482e7055c139828d02d60bea0abc39902ae07320b2c15905ad052e2e48fca825f4dd49f4812e828314d438b8320822313ac13340c580f6527c87495f7276902c60838483273a0e2c093407980e2041a039c379015101ae2419507249a1b24035407180e601c41c5807c80e7062409340719192007670e80ab00e200cc9e7843d096e499403987b70906007403c80c701da02c491383730296044416e8164816306fc04fc1b10376024e32382dc80f30cd40a383090616040c9e88131139601e4049857b1975024e19c87b70e5a372c36886d30a4e1834303836701620af432b82090362085449381ba803b01c4019843d24ca00740a389cb0189007621e807124ca4b3c93e93cf096e104c039848301ca036407694df1aaa0c9c14786990d2a1a5c8fa80930c4a187431484690722588c2e0801d042a06fc41d81c681271ed43cb8cc912ce024c1d186e08127089c65f893b012501c69e7843d096e49940398483060e027c0b9807106765384a83830701ca05f400c8141294105f6183828f0d2a478451383e3022a276430683670ea63ab2038c4830e3a4dbc36a81150022003404783a313e6056435380710b4505ce1838335066e0364076871d262a336408a91e1011e1e9c3a1920502b2024c51386d302e63a9204fc30724ca027a062d503259e00740934073a79e120c82a886d00e6386452088cf01d249946ef861f0c3a08e40a3816f032e12dc21e820b03fa25541858a3100f2179c058c3b323ea45ac3da407390da1f9c2418081000605f49e484390cfe037494589670052226c107878100e5021632185b310920a2a034c7bb1b0d004e2bf8012805b1eec61d4013873e12b49788cb7060e0d740428487018a004c03d855d036e0a7c86b81b5018e1d0c653802d00d206e491380b1056a0aa43dd82dc8163489c0e781bb05320c343dd80b0839f32b416e41b9806e0e240d84069a78e08b402d80fb0cc60184893881510122962016c39f095a4bc465b830706ba021424380c5002601ec2ae81b7053e435c0da80c70e86329c0dc81d3037e0c5c16086430e4612640348543011e21bc43a839111ba0a2c0f093c7066609cc0ce81ce8027004c01641cfa0c620f43e98103049a198c0dc411781c215d4244825b238e12bc03a89c3133644ec748811724a61c643784075a38e01d491d41cb83960a0423881cc839711b423b81e0835302a41b58106834f062c06f4143833a018209fc499043e210c1809514824312b40d440db83fe191205ec121017a02cc33784ab01b6471c12583c1075212ec22b8459275d036e1128895238d02f606a812100f9027ea2a809f027e33d2035cc650b45008624f806b00421edc260845901b6130c1fe835d06be116c1ff950f26ce1ffcab2905b0cce15f41168a0f013a02f40a1851f1c59050e2be822d0e6a08840a181de817b050c0f1409d832616b49964021813a01ac24f933101b6416c99487c10f2a4d3c9a095652a1e130c22c857d07fa0ffc39a822d06ba00840d38221017a3e140cf8b9c834f2fdc5f881cf16f500869a787c10286008205ec73502c23fac7d38f3b04420ae41448f96813b01ac998905b184e02f418a80db013a0ffc219843100d6416c3ca857d0e6a262c1168f6106fe067c63c40bda0b602f43db9367198502f6035905b0f824d3c2be873506c50276988806b8456130c11580db26ce127c3ff95650f2a072c82d806b04b202f40bf406b87fa55940bf81a7004249d405c85250466027403583bc8457036c0e5905b0f6e1e8411583fd0866168c17b826c845748dc12281cb8496543a06dd1a301b501ae21895010a3a14942bd85bf069609d2010c1cb261a01ac15c802081b70a1c06d843320b6129414b822b097209bc17bc2f704b108ae14b82870456036c218843320b64d9c0d3823305ef037c96e8106852f0a1c06d84330f6e4d9c12c80bd8f6e44a44e186470862104c82d80df024e03ec16480bd089e57f214acc9f0ee631f2148c47915390a1e8d180db086209b6136817e84df0c1c0db8013011e44441fc839d12860d7a136c3b9048b0d64083423183261dfc1cc8f36838b0ef43088f8081b7130c3e09237020e036c2aa835881b7130c25292df20b645b422b84830812102c14e835b12e6071406d87c10462178c0938233048a0dfc14b4245884a3e24795826f02c22ec2119c37f065508c61f58a031206051a0e2c7c103890886392872318b1073e0688bf8838b12948b6845708120a7424187b725be07140fd81bf037603440d841c5a2da120c0dec37f020d06de2529378834f07ec11881bf25ba08520b4c297039a223c148416399ba39a45f0415782c60a1a033c0331386019c0f84119890e0ce4122833480cf15ec0198225095e055c03391c7039e122c0748119038a096c65d8a271bb1019e2bd803300ce05a41164067938615ec0d3806682af019c2bd89c3256e08b40ab81a70fea471c2bb848b01d2070c51441a7865206dc0d0c377076d046608c857680cf019c0abc0331bb215ec66c89c323b5019e019857b0532190c4e180f902ae031c074893303c20b4c23f81bd060a019c24b8281034e0e4c15281a102c210641198807102220f447083ef0d721e1c3db8dc2837b190c019822105ba00da033c4870066055c07481e1018e15ec14c89c301f212bc112830524f2) (q (ReplayFast.packedGroup 6 0xc1c24191810b46535c002957921260cd41e182e080a315e411640418466010463f841918e901068cf8188804b011c028802502660e2c1014025808e4c44023934f008e02d40d18165087a010424f90990efe05ec05a802502663b6c50d813b26d245d477f4165887a01040b2849f213204cc0d481bd0efe3b6c50d813b2a1a3bfa0dec047016a068a0d4c047093e02d40bd81a38c92095a0bdc43d2132068a0b2c047093e426409987e7090a4cdc985817b25be02043bf93d7008205940d1c38b052905960998a1b0af2460a05ac60f01aa183c05a40c5855639dc18840b580e201e61c281068007000c33f404d87160e346464025804a013402ac38d06f2344a026c025009a0de41c28cb4809b4d3c012804d00e202d2026c1a9004b0094023c385071a01e2012c4ab2846011c18381bd007e009413d84c701460adc91481230cd2447c8b89351044a183c2bc8e1104aa37ec062813b01961dfc02a8fcb1dfe017c262804d1e6e0bfc7de89fd1fad032e307864904ca13b42dd82630b7d0316099890b1da23b4c2e380012986464429a8edb05be192402ac38d13e9011e012804700a31f049954047807e009405180110956508c914917126a219a4136822515e6011c13f860f0af23844061848d057e1a1c318816506aa0c3c74f82df277e1c2c52540478956508c01f922926a20894150835b06a23a7c87c879727561d9c16b4025807e004491481230956508c8b893510cd208941df85790186009447d946b22261a64277916b03461a1c318859504ca011a012c05526a212aca11860f2452048c01f801107e645c45798527009a014410c8441004a04d202ac4ab007e004491481230cd2447ca11935104da04cc307857907e64d3c07e8055018a13c422c934080ab4264986851900aa07f498840c5826603f439a85271c0601440ec934109720314065407980f20192103c0af0081080626f8201204e173c81642018b920c7a0f3cecf1f56079c7ac41e393ce086c3bf8f3682e31934001935f0cfd05ae5678a7915a64ccc553414b8c2a184ca8b413d875a0aa2079c34b299102e61988fb481570aec99182d4814b44a46664041827a078c020809b0156029421c8207266e10cc106816b0af2052c29187cb234603cca4f877f298645ac9b3872f051e03f407587511e1e02e414a416b80821f040f1413d83c604f4020414b81ce146c312923c827b083410082570a22187c51d4041827a0a340f18201041a081c0208579057a0ad43db8413238e052a020c0ab0402083448580410a2205c20a5c14b085e2e3461d8c2f008612443ba414b8efe25ac79b8b8d189605ac61340418402471c288922d05ba02ac09e828d03c608340a5916b298611042bc872f008209d43d087a51d4644c418386a518310b76114822707e509d624386670d020a6c13a84ad17e909d672d87b2808303f4020414b8156242c09e81e304020834217827505ba039c0a54275885e083410085230156242c13a82070f420bdc4d4962d05f20bec2e4945e85f73d8c3a48f6085f33f1c3a48fc885ef10bc055890b027a0804106814b92d61dfc7eb814b1ec90b7633381e2827b02ac14681e3027a0b74535838914e90b762bc8acd05ba0e2454a42dd892a104c160c7230f761dd209ec1e30af20a3404182c1071a35fc09e838b19110b061c6838b172904f60668109027a1fdc3fc9063101209de13b8ffa857b19948cc851126d50ad6324851b28650a5e65b8538851b078c0d98207028a2342144c28915260dcc555428987160de4634427587563d7a0f1c1e3086609d4143c07d024e0e1c0324275824e078c21982750f8644a40f1427583c610bc219806502be290413a41e383c609f6055807c84eb0dec08341e384ea049c03881e284eb062c22041bda1ea06f212ac43b04a909ce01a80d4807b122c01e426f8c8616ca0c7c1dd0eb105be0b7818e82bf12c40af426d82660e6a0c8c6f90321049600c812484c315fc033425b8c7a14fa126c4ad0631030e0618cb88497109c123c423083a31ca119c72706862c32118c019113104fe09f82aa84570e2410a40bb869e0cbc25a884b04c204fc05d827d048e0c5a05dc393017504fe1968247058102ee425813f0176043c13941e185520a0401b8305054a0784331855e841f415411641fb86e20c941b781fa81970be419c838b0442032c77e417182e24b4a104c57b0af201f20dbc3070906127c23440418e6a06dc0208efc840731c41bc8a9a83b308640ec822c81cb013c07283f6832f08440cb41ff83fe35ca098c01f003204c20f6cee91e8e07b481540e581ca231c4e5401d803a32b20ded0cd241a0d72048c1ab05a5007625187b7003a049c9dc87b7012201f4033801d024e4cac25187ff01be03ec0bf805b04b22214331855f100e01848318021224a02a200ec2030946024403e87ff00ce037c07d817f0c8e007401091292aca02a4164949904b10076048807d00ce03ec101805b0cc6037c25187ff02fe01842af8259003a06f2101c09100fa06f400983c883c70df408341d386ce08c20bec06104b2106406f40f782fa03dc15241cf819a54720e6c589240d071e3aa87531fc5043e1c1884b109a418c3318495021e3a0a0dfc6e7087e3b3a0ddc42d07a506de10189591509065e0f1822c8313107c695417d82fa109c212828082fb) (ReplayFast.packedGroup 6 0x25b42f385e521c647cc9a340bb801201441b281d51eba46d41de404b80f2028c03b8007009605fc00e8009000a01f419f847f070212b400981e1017608aa051c00500fa122c074905512a101e6003800500fa02b41224077800e0014056807c8097001413e4037803a1c9418e930e800f001403e80790146012c00380a9006e121409382ef0312001403e93ad086e10c400e800901f6041c06f806105220c8c10f830304d24ea201bc079024e05fc051800708fe012c0fc80710152104c004800500fa10c421b80fb01be09640308143072622141a68806800f012c0f880a30096104c03c801d001200dc38e807702fe269c46a9063027a007400480070ee901de364800500fa122c0748077021900de002807d006e122c074833900ef4abc11c40378f86001403e80372c060bbc1594037806e00740d08fea806f05fc00e800901f20aa401b82988097028c002807d00ee03cc17780c30672374c183804a8187030c0834053895a014a061c077003a1c947f5800500fa1c9408a847d01e61c340518707003a12b43e184b90e160484085835f06ba11a42bd873b0f4e1da406186310c6613843ce410b81e61c343e1870b02424a1c231810b0b1e19ac3c6876b0efe17fc28785e4821703cc0518077000a01f43e1843d00420024058c36503aa3d8203bc6c9000a01f40998076814702c436480a302a201de03b810a82a3028c002807d01621b24099c4fb0af64812085c8fd0241028e085800500fa028c17a80b10e3a0454099938f0f8602a42bd851f034a05441988345042e4454254840321b9054600e902f0692405a099c1f10217001403e80b11c3a15ec39a40a3816201e4085871d0e0e00741d880a302fe0f441c0873b09f5028e82a80a2821b001403e894f061612fa085ce1d296202c605882f501e701e409340d583960074004800500fa07bc1b082b3042a057c05d40b98f86007405c40b1816202ce0028208816302c405984a309761204986813b0a3e0762059c0b1003a1f0c07940b1803a38743e190c10645028e66c924a80f30adc00280a31d9a0ae476586cf228e1c3c76c874b00f23b5a051c2b7000a0b3c1618f870d9e451c3878fa30e963e8403cc20919b1019ea6187ae809f0c8c0868106809319ac0854047a28223c42f64009800a019c03e4005800a011c12c400581aa05bc002838506f2077407d80a9044a002408381b704a20f340aa91c6800b00141c280b0800b077403c8133048602cc0b7867f033e062c05181d51c363c9c0be84a31eb20e141bc84b9088a041c054808f060e001444e8151144e55440278049197505be09981dd031600740b7817f034e074c5e2858082df01e406a4145a0aa008a03cd32900f24ca4616413b85ea0bf402793ec825f06dc39a41258e6a0d2c7f34117a58e0ce43699204817b06bc91d40af817a44a430381c10f821e5436d8dbd0a021d1c8fa80af086a081c3658a0104224ab42bf8a87029902be30386db017a070460a8995015e049205ed1290c0e07043ca86db017a10344ca80af068d02f621987c2815707048c3406d802601b2040c655148901ce0a2823880674fa40404009801200cc03e8073001219bc05e948680130024087824f0155038605782da8013019c03e8273001102ae139807c80134adc07892b700ce038401a819302e650bc0e4800881070d9c30881c9027501b6087844080d7198c02d402b802601aa001c2550af200d40368003025e19a4326809902de234482580e301ae0ab40154003800601b6041806d01c2061c08b408382ce01b601a804d00d90106125804080db063c036808300fa2a6c0638035059e0b6405580ef037502ae16c82cf0dae10fc22895031f11020e0368083031e00d407480e3234206f432686d7087e06fc07186d7138602ac06b864d0cd203a41168455046a1e7c471854f044207aa0dfc2cd209506f64e181bc80db063c116806d01d2270c0df81bd83f606f20dfc0e92342038c4e180350dae051421f8ecf0156091c020406d845a00d403e806d04be122c40681bf292e010212fc07d00da1cd45528ed6831f097c12a905304c208b401a8735154a11240c78fae84bf00d40264255806a0984143406d80da01bc48f946f11a101b633490c7223e01b422a9468837b00d4032400380ce3c9400140a3837a05fa01fc0a3007d0176161805d1055094e3928106841b0e346b041fd8f7635820fbc7bb1b19030601889d510b5015602a80c1159906ee2248ef68353198c4d38813224d04fe1298da0824b18141a3411d8b6a05fc0dd81f0821f019408e810f023a01941ca80db81e2035403e817f086a04fc0fb8125003a0a8c06d413f81e2035403e80651412057a08ec06501aa01f40788a0902be004c1ea410f835202a201bc6b911aa432447b803681e303c4198813f023a05fc09989c3003a03ec3e1805b1f6a112414e8fa704be01940878eb2827f0074198811d01c2004c3e18fb5085a08ea08ec13f00ce04720dec161034d04fe00e81bd02fe28240fe82a9000e04fa0fec64703fa080e1bb80a883fb0a9407c828129320b4a0dec17f003a07c40dd838083530da4083414380ce050c07d41a3818e057413c811883134eb4074895082f71a9c97c92fe82cb1dfc0b9819306ce3cda09dc77f02e6064c7a7405180a2096205ac307094a0b9c7244005893e)))) (q (q (ReplayFast.packedGroup 6 0x2c4002807d00564eb40fc849f04a6045401880d7005e2ab432881e9023e0502017c00500fa00ac0fc8107006217149d6849f25be0dfc01790eb26ae04941b38437024d00be002807d00564eb439a8253000e3f74015800500fa07e4b1e8237020e0dfc07193ad0e6a1214129874d1e2e01cc79a8253004e00147f289db1e323b5c3d0850d00b200bc7f48fc701161b8c98140318cd600ac002807d03f258f49d68735093e4b7c0108253000e589cb0390b90c4218cc02480391e121d3478587a1006200da01cc41300b618cc129803900890126129801d00921e72022c8dd10ea4e2419140398c66094c00e803900921e744248044809311f40834045803a18cc129879d11b6201446a883d0c42057433580050e6a07e403e8021004e002401880370f0e1e8407d832300c2023410f8663033a0fc47c1805d04b607d201bc61f004e077400482af0a1a17ba018c02703ba0024002807d235628940a782971382051a013c259000a01f42bd8031000e007401b802706961cd43e190430e9a40f2013c037004e00c4002807d1bbe5394003801d0f860d9c3bf903f0e9a411201bc027000e001403e8037119e377c24580e929ca28dc52088d323ea08e408b869f0dfe1bf41d9852704160bf201bc735069600c400e80628063009c002807d275a08b44648005004e01f49d6822d00e21f9c3bf83670249009e12c817f004e00740388107000a01f402d80d10af60c8a013c02700570f540324027821e00241a7817f062a009c1a28065065e002400280fb016e037a013c065000a01f40098202800f001c01382e905ca00240158045009e07541b28049009601440be8f6d05d63b1c018800509464b7c0bf86f909620adc00e803700a620844118835081e0e3c045834100ae439a029c85b02ea09c2027c00700960124015802705d60ba4022800909464b7c0b285ff0b12348c14f804f080207448718227298206dc116834b0e6a05f40f6404f804e1c3402584a30056001c37c804500920ba496f81650bfe162469180530cd615149b2812d0f1a0fa48c8850b0e2652cc2df85b92c0a4eec311812f0e350126024804b800e009c1748045017101264318026805700ac82d802b004e001c14e801d000a01f43e1811d1c9a07c2015c027000e0a7401581f1004e001c17280a30056036c013402b804e41840138007053a1b0400480fb0152126c0bf801d000a01f42bd804f02d1009e0248007000a01f402593230056001c37c804b10be01ec006801729fa4c8c4c38049000a128c925804500fa019c1a9857b028e08b41a580ff022a077c1e2802680cf001403e80070df2012c42f807b0b8653f44c3924b008a15ec116834b0a3e3f1c78c83570ad608f41bf81b080970014024807d004202a40d680070df20124002807d004206442418e1f00921044002807d000e06442418189008a1be43878021056208c436691131b7a020c28f85be80930114024804b01ee017e3e1801d1f69012e02480070df21c3c1d7823a80930e0402480070df206449259059047501262248045800e1be400e800500fa01140c8804900420a74387924b0476233c6e5960302fe031c19180930371012602480a900e207ca024c005008a02bc003819100fa0e0417481f10a3e25bc051818d01a50116002807d009201c42588007130e1be40c884a32132017c15b82e91c72019c8738341008a051c2bd811b0a32147c1a5873503b209941b3877f202240dc3cc8f0c808b0114003805f0e1a001403e80490096128c84c82e91c72019c25d8071001201b42bd86f504ca1cd40c0815b0cd604aa036c00500fa01c4036857b113e0c4a036c005001201f42bd8180808b001c02f82e90089019e00c800d00f6038202fc049000a01f42519099000e01c44c386f929fa217ca589113028e005c006857b069603fc3f383671fcd012e002807d009201c400389870df24cac99194fd10be58f40a3857b2bdd0126003898703ba007400480050092012c15b870d05d20b940368077053e02443e1805f219a3b8c7b79003200e076c0a4814f1e7e00bc04387e30ffa0d141d283d702da041c2cb87250ef623f4809405f809201b40488077095a001c025870d056e261c0ee801d000a433403c8ec91efe017c06080671f090246004809707060aa40488304812f0024120824903560b8a03cc009000e012c03b829f00da076c0a7807880cf561c033873080f3001c02582e9130e147c10c4077809207c2036c04b0e1a012403c81f0809708ec024c0070df2001403e804905d24c8c165806c8093001403e8007130e1be40258307119e12b4009807729fa170c42f94ab001a540c04b80490209025e1b08009000a01f406a815f05520c1416981ab22963b1a03cc7c300a501de002820900ee001c025829f0e1a261c004851f03b21f0c0a7805303b501de0038045930e0112025c007130e1be4873807b008b147c10b400780ee01e40038009000a01f402582f1008a1b3c24380a100e2416c251909d23e2451c387946b07764abc49680971bc218940ea8dbf08d10286003804b05e201dc03c800500fa004c1c0404b80f2028c025810f000e001403e807900960284241809703fe0084054800902621a943798e1e809701e40258071090601dc0038009000a01f4251909d0a3e111428a80a1012e07fc05d866b0b22) (q (ReplayFast.packedGroup 6 0xa60c2801b005e009c018805d00ae1624036928b13561de4276850700521aa4114807702b50066229884c800302040c2801b011a2b3c013802f002200644859559007a05340008219042210bc04383890512022c2568307272e0f041af4087952229ac54984910581000601782070a22148c7d58fa91f5a171c3a6808700010206046802f2ab2104c83780c901360b7428d807f029a28c4044808115350236aac804c811704441e78266810f1e847d840718006007400b8071238e27c46e1805b115e55f409d40838436279c79b408197522b3203fc02702f209aa03ecd9729ea2f9a03dc1cf10de21e4831881104ed01de018807680db1624036407982d62aea03bc0270399001605e800480e7476400240338066001201fc03f000901c60b8800480df032c002406da47a0012035c2570009019e0d9800480cb0274002406382a60012030c29b0009017e073800480bb4d7c002405b82ce0012005c00b0009016636b800480af491c0024053a3460012027d0f30009012e472800480934d3c0024047ac260012022ce0d000901066f28004807b4fa40024039a64a001201bc8d1000900c63328004805f182c002402b8c120012013c649000900863078004803f1f04002401d8afe001200dc579000900663458004802f1a2400240158c9a0012009c64b00090046333800480130014326848b20960014008848b060e00242528cbf0741002600a80110012217c3508138802300149ba8033002624dc003801500120a9c00b843f00f601fc008848b04461824485801d04010046002848b0c9a412c002800926ea00cc008800d00fe01ec49b81950bfa28ea008c0050742001400a800926ea00cc2458223002200642c88177029e006c05a885e8037001433287030e0a17ba00ac005091619348258005002a088c245808f095a199c004829f053a0c1c65f93bb124606d488d4015800a088c245808f0cce002414e824d2ac64eec88d4009800a4dd4019820f000a4dd40198009000e110c2c3801b002a122c00582230cce023c0f3815903aa55ac6dd90e4803b4eec047401b800a122c326823f01ba4dd4019904b060e002c3048937025224c200bc04104650056002848b26ea0c1c005864d047e52dc4984013800a122c9bf4009800a122c32680092095003e829800480130514002800901de414a004d055000a4dd4019800708920014245864d047e03741118307094a4dd4019835f06ba0054507840d016a1e843d585ad0d15001e99480058026003c01381dd003a0024002807d003605fc07880210152001c07d849b002e0a0ca62881520ce1ae41048322802f191c01395fd0591001e00d8013000a01f401381dd01e20084054817f0012001c07d805b224a044c40a881910121f6c0a58e30800f006c009800500fa009c0ee80f1004236f4003800f015205fc00e80090556029c00b88b9134d001e007802703ba001c00281930efe0d9c0ab8f510ea63d4c10482c48037004c254800f0056009c0ee8009000a01f424580e90036008436092df2c4e02a42b6803d29ca4d5c231801f0f2a36f4465818301ca02aa00fc00f06ce009c0ee8009231618441de8f8106e60f2c117401b8026003c01381dd003a1f0c504801b0efe0d9c30883bd2075006e002807d29ca00aa009c00f004e07740be80130886017a009c02b0946004c84e40178012001407d802b00fa1c74391832301da006c32794b90152016c0f487410409004e25180130056009c0ee800f000a01f400b81650286007c017871d0e460c8c076800f004e0774222802b09060024002807d216a0cec19c830905d900be007801d004e00240bf80fb134e28b446a816120c60c440359126803f19ac01593cf00621e842a24017801e009c0ee84450946004c335802b09060024002807d044603a49d696270ffe00f44cc90e302f6329c458802b000e001403e8017125a0fa40568d36802f0f7c286812c8027003c015802703ba0024002807d06ca075400980e925be589ca72935706ce0712009c009004e07740ea8365002e05fc00e8753134e235446f90630fba003c0138009110a0314141400f801e00bc01381dd0171003e059800f002600ac243802703ba001c002807d006e03a44db8039003e09e4216908f280a046465d845f19b20b1c36980951a6e432c2938e1f2aea184201cc02f0f8500de01787c3005e05fc05980130056001c00e81c707024c3c0d18a2c8063001c7af874d1ec500be05980130056001c00e800500fa128c431802f20b638749da8031018e03a40bf8047013d00c6017802703ba0024002807d20b646ac059800f005600c408c801521c601bc0a34031800a01f401594b90012128c431802f20b6387401381dd03aa19ac8d596550166003c0098487050a0f1c4d983bb2c4e4bfc1f4926d223a09740a3946d13520202017c00500fa00ac013802f01d205fc063801d20b6050c00b8753261d00be002807d20b600ac0598013090e009c0a180170ea61d347b08f6319b228da00fc0130792049a00bc0071ebd003e002807d005e005c00f802b090e003c0ff82290612128c1e1909c805f00ac184800500fa03648478381002700ac002801300f900ae0fc800500fa00ac010802f02fe094c013801d001203ec02d81a900c100be002807d04a607e401381dd001200ac01093ad0e6a) (ReplayFast.packedGroup 5 0x26004801d001e01aa004c00b00120082019c0690015002600581fd003a01ac014804d001242c4063803280df006c0058021003a1c8c23f803f1b0d01b600587bb1b0e35fc2668cd4802f005c025404f80161edc027403f807e4c84036400180f60002026c04d000101b60e7800080d704d40004067aa3e0002032c8910001017e9e2800080bb529c0004055a2be000201fc991000100e67368000802300440cc40258212000200fc385000100661c5800080270de4000400f80020de4689804d01ea01ba005c01b000200740058d7f000e01240b1400b8002004c00c80070016007c0078009004a031c106838d006700046c38c3b04de4f94a53401f800201ac00ec38d0001002e0008013000e00641c6800a8033000400c83791a4100660008e8d06f232d400780c7010a001c68940138002004c0668537012601f2009c0010a6e1c8c006804918bd003600e873501fa03ac77e4001803a2b4400e80190036000400a800d000e004c1168a7915162b4c0678ac2803300740008015000e007c009805c802b004400f805e801b004400e800d10fa21c40008075008e0114112801f0332014c37d80070946006c567826f018e03ac241936700c24f748ed949b292211a41ff833d07761522006c011003a000400f8199003601145078103044a1cec0038013159e4d7432f867f007200343bf80650105003600f925080030074566801d00362b3c14588d50c8601b41168019001a0074000801b002a2b3c7928ad514f22b4c10e87e115a10036006801d05a1003600e801b00da08b400c8acf0516236c41c88d5107a005495b84b12476471c53c8ac31576066c248841507260e242db83ed00aa2a6c569829305e6048c01f80770019005600a801d0066026200cc01d003601b411684b100ce007453c801d15161eec00e801b159e006400e83891d66104c00d8acf0e464c3c0638079082a414454d8645157501e600e801b159e1c8c98783770712007400d905115862a6c0118ab280db007423987bb00362b3c14588e110a650e41c4837715862a6c559838300d901be8588008801b003403740778e1a34da01ec01d007a004c09b406d80462a9a005c00b00d7361c7468cd480bb16d40c981e280af004c028403180221a8a00bc01713e100be3dd8bda8053007402a4027803a19fa012c3970b31008601280490042001c012c7bb1afd008600e80fd00421cd43aa8efc80430074075401380422324003806b0092009c009801d004a01e2000c02f030a556400d8031000210e483780c90a3601fc036805724ca00a202bc4390902590c014d46311e9000600e8029000100c60cb82070425))) (q (ReplayFast.packedGroup 4 0x7c0248ce4800f00042e2800500ae002c3db800700a600244039063298a391409f8d210206007c672891d07fa2672004c00500ae000c5f38a59007222140638ce51a9a319c0098d20800f000400280570cc2002c012806710321f6c00b8073000b000c00587b7005e00cc002802d00360084003806500be1cec01883a6800f002c001847f005d001600d800b000600bc03680290002002c3db80610202370c37d84af044a171400287970ece11a423580330016000c01780210eaa00fa002c00b0046006401d4003800e000c00587b7009600d401e91c700b6370c002923b00ea55f400481c3080a003401b8059017e46b4a8c400d800a00d429080708013001c03a800b0f6e04048e3804b007a00042e281d72c62018a003c007001200b4005400980020034005803d00a2019c40b87d9033e013c00386610f6e00ac0fb90870f0e0104004400d800e00ca000c027001e002c3aa8013003e0064006801d00ba120c00587b7000e014c00891290f1a2f4c6b68c871a0e0794000804c803b002c3db80a4801b004c0058755003a0174003801b0019017600587b70906493c60c954b001501368528020803b007c009800b0f6e007467293671a410076005874f00ba009433188190fb6005e9ae801b0041003e013800b0f6e44a4037802f002e) (q (ReplayFast.packedGroup 1 0x10c23f803e8003002c3db800500221cec029878700420004004865f00ae000c0228047002a040c0cd935d10fa21fc40487d9210e01545f54009800a) (ReplayFast.packedGroup 0 0x6c000800b004200240038003171a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36945 : (runProg 6 (evenMask 217) (s36945,get4 s36945 0) p36945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h80 h88 h100 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3428,Z7516,(R u1 Z3 1)⟩,⟨Z599,(R (R Z4502 u60 60) u124 124),Z599,Z599⟩,⟨Z1400,Z5210,Z1400,Z1400⟩,⟨Z2272,Z6154,Z2272,Z2272⟩⟩,⟨⟨Z139,Z3684,Z139,Z139⟩,⟨Z924,Z4771,Z924,Z924⟩,⟨(R u93 Z1527 93),Z5354,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2469 104),Z6534,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z299,Z4002,Z299,Z299⟩,⟨Z1042,Z4932,Z1042,Z1042⟩,⟨(R u100 Z1799 100),Z5525,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2615 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z4235,Z499,Z499⟩,⟨(R u24 Z1215 24),Z5060,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5725 u103 103),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R Z2996 u124 124),Z7380,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7622,(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4603,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1424,Z5240,Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z6254,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3739,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨(R u93 Z1582 93),Z5403,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6638,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z4064,Z334,Z334⟩,⟨(R u24 Z1111 24),(R Z4958 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7081 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z522,(R (R Z4302 u60 60) u124 124),Z522,Z522⟩,⟨(R u93 Z1299 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2152,Z2152⟩,⟨(R u127 Z3242 127),(R (R Z7418 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,Z7843,(R u65 Z62 65)⟩,⟨Z722,(R (R Z4664 u60 60) u124 124),Z722,Z722⟩,⟨(R Z1461 u124 124),Z5280,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z6329 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z994 24),(R Z4841 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5438,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4130,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1148,Z4982,Z1148,Z1148⟩,⟨(R Z1946 u40 40),(R (R Z5605 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2797 56),Z7218,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z548,Z4344,Z548,Z548⟩,⟨Z1341,Z5115,Z1341,Z1341⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨(R u127 Z3300 127),(R (R Z7452 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4744,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z5322,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6406,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1017,Z4908,Z1017,Z1017⟩,⟨(R Z1736 u36 36),(R Z5482 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2576 49),Z6803,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z471,Z4194,Z471,Z471⟩,⟨(R Z1197 u88 88),Z5022,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R (R Z5660 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4424,Z568,Z568⟩,⟨Z1368,(R (R Z5162 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2231,Z6082,Z2231,Z2231⟩,⟨Z3351,(R (R Z7477 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,Z7546,(R u1 Z16 1)⟩,⟨Z606,(R Z4523 u103 103),Z606,Z606⟩,⟨Z1408,(R (R Z5219 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u100 Z2279 100),Z6178,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3710,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z930,Z4777,Z930,Z930⟩,⟨(R u93 Z1532 93),(R Z5365 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2478 104),Z6554,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z309,Z4015,Z309,Z309⟩,⟨(R u93 Z1076 93),Z4939,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1846 100),Z5533,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2652 u36 36) u60 60),Z7022,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z503,Z4254,Z503,Z503⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5067,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2110 109),Z5732,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7400 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7703,(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4612 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1437 u60 60),Z5247,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2321 109),Z6282,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z184,Z3759,Z184,Z184⟩,⟨Z980,Z4814,Z980,Z980⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5419,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2516 113),Z6654,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4078,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1128,(R (R Z4963 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1871,(R (R Z5578 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u62 Z2754 62),Z7182,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z530,Z4318,Z530,Z530⟩,⟨Z1315,Z5093,Z1315,Z1315⟩,⟨Z2159,(R (R Z5854 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u127 Z3246 127),(R (R Z7435 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),(R (R Z4698 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1465 u124 124),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2356 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨Z998,Z4852,Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5448,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6778,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨(R u24 Z1155 24),(R (R Z4988 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1954 104),(R Z5626 u103 103),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u56 Z2841 56),Z7245,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z555,(R (R Z4358 u60 60) u124 124),Z555,Z555⟩,⟨Z1348,(R (R Z5124 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨Z3319,(R (R Z7457 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4751,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5329,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2412 109),Z6426,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z287,Z3976,Z287,Z287⟩,⟨Z1024,(R Z4913 u103 103),Z1024,Z1024⟩,⟨(R u100 Z1751 100),(R (R Z5491 u60 60) u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2587 49),Z6834,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z477,Z4204,Z477,Z477⟩,⟨(R u24 Z1203 24),(R Z5030 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1995,(R Z5681 u103 103),Z1995,Z1995⟩,⟨(R u113 Z2939 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z575,Z4436,Z575,Z575⟩,⟨Z1377,Z5173,Z1377,Z1377⟩,⟨Z2238,Z6098,Z2238,Z2238⟩,⟨Z3359,(R (R Z7481 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7558,(R u65 Z21 65)⟩,⟨(R Z613 u80 80),(R (R Z4542 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1412,(R Z5227 u103 103),Z1412,Z1412⟩,⟨(R Z2291 u124 124),Z6206,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z167 u36 36),Z3721,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z934,Z4787,Z934,Z934⟩,⟨(R u29 Z1554 29),Z5385,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z6574,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z316,Z4023,Z316,Z316⟩,⟨(R u93 Z1088 93),Z4945,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5537,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2708 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,Z4265,Z507,Z507⟩,⟨Z1254,Z5074,Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3042 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7731,(R u1 Z38 1)⟩,⟨(R Z695 u16 16),(R Z4628 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1444,Z5259,Z1444,Z1444⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6306 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z188,Z3763,Z188,Z188⟩,⟨Z985,Z4820,Z985,Z985⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u113 Z2520 113),Z6674,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4094,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1140,Z4970,Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5591,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7195 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z539,Z4327,Z539,Z539⟩,⟨Z1323,(R (R Z5099 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2177,Z5966,Z2177,Z2177⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7440 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z768,Z4734,Z768,Z768⟩,⟨(R u29 Z1475 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),Z6362,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u24 Z1002 24),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4159 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1186,Z4997,Z1186,Z1186⟩,⟨(R u104 Z1961 104),(R (R Z5635 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u56 Z2851 56),Z7280,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z559,Z4374,Z559,Z559⟩,⟨Z1354,Z5133,Z1354,Z1354⟩,⟨Z2210,Z6038,Z2210,Z2210⟩,⟨Z3326,(R (R Z7468 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,Z4755,Z904,Z904⟩,⟨(R u29 Z1503 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6442,Z2435,Z2435⟩⟩,⟨⟨Z291,Z3988,Z291,Z291⟩,⟨Z1031,Z4922,Z1031,Z1031⟩,⟨Z1755,Z5509,Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6875,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z488,Z4211,Z488,Z488⟩,⟨(R u24 Z1207 24),Z5037,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2000 u40 40),Z5693,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u62 Z2953 62),Z7322,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z585,Z4451,Z585,Z585⟩,⟨Z1384,Z5193,Z1384,Z1384⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3375,(R (R Z7485 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z7598,(R u65 Z25 65)⟩,⟨(R Z617 u80 80),Z4595,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1416,(R (R Z5232 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z6222,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z175,Z3733,Z175,Z175⟩,⟨Z959,Z4793,Z959,Z959⟩,⟨(R u29 Z1565 29),(R Z5392 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6590,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,(R (R Z4039 u60 60) u124 124),Z328,Z328⟩,⟨(R u24 Z1099 24),Z4953,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5556 u60 60) u124 124),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2720 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,Z4288,Z511,Z511⟩,⟨(R u93 Z1286 93),(R Z5080 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2138,(R (R Z5799 u60 60) u124 124),Z2138,Z2138⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7412 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7784,(R u1 Z42 1)⟩,⟨(R Z718 u80 80),Z4655,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1451,Z5263,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6314 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z218,Z3794,Z218,Z218⟩,⟨(R u24 Z990 24),Z4831,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1645,Z5432,Z1645,Z1645⟩,⟨(R u49 Z2524 49),Z6702,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4112 u60 60) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1144 u88 88),Z4974,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1931,(R Z5600 u103 103),Z1931,Z1931⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7200 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z544,(R Z4337 u103 103),Z544,Z544⟩,⟨Z1330,Z5108,Z1330,Z1330⟩,⟨Z2183,Z5986,Z2183,Z2183⟩,⟨(R u62 (R u56 Z3278 56) 62),(R (R Z7446 u16 16) u80 80),(R u62 (R u56 Z3278 56) 62),(R u62 (R u56 Z3278 56) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4738,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),Z5318,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6382,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨(R u24 Z1006 24),Z4904,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4179 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1192,Z5005,Z1192,Z1192⟩,⟨(R u104 Z1965 104),Z5654,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u56 (R Z2861 u40 40) 56),(R (R Z7296 u16 16) u80 80),(R u56 (R Z2861 u40 40) 56),(R u56 (R Z2861 u40 40) 56)⟩⟩,⟨⟨Z563,Z4402,Z563,Z563⟩,⟨Z1358,Z5143,Z1358,Z1358⟩,⟨Z2222,Z6062,Z2222,Z2222⟩,⟨Z3333,(R (R Z7472 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,(R (R Z4765 u60 60) u124 124),Z920,Z920⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5346,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6510,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z295,Z3994,Z295,Z295⟩,⟨(R Z1038 u88 88),Z4926,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1784,(R (R Z5518 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,(R Z4224 u103 103),Z495,Z495⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5048 u60 60) u124 124),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5718,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2992,Z7346,Z2992,Z2992⟩⟩,⟨⟨(R Z591 u16 16),(R Z4481 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1391,(R Z5200 u103 103),Z1391,Z1391⟩,⟨Z2255,Z6134,Z2255,Z2255⟩,⟨Z3393,Z7490,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,Z7521,(R u1 Z4 1)⟩,⟨Z600,(R (R Z4503 u60 60) u124 124),Z600,Z600⟩,⟨Z1402,Z5211,Z1402,Z1402⟩,⟨(R u100 Z2273 100),Z6162,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z141,Z3686,Z141,Z141⟩,⟨Z926,Z4773,Z926,Z926⟩,⟨(R u93 Z1528 93),(R Z5355 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2472 104),Z6542,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,⟨(R u29 Z1044 29),(R (R Z4934 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1800 100),Z5526,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2616 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,(R (R Z4242 u60 60) u124 124),Z500,Z500⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5061,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2083,(R Z5726 u103 103),Z2083,Z2083⟩,⟨(R Z2997 u126 126),Z7388,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7623,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4604,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,Z5241,Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z6258,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3741,Z181,Z181⟩,⟨Z970,Z4802,Z970,Z970⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5405 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2513 113),Z6642,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z4066,Z340,Z340⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5566,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7127,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z524,(R (R Z4304 u60 60) u124 124),Z524,Z524⟩,⟨Z1304,Z5088,Z1304,Z1304⟩,⟨Z2156,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2156,Z2156⟩,⟨(R u127 Z3243 127),(R (R Z7419 u16 16) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7845,(R u65 Z63 65)⟩,⟨Z724,(R (R Z4682 u60 60) u124 124),Z724,Z724⟩,⟨(R Z1462 u124 124),(R (R Z5282 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6330 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z995 24),(R (R Z4846 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5440 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6761,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4132,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1149 24),(R Z4983 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1948 u40 40),Z5619,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2828 127),Z7221,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z550,Z4348,Z550,Z550⟩,⟨Z1344,(R Z5119 u103 103),Z1344,Z1344⟩,⟨Z2188,Z6010,Z2188,Z2188⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7454 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),Z6410,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨Z1018,Z4909,Z1018,Z1018⟩,⟨Z1737,(R Z5483 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z6805,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z472,Z4195,Z472,Z472⟩,⟨(R Z1198 u88 88),Z5023,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,Z5674,Z1975,Z1975⟩,⟨(R u113 Z2928 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z569,Z4426,Z569,Z569⟩,⟨Z1369,(R Z5166 u103 103),Z1369,Z1369⟩,⟨Z2235,Z6086,Z2235,Z2235⟩,⟨Z3352,(R (R Z7478 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7551,(R u1 Z18 1)⟩,⟨Z607,Z4527,Z607,Z607⟩,⟨Z1409,Z5222,Z1409,Z1409⟩,⟨Z2281,Z6182,Z2281,Z2281⟩⟩,⟨⟨(R Z164 u36 36),Z3716,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z931,(R (R Z4781 u60 60) u124 124),Z931,Z931⟩,⟨(R u93 Z1534 93),Z5368,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2484 u80 80),Z6558,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z310,Z4016,Z310,Z310⟩,⟨(R u93 Z1077 93),Z4940,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1847 100),(R Z5534 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2664 100),Z7027,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z504,Z4256,Z504,Z504⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5068,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u109 Z2115 109),Z5733,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7401 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7713,Z35⟩,⟨Z671,(R Z4623 u103 103),Z671,Z671⟩,⟨Z1440,Z5251,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6290,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3760,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z981,Z4815,Z981,Z981⟩,⟨(R u93 Z1593 93),Z5420,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6658,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4087,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1131,Z4966,Z1131,Z1131⟩,⟨(R u45 Z1873 45),Z5587,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2770,(R (R Z7191 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z531,Z4319,Z531,Z531⟩,⟨Z1317,(R Z5094 u103 103),Z1317,Z1317⟩,⟨Z2161,Z5954,Z2161,Z2161⟩,⟨(R u127 Z3254 127),(R (R Z7437 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),(R (R Z4699 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3855,Z261,Z261⟩,⟨Z999,Z4854,Z999,Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5449,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1158 24),Z4991,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1956,(R Z5627 u103 103),Z1956,Z1956⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7254,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z556,(R (R Z4359 u60 60) u124 124),Z556,Z556⟩,⟨Z1349,Z5129,Z1349,Z1349⟩,⟨Z2199,Z6026,Z2199,Z2199⟩,⟨Z3320,(R (R Z7458 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4752,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5332 u103 103),Z1500,Z1500⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6430,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z288,Z3980,Z288,Z288⟩,⟨Z1025,Z4916,Z1025,Z1025⟩,⟨(R u100 Z1752 100),Z5494,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2588 49),Z6871,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨(R u24 Z1204 24),(R Z5031 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨(R Z2942 u125 125),Z7307,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z579,Z4442,Z579,Z579⟩,⟨Z1380,(R (R Z5175 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2239,Z6102,Z2239,Z2239⟩,⟨Z3366,(R (R Z7482 u16 16) u80 80),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7560,(R u65 Z22 65)⟩,⟨(R Z614 u80 80),(R (R Z4543 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1413,Z5228,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6210,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z172,Z3725,Z172,Z172⟩,⟨Z936,Z4788,Z936,Z936⟩,⟨(R u29 Z1555 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z4024,Z320,Z320⟩,⟨Z1091,Z4947,Z1091,Z1091⟩,⟨(R u100 Z1852 100),(R (R Z5539 u60 60) u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2713 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,Z4272,Z508,Z508⟩,⟨(R u29 Z1255 29),Z5075,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3043 127),(R (R Z7408 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,Z7735,(R u1 Z39 1)⟩,⟨Z696,(R Z4631 u103 103),Z696,Z696⟩,⟨Z1445,(R Z5260 u103 103),Z1445,Z1445⟩,⟨Z2329,(R (R Z6309 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨Z986,(R (R Z4823 u60 60) u124 124),Z986,Z986⟩,⟨(R u24 Z1624 24),Z5426,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2521 113),Z6678,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨Z1141,(R Z4971 u103 103),Z1141,Z1141⟩,⟨(R u109 Z1917 109),Z5592,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2783 u120 120),(R (R Z7196 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z541,Z4328,Z541,Z541⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨Z2178,(R (R Z5970 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7442 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z4735,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5314,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2364 109),Z6366,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1003,(R (R Z4886 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1187,(R (R Z4999 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u104 Z1962 104),Z5638,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7284,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z560,Z4378,Z560,Z560⟩,⟨Z1355,(R (R Z5135 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2211,(R (R Z6042 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3327,(R (R Z7469 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,Z4756,Z906,Z906⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5340,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2456 u40 40),Z6446,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z292,Z3989,Z292,Z292⟩,⟨Z1035,Z4923,Z1035,Z1035⟩,⟨Z1756,(R Z5513 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z489,Z4219,Z489,Z489⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5039 u60 60) u124 124),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2001 u40 40),(R (R Z5695 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u62 Z2965 62),Z7323,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4458 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1385,Z5194,Z1385,Z1385⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨Z3382,(R (R Z7486 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7612,(R u65 Z26 65)⟩,⟨Z618,Z4596,Z618,Z618⟩,⟨Z1418,Z5236,Z1418,Z1418⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6234 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u100 Z176 100),Z3735,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z960,(R (R Z4796 u60 60) u124 124),Z960,Z960⟩,⟨(R u29 Z1567 29),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z6594,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,(R (R Z4040 u60 60) u124 124),Z329,Z329⟩,⟨(R u24 Z1106 24),Z4954,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5559 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2731 u125 125),(R (R Z7078 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨(R u93 Z1287 93),Z5081,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2144,(R (R Z5804 u60 60) u124 124),Z2144,Z2144⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7413 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,Z7831,(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z4656,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1453,(R (R Z5265 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2333 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z991,(R (R Z4835 u60 60) u124 124),Z991,Z991⟩,⟨(R (R Z1653 u80 80) u88 88),Z5434,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6706,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4124,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1145 u88 88),(R (R Z4976 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1942,Z5601,Z1942,Z1942⟩,⟨Z2787,(R (R Z7201 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z545,(R Z4340 u103 103),Z545,Z545⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨Z2184,Z5990,Z2184,Z2184⟩,⟨(R u62 (R u56 Z3279 56) 62),(R (R Z7448 u16 16) u80 80),(R u62 (R u56 Z3279 56) 62),(R u62 (R u56 Z3279 56) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z776,Z4739,Z776,Z776⟩,⟨(R u93 Z1487 93),(R Z5319 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),Z6386,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨(R u24 Z1007 24),Z4905,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,(R (R Z4180 u60 60) u124 124),Z455,Z455⟩,⟨Z1193,Z5006,Z1193,Z1193⟩,⟨(R u104 Z1966 104),(R Z5655 u103 103),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u49 Z2895 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z564,(R (R Z4410 u60 60) u124 124),Z564,Z564⟩,⟨Z1359,(R (R Z5145 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2223,Z6066,Z2223,Z2223⟩,⟨Z3335,(R (R Z7473 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z921,Z4768,Z921,Z921⟩,⟨(R u29 Z1508 29),Z5347,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6518,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z296,Z3996,Z296,Z296⟩,⟨Z1039,Z4928,Z1039,Z1039⟩,⟨(R Z1787 u36 36),Z5521,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2612 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z496,Z4227,Z496,Z496⟩,⟨(R u24 Z1212 24),Z5057,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5719,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7351,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z593,Z4487,Z593,Z593⟩,⟨Z1394,Z5203,Z1394,Z1394⟩,⟨(R (R Z2266 u36 36) u60 60),Z6142,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3410,Z7495,Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,Z7533,(R u1 Z8 1)⟩,⟨Z601,Z4519,Z601,Z601⟩,⟨Z1406,Z5213,Z1406,Z1406⟩,⟨Z2275,Z6170,Z2275,Z2275⟩⟩,⟨⟨Z158,Z3707,Z158,Z158⟩,⟨Z927,Z4775,Z927,Z927⟩,⟨(R u93 Z1529 93),Z5358,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2473,Z6546,Z2473,Z2473⟩⟩,⟨⟨Z307,Z4007,Z307,Z307⟩,⟨Z1065,Z4937,Z1065,Z1065⟩,⟨(R Z1817 u103 103),Z5527,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6991,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,(R (R Z4243 u60 60) u124 124),Z501,Z501⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5062,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u45 Z2084 45),(R Z5727 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7391,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z7624,(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4610 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1427,Z5242,Z1427,Z1427⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3756,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z972,Z4804,Z972,Z972⟩,⟨(R u93 Z1590 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6646,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,⟨Z1120,Z4960,Z1120,Z1120⟩,⟨(R u100 Z1864 100),(R (R Z5569 u60 60) u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7133,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z525,Z4314,Z525,Z525⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2157,(R (R Z5840 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u127 Z3244 127),(R (R Z7421 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7850,(R u65 Z64 65)⟩,⟨(R Z745 u16 16),(R (R Z4683 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1463 u124 124),(R Z5285 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨(R u24 Z996 24),Z4850,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5443,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4134,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1151 24),Z4985,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1949,Z5620,Z1949,Z1949⟩,⟨(R u127 Z2831 127),Z7224,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z551,Z4351,Z551,Z551⟩,⟨Z1345,Z5121,Z1345,Z1345⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨Z3317,(R (R Z7455 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4746,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1494 93),Z5327,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6414,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z285,Z3946,Z285,Z285⟩,⟨Z1019,Z4910,Z1019,Z1019⟩,⟨(R u100 Z1749 100),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2578 49),Z6815,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,Z4196,Z475,Z475⟩,⟨(R Z1199 u88 88),Z5024,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1989,Z5675,Z1989,Z1989⟩,⟨(R u113 Z2933 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,Z4427,Z573,Z573⟩,⟨Z1370,(R Z5167 u103 103),Z1370,Z1370⟩,⟨Z2236,Z6090,Z2236,Z2236⟩,⟨Z3353,(R (R Z7479 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7554,(R u65 Z19 65)⟩,⟨Z611,Z4531,Z611,Z611⟩,⟨Z1410,Z5224,Z1410,Z1410⟩,⟨(R u100 Z2283 100),Z6194,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3718,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z932,Z4784,Z932,Z932⟩,⟨(R Z1552 u126 126),(R (R Z5370 u60 60) u124 124),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2490 49),Z6562,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,(R Z4019 u103 103),Z314,Z314⟩,⟨(R u93 Z1082 93),Z4941,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5535,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u100 Z2670 100),Z7028,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z505,Z4258,Z505,Z505⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5070 u60 60) u124 124),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u109 Z2116 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3037 127),(R (R Z7404 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7716,(R u1 Z36 1)⟩,⟨(R Z693 u16 16),(R Z4624 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1441,Z5253,Z1441,Z1441⟩,⟨(R u109 Z2324 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u100 Z186 100),Z3761,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z983,(R Z4818 u103 103),Z983,Z983⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5423 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2518 113),Z6662,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4088,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1138,Z4967,Z1138,Z1138⟩,⟨(R u45 Z1886 45),Z5589,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2779,(R (R Z7192 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z533,Z4322,Z533,Z533⟩,⟨Z1321,Z5095,Z1321,Z1321⟩,⟨Z2166,Z5958,Z2166,Z2166⟩,⟨(R u127 Z3257 127),(R (R Z7438 u16 16) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z750,(R (R Z4700 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1471 29),Z5298,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z262,Z3856,Z262,Z262⟩,⟨(R u24 Z1000 24),(R (R Z4856 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5451 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z429,Z4155,Z429,Z429⟩,⟨Z1160,Z4993,Z1160,Z1160⟩,⟨Z1957,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1957,Z1957⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7259,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z557,(R (R Z4360 u60 60) u124 124),Z557,Z557⟩,⟨Z1350,(R Z5130 u103 103),Z1350,Z1350⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨Z3323,(R (R Z7459 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z4753,Z883,Z883⟩,⟨(R u29 Z1501 29),Z5333,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6434,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z289,Z3983,Z289,Z289⟩,⟨Z1029,(R (R Z4918 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u100 Z1753 100),(R (R Z5496 u60 60) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2589 49),Z6873,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z483,Z4207,Z483,Z483⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z1998 u40 40),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2946,Z7309,Z2946,Z2946⟩⟩,⟨⟨Z580,Z4444,Z580,Z580⟩,⟨Z1381,(R (R Z5180 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨Z3372,(R (R Z7483 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7582,(R u65 Z23 65)⟩,⟨Z615,(R (R Z4544 u60 60) u124 124),Z615,Z615⟩,⟨Z1414,Z5229,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6214,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z173,Z3729,Z173,Z173⟩,⟨Z941,Z4790,Z941,Z941⟩,⟨(R u29 Z1556 29),(R Z5390 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6582,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z321,Z4028,Z321,Z321⟩,⟨Z1095,(R (R Z4949 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u100 Z1854 100),Z5553,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2714 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,Z4278,Z509,Z509⟩,⟨Z1278,Z5077,Z1278,Z1278⟩,⟨Z2133,(R Z5790 u103 103),Z2133,Z2133⟩,⟨(R u127 Z3044 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z7748,(R u1 Z40 1)⟩,⟨Z714,(R (R (R Z4639 u60 60) u103 103) u124 124),Z714,Z714⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z988,Z4827,Z988,Z988⟩,⟨(R Z1629 u16 16),(R (R Z5428 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2522,Z6690,Z2522,Z2522⟩⟩,⟨⟨Z354,(R (R Z4110 u60 60) u124 124),Z354,Z354⟩,⟨(R Z1142 u88 88),Z4972,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1920 u103 103),Z5593,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7197 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z542,Z4334,Z542,Z542⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨Z2181,Z5974,Z2181,Z2181⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7443 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨(R Z772 u80 80),Z4736,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),Z5315,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2381 u126 126),Z6374,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z273,Z3873,Z273,Z273⟩,⟨Z1004,(R (R Z4891 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5461 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1190,Z5003,Z1190,Z1190⟩,⟨(R u104 Z1963 104),(R (R Z5640 u60 60) u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u56 (R u24 Z2855 24) 56),Z7290,(R u56 (R u24 Z2855 24) 56),(R u56 (R u24 Z2855 24) 56)⟩⟩,⟨⟨Z561,Z4388,Z561,Z561⟩,⟨Z1356,Z5141,Z1356,Z1356⟩,⟨Z2212,Z6046,Z2212,Z2212⟩,⟨Z3328,(R (R Z7470 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z907,Z4757,Z907,Z907⟩,⟨(R u29 Z1505 29),Z5341,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6494,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,⟨(R Z1036 u88 88),Z4924,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1763,Z5515,Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z4220,Z491,Z491⟩,⟨(R u24 Z1209 24),Z5042,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2002 u40 40),(R (R Z5699 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2970 u60 60),Z7326,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z589,(R (R Z4459 u60 60) u124 124),Z589,Z589⟩,⟨Z1388,Z5197,Z1388,Z1388⟩,⟨Z2246,Z6126,Z2246,Z2246⟩,⟨Z3385,(R (R Z7487 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7617,(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4599,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,Z5238,Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6238,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3737,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z967,Z4799,Z967,Z967⟩,⟨(R u93 Z1580 93),Z5398,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6598,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,⟨(R u24 Z1107 24),Z4955,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u100 Z1860 100),(R Z5560 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2734,(R (R Z7079 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z518,Z4296,Z518,Z518⟩,⟨(R u93 Z1292 93),Z5082,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,(R (R Z5808 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7416 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7836,(R u1 Z44 1)⟩,⟨(R Z720 u80 80),(R (R Z4662 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1456,Z5278,Z1456,Z1456⟩,⟨(R u45 Z2334 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z992,Z4838,Z992,Z992⟩,⟨(R Z1654 u88 88),(R Z5435 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4126,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1146,Z4979,Z1146,Z1146⟩,⟨Z1943,Z5602,Z1943,Z1943⟩,⟨(R u56 Z2790 56),Z7212,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z546,Z4341,Z546,Z546⟩,⟨Z1336,Z5110,Z1336,Z1336⟩,⟨Z2185,Z5994,Z2185,Z2185⟩,⟨(R u62 Z3280 62),(R (R Z7450 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5320,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6390,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R u24 Z1008 24),Z4906,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1734 u36 36),(R (R Z5478 u60 60) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2574,(R (R Z6791 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z459,Z4190,Z459,Z459⟩,⟨(R Z1195 u88 88),Z5007,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,Z5657,Z1967,Z1967⟩,⟨(R u49 Z2901 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z565,(R (R Z4412 u60 60) u124 124),Z565,Z565⟩,⟨Z1360,Z5159,Z1360,Z1360⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨Z3337,(R (R Z7474 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z922,Z4769,Z922,Z922⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5349 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6526,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z297,Z3999,Z297,Z297⟩,⟨(R Z1040 u88 88),(R Z4929 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1788 u36 36),Z5523,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2613 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z497,Z4232,Z497,Z497⟩,⟨(R u24 Z1213 24),Z5058,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 Z2071 104),Z5720,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7356,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4492,Z594,Z594⟩,⟨Z1395,(R (R Z5205 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2269,Z6146,Z2269,Z2269⟩,⟨Z3413,Z7498,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3451,Z7538,(R u1 Z11 1)⟩,⟨Z605,Z4520,Z605,Z605⟩,⟨Z1407,Z5217,Z1407,Z1407⟩,⟨(R u100 Z2277 100),(R (R Z6174 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z162,Z3708,Z162,Z162⟩,⟨Z929,(R Z4776 u103 103),Z929,Z929⟩,⟨(R u93 Z1531 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u104 Z2475 104),Z6550,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,⟨(R u93 Z1070 93),Z4938,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5529 u60 60) u124 124),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2628,Z7021,Z2628,Z2628⟩⟩,⟨⟨Z502,(R (R Z4244 u60 60) u124 124),Z502,Z502⟩,⟨(R u24 Z1218 24),Z5064,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u45 Z2090 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2999,(R (R Z7398 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z7698,(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4611 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1430,(R (R Z5244 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z6278,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3758,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z979,(R (R Z4810 u60 60) u124 124),Z979,Z979⟩,⟨(R u93 Z1591 93),Z5418,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z6649,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z347,Z4074,Z347,Z347⟩,⟨Z1127,Z4961,Z1127,Z1127⟩,⟨(R u100 Z1868 100),(R (R Z5574 u60 60) u124 124),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2750 56),(R (R Z7173 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z528,Z4316,Z528,Z528⟩,⟨Z1311,Z5090,Z1311,Z1311⟩,⟨Z2158,(R (R Z5844 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u127 Z3245 127),(R (R Z7422 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),(R (R Z4684 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5286 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6341 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨Z997,(R Z4851 u103 103),Z997,Z997⟩,⟨Z1659,Z5445,Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z6768,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4136,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1154 24),Z4986,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1953 104),(R (R Z5622 u60 60) u124 124),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7243,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z554,(R (R Z4357 u60 60) u124 124),Z554,Z554⟩,⟨Z1347,Z5122,Z1347,Z1347⟩,⟨Z2197,Z6018,Z2197,Z2197⟩,⟨Z3318,(R (R Z7456 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4748 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z5328,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6422,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z286,Z3974,Z286,Z286⟩,⟨Z1023,Z4912,Z1023,Z1023⟩,⟨(R u100 Z1750 100),Z5488,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2579 49),Z6817,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z476,Z4203,Z476,Z476⟩,⟨Z1200,(R (R Z5026 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1990,(R (R Z5677 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u113 Z2934 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z574,Z4435,Z574,Z574⟩,⟨Z1374,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1374,Z1374⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨Z3357,(R (R Z7480 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7556,(R u65 Z20 65)⟩,⟨(R Z612 u80 80),Z4534,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1411,Z5226,Z1411,Z1411⟩,⟨(R u100 Z2286 100),Z6198,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3719,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z933,Z4785,Z933,Z933⟩,⟨Z1553,Z5384,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6566,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z315,(R Z4020 u103 103),Z315,Z315⟩,⟨(R u93 Z1083 93),Z4943,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5536,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7035,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z506,Z4260,Z506,Z506⟩,⟨(R u24 Z1222 24),Z5073,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2121 109),Z5738,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3038 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7729,(R u1 Z37 1)⟩,⟨(R Z694 u16 16),(R Z4627 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1442,(R (R Z5255 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u100 Z187 100),Z3762,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z984,Z4819,Z984,Z984⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5424,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2519 113),Z6666,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4089 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1139,Z4968,Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R Z5590 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7193 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z536,Z4326,Z536,Z536⟩,⟨Z1322,Z5096,Z1322,Z1322⟩,⟨Z2175,Z5962,Z2175,Z2175⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z767,Z4733,Z767,Z767⟩,⟨(R u29 Z1473 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z6358,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨(R u24 Z1001 24),(R (R Z4873 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5455,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1167,(R Z4994 u103 103),Z1167,Z1167⟩,⟨Z1960,Z5633,Z1960,Z1960⟩,⟨(R u56 (R u24 Z2849 24) 56),Z7275,(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩⟩,⟨⟨Z558,Z4370,Z558,Z558⟩,⟨Z1353,Z5132,Z1353,Z1353⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨Z3324,(R (R Z7460 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,Z4754,Z894,Z894⟩,⟨(R u29 Z1502 29),Z5335,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6438,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z290,Z3986,Z290,Z290⟩,⟨Z1030,Z4921,Z1030,Z1030⟩,⟨(R u100 Z1754 100),(R (R Z5500 u60 60) u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2590 49),Z6874,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z486,Z4208,Z486,Z486⟩,⟨(R u24 Z1206 24),Z5036,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1999 u40 40),(R (R Z5690 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u62 Z2952 62),Z7319,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z581,Z4446,Z581,Z581⟩,⟨Z1383,(R (R Z5184 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2241,(R (R Z6110 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3373,(R (R Z7484 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7587,(R u65 Z24 65)⟩,⟨(R Z616 u80 80),(R Z4591 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1415,Z5230,Z1415,Z1415⟩,⟨(R u45 Z2302 45),Z6218,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3732,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z958,Z4792,Z958,Z958⟩,⟨(R u29 Z1564 29),(R Z5391 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6586,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z323,(R (R Z4038 u60 60) u124 124),Z323,Z323⟩,⟨(R u24 Z1096 24),Z4952,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5554,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2719 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,Z4280,Z510,Z510⟩,⟨(R u93 Z1281 93),Z5079,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2136,Z2136⟩,⟨(R Z3049 u124 124),(R (R Z7410 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,Z7760,(R u1 Z41 1)⟩,⟨Z715,(R (R (R Z4640 u60 60) u103 103) u124 124),Z715,Z715⟩,⟨Z1450,Z5262,Z1450,Z1450⟩,⟨(R u45 Z2331 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z989,Z4829,Z989,Z989⟩,⟨Z1639,Z5431,Z1639,Z1639⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4111 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1143 u88 88),Z4973,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1924,(R (R Z5595 u60 60) u124 124),Z1924,Z1924⟩,⟨(R Z2785 u126 126),(R (R Z7199 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z543,Z4336,Z543,Z543⟩,⟨Z1329,(R Z5107 u103 103),Z1329,Z1329⟩,⟨Z2182,Z5978,Z2182,Z2182⟩,⟨Z3264,(R (R Z7444 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R Z773 u80 80),Z4737,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),Z5316,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6378,Z2382,Z2382⟩⟩,⟨⟨Z275,Z3874,Z275,Z275⟩,⟨Z1005,(R (R Z4895 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4178 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1191,(R Z5004 u103 103),Z1191,Z1191⟩,⟨(R u104 Z1964 104),(R (R Z5644 u60 60) u124 124),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u56 (R u24 Z2858 24) 56),(R (R Z7293 u16 16) u80 80),(R u56 (R u24 Z2858 24) 56),(R u56 (R u24 Z2858 24) 56)⟩⟩,⟨⟨Z562,(R Z4392 u103 103),Z562,Z562⟩,⟨Z1357,Z5142,Z1357,Z1357⟩,⟨Z2219,Z6050,Z2219,Z2219⟩,⟨Z3331,(R (R Z7471 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,Z4761,Z908,Z908⟩,⟨(R u29 Z1506 29),Z5345,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2458 u16 16),Z6498,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z294,Z3992,Z294,Z294⟩,⟨(R Z1037 u88 88),Z4925,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,(R Z4222 u103 103),Z492,Z492⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5044 u60 60) u124 124),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2003,(R Z5717 u103 103),Z2003,Z2003⟩,⟨Z2982,Z7344,Z2982,Z2982⟩⟩,⟨⟨(R Z590 u16 16),Z4470,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1389,Z5199,Z1389,Z1389⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨Z3392,(R (R Z7488 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z7620,(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4602,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1421,(R Z5239 u103 103),Z1421,Z1421⟩,⟨(R u109 Z2314 109),Z6242,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z178,Z3738,Z178,Z178⟩,⟨Z968,Z4800,Z968,Z968⟩,⟨(R u93 Z1581 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,⟨(R u24 Z1108 24),Z4957,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5561 u103 103),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z519,(R (R Z4301 u60 60) u124 124),Z519,Z519⟩,⟨(R u93 Z1293 93),Z5083,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2151,Z2151⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7417 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7841,(R u1 Z45 1)⟩,⟨(R Z721 u80 80),(R (R Z4663 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1460,Z5279,Z1460,Z1460⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6326 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z993,Z4840,Z993,Z993⟩,⟨(R Z1655 u80 80),Z5437,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z380,Z4128,Z380,Z380⟩,⟨(R Z1147 u88 88),Z4980,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1945 u40 40),Z5603,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2793 56),Z7214,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z547,Z4343,Z547,Z547⟩,⟨Z1337,(R (R Z5112 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2186,Z6002,Z2186,Z2186⟩,⟨(R u56 Z3284 56),(R (R Z7451 u16 16) u80 80),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4743 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z5321,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),Z6394,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1009,Z4907,Z1009,Z1009⟩,⟨(R Z1735 u36 36),(R Z5481 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2575,(R (R Z6792 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z465,Z4191,Z465,Z465⟩,⟨(R Z1196 u88 88),(R (R Z5009 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u113 Z2921 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨Z1362,Z5160,Z1362,Z1362⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨Z3339,(R (R Z7476 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z923,Z4770,Z923,Z923⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5352,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u104 Z2466 104),Z6530,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z298,Z4001,Z298,Z298⟩,⟨(R Z1041 u88 88),Z4931,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1789 u36 36),(R Z5524 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2614 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,Z4234,Z498,Z498⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5059,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5722 u60 60) u124 124),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7369,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z595,Z4494,Z595,Z595⟩,⟨Z1396,Z5209,Z1396,Z1396⟩,⟨(R u100 Z2270 100),Z6150,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3417,Z7500,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36945 ok36945)
