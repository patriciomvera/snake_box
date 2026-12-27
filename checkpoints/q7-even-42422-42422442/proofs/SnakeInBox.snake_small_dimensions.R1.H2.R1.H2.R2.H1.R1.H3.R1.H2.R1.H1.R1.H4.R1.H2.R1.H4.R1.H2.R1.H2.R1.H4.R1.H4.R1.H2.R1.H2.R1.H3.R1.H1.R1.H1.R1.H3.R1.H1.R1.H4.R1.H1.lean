import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s15418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134152767569976) (lf 57349) (lf 57349)) (lf 103915996881045) (lf 8523603999) (lf 3506557)) (node (lf 11610988683) (lf 4362592287) (lf 16175145191) (lf 131953610063926)) (node (lf 819742003734659206) (lf 42336231399437) (lf 9224480056519836713138) (lf 1130512367248523272)) (node (lf 57728185999397) (lf 9002984002601856041108) (lf 3473695) (lf 1130537661385048152))) (node (node (lf 9463472261) (lf 135801968418983) (lf 1925349) (lf 1179664)) (node (lf 3154370575) (lf 1441187619047702584) (lf 7584194605) (lf 131955623329876)) (node (lf 10671546511) (lf 8707854109071898132620) (lf 140204310421687) (lf 16845488142)) (node (lf 11745468587) (lf 135804116066455) (lf 3178821) (lf 127552476479496))) (node (node (lf 9597689991) (lf 106115288719529) (lf 16443613413) (lf 1294366)) (node (lf 79724190736521) (lf 1468229559387742214) (lf 140203907735787) (lf 112160789856286)) (node (lf 99517145063557) (lf 53331750395921) (lf 208914994659388) (lf 16845684774)) (node (lf 1062952877763674276) (lf 12765570287955020955674) (lf 3359067) (lf 135249460641806))) (node (node (lf 1188972292932182020) (lf 2056371) (lf 16577798375) (lf 139649520484396)) (node (lf 14295408787) (lf 14564237449) (lf 62129722695761) (lf 139649654702126)) (node (lf 127005875364007) (lf 14430134419) (lf 3285391) (lf 16846340214)) (node (lf 1071961176664227982) (lf 6241820749) (lf 3244397) (lf 101166076067876)))) (node (node (node (node (lf 1106053) (lf 127557308317776) (lf 1106053) (lf 1106053)) (lf 9002857885867424759956) (lf 1843297) (lf 3408255)) (node (lf 11611021453) (lf 4228243487) (lf 15638241449) (lf 116561118134336)) (node (lf 963870386419851398) (lf 100344827939109294114947140) (lf 13724904574675183108148) (lf 1130534357481406472)) (node (lf 92919941079177) (lf 65426915254343) (lf 3162407) (lf 1130534364192292972))) (node (node (lf 11074117765) (lf 135801968320663) (lf 1990891) (lf 8855193839290336739344)) (node (lf 96217938911367) (lf 175926223011896) (lf 132507057873101) (lf 1753174)) (node (lf 999903581552427150) (lf 5436399631) (lf 140204310192311) (lf 1130511268542185492)) (node (lf 15772016811) (lf 9076770979996205891734) (lf 3162439) (lf 114358605185036))) (node (node (lf 10134610055) (lf 499755) (lf 16443547813) (lf 112161460944936)) (node (lf 9731940489) (lf 14027382981) (lf 140203907735727) (lf 131951999451166)) (node (lf 1026915284316102788) (lf 16174948557) (lf 17114783983) (lf 1130534359494672422)) (node (lf 1062952877763625100) (lf 2056413) (lf 3375457) (lf 90170020102166))) (node (node (lf 756683911430455428) (lf 4362575917) (lf 16040911047) (lf 131953073193006)) (node (lf 14295670933) (lf 15638143113) (lf 16175194349) (lf 8855392030659290234956)) (node (lf 1035927981531660455) (lf 64327403610181) (lf 3547567) (lf 1130534360702631992)) (node (lf 12282388627) (lf 1810645) (lf 3482023) (lf 101166210285606)))) (node (node (node (lf 1204359) (lf 1499191) (lf 1585320401457315920) (lf 92368640737296)) (node (lf 13758472325) (lf 12953575599) (lf 16040960235) (lf 1572928)) (node (lf 1548437) (lf 112713566560397) (lf 134706416615604) (lf 1130485979237498892)) (node (lf 128105521160357) (lf 65426781003799) (lf 3457325) (lf 76974940848136))) (node (node (lf 1105927) (lf 9076626847213796245654) (lf 7852597349) (lf 94568603549726)) (node (lf 783713206245908614) (lf 1459221259950268420) (lf 132507057823917) (lf 139653010145376)) (node (lf 1581201) (lf 7449665551) (lf 1144050111280234678) (lf 16845553686)) (node (lf 11068316684945203691532) (lf 53332287348821) (lf 3391821) (lf 91268994875406))) (node (node (lf 13355901063) (lf 1564861) (lf 7986815079) (lf 95669054717996)) (node (lf 10134659219) (lf 15638077639) (lf 1080995317913796782) (lf 8855220874082240544808)) (node (lf 10847144912192706764806) (lf 16174948497) (lf 17114734785) (lf 13288128539)) (node (lf 96218744414351) (lf 1728715) (lf 3514795) (lf 108861718052886))) (node (node (lf 11476787339) (lf 12953559221) (lf 15503777959) (lf 105565196386356)) (node (lf 84023517546408279781031942) (lf 1044953874766020744) (lf 16175145169) (lf 9371909876321398472788)) (node (lf 1384489) (lf 134704470319301) (lf 3293449) (lf 1130531062973005892)) (node (lf 1482805) (lf 794719) (lf 3252619) (lf 118758396592166)))) (node (node (node (lf 1409359877) (lf 65424633159703) (lf 1843409) (lf 100065222246416)) (node (lf 1171471) (lf 17114325175) (lf 9224444023324234301610) (lf 131955086458956)) (node (lf 120958896734348) (lf 130306960662733) (lf 69826975260759) (lf 1130531059214909452)) (node (lf 1044928033423917192) (lf 135804250415303) (lf 3408193) (lf 101164197019656))) (node (node (lf 4764803079) (lf 35737953558581) (lf 15906709733) (lf 105563719991326)) (node (lf 44531361898509) (lf 15369674949) (lf 1957999) (lf 6346436652957855711262)) (node (lf 10773348923201055662084) (lf 6510223437) (lf 2089211) (lf 1130531059885998102)) (node (lf 130303739125901) (lf 123159866687700) (lf 3539279) (lf 114358739402766))) (node (node (lf 22541129293831) (lf 1564851) (lf 7986798663) (lf 112161729380396)) (node (lf 945853788350218387) (lf 14564335813) (lf 1974385) (lf 9372026945722454507560)) (node (lf 100616656707719) (lf 14430150867) (lf 139654084690112) (lf 16846225512)) (node (lf 855780147877691534) (lf 1810525) (lf 3211625) (lf 129752439291926))) (node (node (lf 42332338626571) (lf 1548469) (lf 13282160193960349040680) (lf 139650057355316)) (node (lf 100615985488007) (lf 13758980235) (lf 16443662515) (lf 1130494775062216712)) (node (lf 31338833174537) (lf 134704470204565) (lf 3277077) (lf 1130522267014070342)) (node (lf 134702322573461) (lf 8523604055) (lf 3375485) (lf 114361557975096))))) (node (node (node (node (node (lf 155653) (lf 135252279214136) (lf 155653) (lf 155653)) (lf 134702322458773) (lf 17114587351) (lf 3539325)) (node (lf 13758472331) (lf 8523358271) (lf 15638257833) (lf 1490998)) (node (lf 963857191810515078) (lf 59928820162629) (lf 2007157) (lf 1130522262853320712)) (node (lf 57727112224777) (lf 9003002017000365523092) (lf 3490079) (lf 1130533264412213352))) (node (node (lf 10000343173) (lf 135801968418967) (lf 1990885) (lf 139647641436176)) (node (lf 96216999387275) (lf 1441187619047702584) (lf 7315693613) (lf 1736788)) (node (lf 14966579351) (lf 8707854107422429315212) (lf 135805995245751) (lf 1130494775867523092)) (node (lf 11611234443) (lf 9076798002144061571270) (lf 3195205) (lf 130851011411976))) (node (node (lf 10134560903) (lf 101717040857256) (lf 15906676933) (lf 139648580960286)) (node (lf 9731956877) (lf 15503909063) (lf 132507192090799) (lf 116558836432926)) (node (lf 125906229469349) (lf 62127843418129) (lf 208914457788476) (lf 1130504672680280102)) (node (lf 1062944631225090188) (lf 1827037) (lf 3391835) (lf 82473304375316))) (node (node (lf 9731907719) (lf 2056363) (lf 15638257863) (lf 105564793733166)) (node (lf 117110136283283) (lf 15637979273) (lf 1657386792662171728) (lf 117659824472116)) (node (lf 127005338427527) (lf 16309182611) (lf 3350935) (lf 1130511270958104632)) (node (lf 12282405043) (lf 761941) (lf 3285391) (lf 114360215797796)))) (node (node (node (node (lf 1138821) (lf 127557845188696) (lf 1138821) (lf 1138821)) (lf 9002839869819446395028) (lf 12986944728738600517712) (lf 3473791)) (node (lf 13758505101) (lf 8523341871) (lf 16175145129) (lf 117660629778496)) (node (lf 7896026205551422750854) (lf 100344827939109294114947084) (lf 134706483601589) (lf 1130537656016338952)) (node (lf 128104447402149) (lf 48934106488855) (lf 3211559) (lf 1130537662727225452))) (node (node (lf 11074183301) (lf 7010591510958326464662) (lf 133056612319460) (lf 112159850332176)) (node (lf 711647915559436422) (lf 1581247) (lf 132507057873069) (lf 139652339056726)) (node (lf 1302673) (lf 7449747471) (lf 135805189939383) (lf 1130522263658627092)) (node (lf 1053937981860438154) (lf 9076798002144061472918) (lf 3211591) (lf 81373390077966))) (node (node (lf 11208351879) (lf 499739) (lf 15369543845) (lf 131952670539816)) (node (lf 14026940553) (lf 15637995717) (lf 140203773485231) (lf 139648580960286)) (node (lf 1026919682362613892) (lf 14027432081) (lf 17114718431) (lf 1130537658029604902)) (node (lf 1433647) (lf 1827027) (lf 3408225) (lf 91269531746326))) (node (node (lf 9597722763) (lf 532541) (lf 16040911015) (lf 1425454)) (node (lf 954862087049461892) (lf 1044953874766020804) (lf 16175194345) (lf 116561923440716)) (node (lf 1035923583082487942) (lf 48933972254741) (lf 3383707) (lf 1130538758749208632)) (node (lf 16308953267) (lf 1810637) (lf 3195253) (lf 107763280150566)))) (node (node (node (lf 1204363) (lf 31339772698647) (lf 1585320401323098192) (lf 94567664025616)) (node (lf 112711552835717) (lf 17114341567) (lf 15906726091) (lf 139650862661696)) (node (lf 1810581) (lf 130305886871693) (lf 134706416484532) (lf 1130494775330652172)) (node (lf 128104447385737) (lf 65427317907527) (lf 3522863) (lf 78074452492296))) (node (node (lf 1006706695) (lf 9076653869361651826838) (lf 7047258181) (lf 95668115193886)) (node (lf 783713206178758790) (lf 1459221260487139332) (lf 132507057627309) (lf 1966192)) (node (lf 1843345) (lf 12322848423588385046542) (lf 1112522164304265398) (lf 1130504671606538262)) (node (lf 11068532865973856059404) (lf 1549291054346977364) (lf 3457357) (lf 101164599672846))) (node (node (lf 13356032135) (lf 1548467) (lf 7047274567) (lf 98967589650476)) (node (lf 12013707411) (lf 14027382921) (lf 1144046262788374702) (lf 116559507521576)) (node (lf 100617059377319) (lf 1080987069898653840) (lf 16175079617) (lf 16845946950)) (node (lf 131403384971431) (lf 2056403) (lf 3539297) (lf 114359276273686))) (node (node (lf 13624270987) (lf 12953559213) (lf 9076870068535266164902) (lf 112162266251316)) (node (lf 100615985488019) (lf 1044953874766004360) (lf 1085498367919587536) (lf 138001057775643)) (node (lf 31338833174565) (lf 134704738771141) (lf 3326217) (lf 1130533261996294212)) (node (lf 64325255864357) (lf 8523620447) (lf 3449251) (lf 127554489745446)))) (node (node (node (lf 4630585349) (lf 101717107859607) (lf 843877) (lf 105562780467216)) (node (lf 25840603766799) (lf 12819226783) (lf 1941613) (lf 1671244)) (node (lf 10551960965571011592206) (lf 8707854109071898132676) (lf 69826975031351) (lf 1130533258238197772)) (node (lf 1044936279962468488) (lf 135804250415255) (lf 3506497) (lf 108860778528776))) (node (node (lf 2617434119) (lf 35737953542185) (lf 16443580645) (lf 112160789856286)) (node (lf 44531361898505) (lf 125908377247941) (lf 8523751535) (lf 8855193846986918133790)) (node (lf 99517413531813) (lf 7584096337) (lf 2056435) (lf 1130533258909286422)) (node (lf 130304812884133) (lf 778333) (lf 3424599) (lf 118756785979406))) (node (node (lf 9740061023700435124228) (lf 1564843) (lf 7986798631) (lf 117659287601196)) (node (lf 1243039678052057092) (lf 15638077637) (lf 62129856946281) (lf 139649252048936)) (node (lf 127005875314855) (lf 16309199059) (lf 16107962560) (lf 16846258284)) (node (lf 1071961176664260774) (lf 6510321749) (lf 3309929) (lf 130851950936086))) (node (node (lf 42334217707533) (lf 1548461) (lf 1621353597059760168) (lf 105565330604086)) (node (lf 118208171532423) (lf 15772246155) (lf 16577880275) (lf 16845438984)) (node (lf 57728185999399) (lf 9003002018649834406084) (lf 3277079) (lf 1130531064315183192)) (node (lf 103916265447589) (lf 6376054815) (lf 3391869) (lf 118759604551736))))) (node (node (node (node (node (lf 155655) (lf 114362497499206) (lf 155655) (lf 155655)) (lf 6936804533563976614036) (lf 14967038111) (lf 3359103)) (node (lf 112711552835723) (lf 4228309023) (lf 16175145189) (lf 139650191573046)) (node (lf 963870386419851410) (lf 44535388872717) (lf 7852679253) (lf 1130531058946473992)) (node (lf 57728185999369) (lf 9003002018649834291348) (lf 3195173) (lf 1130534363923857512))) (node (node (lf 11074084997) (lf 105015642742935) (lf 1925351) (lf 8855148803294062952464)) (node (lf 96216999387271) (lf 175926223028284) (lf 7315497005) (lf 139652204838996)) (node (lf 12819095695) (lf 8707854109071898083468) (lf 140204310323415) (lf 16845537300)) (node (lf 15772000427) (lf 8191327264458147414166) (lf 3260741) (lf 78074720927756))) (node (node (lf 11208302727) (lf 105565532897448) (lf 15906676901) (lf 95668786282536)) (node (lf 9731956873) (lf 14430036103) (lf 140203907735783) (lf 117658348077086)) (node (lf 99517413499013) (lf 62128917192721) (lf 1720444884563509310) (lf 1130511269750145062)) (node (lf 1062952877763674252) (lf 1810643) (lf 3440987) (lf 91269397528596))) (node (node (lf 11342520455) (lf 1126004373065187498) (lf 15638257831) (lf 112161863598126)) (node (lf 12147925125) (lf 15638143185) (lf 1657386792662138960) (lf 116561118134336)) (node (lf 127005875298439) (lf 1744981) (lf 3416479) (lf 1130522266074546232)) (node (lf 12148170899) (lf 761933) (lf 3408241) (lf 118758262374436)))) (node (node (node (node (lf 1204357) (lf 130857453863016) (lf 1204357) (lf 1204357)) (lf 9002857884217955877012) (lf 1585320401457348696) (lf 3506559)) (node (lf 112711552868493) (lf 8523341855) (lf 1080992019110461608) (lf 123158187999296)) (node (lf 253979) (lf 130306155323595) (lf 134705544077493) (lf 1130538755527983112)) (node (lf 128105521160359) (lf 65426915254295) (lf 3309863) (lf 1130537662861443182))) (node (node (lf 13221666949) (lf 9076653869361651925158) (lf 1876069) (lf 131951059927056)) (node (lf 783705509597364358) (lf 1581241) (lf 130307900154029) (lf 131956428636256)) (node (lf 1581215) (lf 5033746447) (lf 1144050111280365782) (lf 1130531059751780372)) (node (lf 1417261) (lf 9076798001593970114710) (lf 3260743) (lf 82472901722126))) (node (node (lf 13355835527) (lf 516139) (lf 1892455) (lf 1376296)) (node (lf 936828446616682632) (lf 13356277897) (lf 140203773452463) (lf 6715389554328785485864)) (node (lf 1026919682631049348) (lf 132505178579089) (lf 9408965512754617893054) (lf 16845832248)) (node (lf 61026049777679) (lf 1827019) (lf 3473761) (lf 101165136543766))) (node (node (lf 11476770955) (lf 499765) (lf 16577781959) (lf 139649654702126)) (node (lf 1237015) (lf 1044949476048404616) (lf 16175194321) (lf 9372026965513663807564)) (node (lf 1035927981128999046) (lf 64327403610133) (lf 3178761) (lf 1130512371275055172)) (node (lf 16308920467) (lf 1826911) (lf 3228021) (lf 108862791794726)))) (node (node (node (lf 80273610948740) (lf 65424767508519) (lf 15101272273) (lf 95667175669776)) (node (lf 13758734477) (lf 12819292335) (lf 15906726059) (lf 117661435084876)) (node (lf 1810573) (lf 130306155323589) (lf 134705476960436) (lf 16845471756)) (node (lf 828755251310133384) (lf 65426780905495) (lf 3350935) (lf 90169080578056))) (node (node (lf 1543577607) (lf 9076653868811560468630) (lf 7852630117) (lf 98966650126366)) (node (lf 1187857) (lf 14295867589) (lf 130307497500845) (lf 139654083887216)) (node (lf 1843393) (lf 12322920488879407054862) (lf 1144050110474928310) (lf 1130511268676403222)) (node (lf 95119232770189) (lf 189121973370964) (lf 3359055) (lf 107761669537806))) (node (node (lf 7305658333200028598407) (lf 1548459) (lf 7047274535) (lf 100067101294636)) (node (lf 12013723795) (lf 14564253833) (lf 1144046262788341934) (lf 123156577386536)) (node (lf 96218610196615) (lf 1728595) (lf 17047617760) (lf 16846028880)) (node (lf 105015105872015) (lf 2056395) (lf 3195235) (lf 118757322850326))) (node (node (lf 909820592747806859) (lf 1581245) (lf 1908841) (lf 131953475846196)) (node (lf 118208171532435) (lf 630859) (lf 7986913395) (lf 1130484879457419272)) (node (lf 22542605918217) (lf 119311307415701) (lf 3522833) (lf 1130534361507938372)) (node (lf 101716973740197) (lf 6510338079) (lf 3187075) (lf 107764488110136)))) (node (node (node (lf 4630618117) (lf 135802102669479) (lf 1594336947366314084) (lf 112159850332176)) (node (lf 2080514063) (lf 17114325167) (lf 7315742797) (lf 139651667968076)) (node (lf 10551960982613777399830) (lf 8117504253868195217548) (lf 13798700558169410289718) (lf 1130534357749841932)) (node (lf 1044936279962452104) (lf 118211661586583) (lf 3522881) (lf 114358336749576))) (node (node (lf 4764917767) (lf 106115288719541) (lf 15638241477) (lf 117658348077086)) (node (lf 44531361882121) (lf 1026937276964839556) (lf 7584210991) (lf 95668115193886)) (node (lf 95119098552453) (lf 6510223377) (lf 2056427) (lf 1130537656955863062)) (node (lf 130303739076749) (lf 761931) (lf 3211609) (lf 127552879132686))) (node (node (lf 1188972292462395396) (lf 2056383) (lf 6912794663) (lf 131952938975276)) (node (lf 10182981059645083369476) (lf 14027366537) (lf 62129856946257) (lf 9371810776238875213870)) (node (lf 127004935774343) (lf 14295916691) (lf 3195139) (lf 16846274670)) (node (lf 1071952929991475342) (lf 6510321741) (lf 3342697) (lf 134150485868566))) (node (node (lf 95117487743115) (lf 4362592311) (lf 1621357445551800360) (lf 112162400469046)) (node (lf 118209782210711) (lf 128656552321162) (lf 16577880243) (lf 1130504670667014152)) (node (lf 57727112241161) (lf 8117540287063797563540) (lf 3359007) (lf 1130533263338471512)) (node (lf 101716973625493) (lf 1040479) (lf 3416479) (lf 127555697705016))))) (node (node (node (node (node (lf 1161938600137375748) (lf 127556637229126) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 9002857885867424759972) (lf 17114587295) (lf 3383707)) (node (lf 95117487743109) (lf 8523341879) (lf 132506789388457) (lf 112163071557696)) (node (lf 963870385950048390) (lf 59928551661581) (lf 7852433461) (lf 1130533257969762312)) (node (lf 101716168335525) (lf 1761367) (lf 3326245) (lf 1130537662458789992))) (node (node (lf 10000375941) (lf 135802505322663) (lf 1990887) (lf 86871082516496)) (node (lf 96217938911371) (lf 175926223028280) (lf 110016382146554406048989228) (lf 131955757547606)) (node (lf 14966579343) (lf 7449747527) (lf 140204310323383) (lf 1130504671472320532)) (node (lf 11745452171) (lf 9076798002144061571222) (lf 3342661) (lf 108861046964236))) (node (node (lf 13355786375) (lf 516157) (lf 16443547845) (lf 100066832859176)) (node (lf 114908697059465) (lf 126458200121478) (lf 132507192058031) (lf 9371909846634584522782)) (node (lf 125906229502117) (lf 15101206733) (lf 1720444884026638398) (lf 1130533259983028262)) (node (lf 8707709974640019669132) (lf 1810635) (lf 3318163) (lf 101165002326036))) (node (node (lf 11342520453) (lf 4362575925) (lf 16577847527) (lf 117659421818926)) (node (lf 14295408773) (lf 14564335753) (lf 132507192107241) (lf 117660629778496)) (node (lf 819750800968704134) (lf 64327135158341) (lf 3482023) (lf 1130533261190987832)) (node (lf 16308936883) (lf 14832804045) (lf 3457393) (lf 127554355527716)))) (node (node (node (node (lf 1138823) (lf 135255768875116) (lf 1138823) (lf 1138823)) (lf 9002857885867424645268) (lf 1585320401457348688) (lf 86871082516496)) (node (lf 11610988677) (lf 12953575607) (lf 7449976939) (lf 131954281152576)) (node (lf 1220749) (lf 114912724082829) (lf 134706416615636) (lf 1130484879725854732)) (node (lf 101716168319113) (lf 65426781003847) (lf 3391789) (lf 1130538762373087342))) (node (node (lf 13221798021) (lf 9076653869361651925142) (lf 7315726437) (lf 92369580261406)) (node (lf 783713206245908618) (lf 1459221260487196741) (lf 132507057823949) (lf 1835104)) (node (lf 1843359) (lf 7449698319) (lf 1144050111280365750) (lf 1130533258775068692)) (node (lf 59926403915789) (lf 1777753) (lf 3293511) (lf 90169483231246))) (node (node (lf 11208417415) (lf 516123) (lf 7449944167) (lf 139649252048936)) (node (lf 1204243) (lf 14564335815) (lf 1144046262788374758) (lf 94569274638376)) (node (lf 10847144907794660253702) (lf 16175079633) (lf 17114734817) (lf 16845930564)) (node (lf 11142328850567594852366) (lf 2056415) (lf 3490145) (lf 107762206408726))) (node (node (lf 13624254603) (lf 499757) (lf 16577781927) (lf 100067638165556)) (node (lf 47832447049751) (lf 1044953874094915720) (lf 16175177937) (lf 117661971955796)) (node (lf 1035927981531652230) (lf 64327135043605) (lf 3211529) (lf 1130522266879852612)) (node (lf 1089971177462849682) (lf 6510338135) (lf 3211639) (lf 114360350015526)))) (node (node (node (lf 872488965) (lf 65424767508503) (lf 1843417) (lf 98965710602256)) (node (lf 7527046280383705464964) (lf 12819292319) (lf 16040943819) (lf 123158993305676)) (node (lf 1810621) (lf 114912724033677) (lf 2023543) (lf 1130504670935449612)) (node (lf 1044936279962468516) (lf 103367511432038939215151126) (lf 3375425) (lf 91268592222216))) (node (node (lf 2617319431) (lf 1515577) (lf 7852564549) (lf 100066161770526)) (node (lf 9346855575561) (lf 15369609413) (lf 1080994218402152652) (lf 2080894)) (node (lf 123158188507280) (lf 1712209) (lf 9372058511608756486326) (lf 1130522263792844822)) (node (lf 130303739125925) (lf 14564384981) (lf 3457359) (lf 108861181181966))) (node (node (lf 1122313) (lf 2056381) (lf 7986864231) (lf 105564659515436)) (node (lf 14161207443) (lf 15637995657) (lf 1144045712696983726) (lf 9371954888128416448552)) (node (lf 127005338443943) (lf 5839167571) (lf 17047486656) (lf 16846094424)) (node (lf 131403384938639) (lf 1126021967398977738) (lf 3178857) (lf 127553416003606))) (node (node (lf 1155085) (lf 12685058221) (lf 1621357445551800420) (lf 1474612)) (node (lf 118209782145171) (lf 15772262603) (lf 16577896691) (lf 1130485978969063432)) (node (lf 57727112241189) (lf 134705007206597) (lf 3195157) (lf 1130537660042870852)) (node (lf 99517816152213) (lf 778327) (lf 3219847) (lf 108863999754296)))) (node (node (node (lf 4630683653) (lf 100617327796375) (lf 1892581) (lf 131951059927056)) (node (lf 3154255887) (lf 17114325151) (lf 7584194637) (lf 117661971955796)) (node (lf 10551960982613777399822) (lf 8707800064226900869260) (lf 140204310421719) (lf 1130538755796418572)) (node (lf 3154485291) (lf 122609976533143) (lf 3547567) (lf 118756383326216))) (node (node (lf 4765048839) (lf 101717107974313) (lf 15638241445) (lf 131951999451166)) (node (lf 1225023080250834952) (lf 1630279) (lf 8523735087) (lf 100066161770526)) (node (lf 125905692598437) (lf 62128917192781) (lf 208914994790492) (lf 16845668388)) (node (lf 846771849111306380) (lf 778315) (lf 3277145) (lf 134149948997646))) (node (node (lf 1188972292932182022) (lf 1466539) (lf 16040927463) (lf 1409068)) (node (lf 12147925139) (lf 15638143173) (lf 62129856913489) (lf 8855355985369596788782)) (node (lf 100617059360903) (lf 16309215443) (lf 3219847) (lf 16846323828)) (node (lf 1071961176664260750) (lf 794717) (lf 3195245) (lf 91270471270436))) (node (node (lf 112709673787531) (lf 4362592303) (lf 1621357445551783976) (lf 117659958689846)) (node (lf 118209782145159) (lf 1679437) (lf 16309182643) (lf 1130511267736879112)) (node (lf 31338833158153) (lf 9003002018649834406036) (lf 3408159) (lf 1130534362850115672)) (node (lf 134702591025317) (lf 778271) (lf 3473789) (lf 130854232637496))))))
set_option maxRecDepth 524288 in
private def p15418 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11740a8403388ca00ca3eec45907120b023edc83f0b55171e2e3858c8fb310bc23d47d788ce14dc21484d6875710dc1b482b2820b048408243a987520f2c1d547d586b20e9a2bdc4f7088e10aa1b5c36b0565086610c857a872b11641ca82c08fa71f2401c85718bb60174119c5c70ae108c6118825904651f4601080c10f611f3e10a817b02a2160423e47cb801a002408045e38012040a2bdc45500760542107c5e30af5082e107825304150426029883c820b042400881048b2308ec33b451585020fd41b845138a2a108c28941b387ca01ec1d084a5036617fc2f485908f93114c23d47c5889605323e1c4f70a211f0627b84470a211efe14a822a8f77034408145dd8b2a17723dbc0d101d51ed607482088f6301ac04b45358a72155a298c531084e14d23d6c46f02dd1eae14888488ea3119c2a4852e86b70d6c28045fb8b5617ae2fb85ea8beb01ac05545f1834600522dfc21502a116de01f82c08b53078c13245a588d610aa2c2c4d50ad9160626a85d6873b00441ce4577834207622b3c42b0a7613ec1eb456588be12322b1c5fb0aca172c20645618bea16a22afc43305611576219847a86e30dc42064497821a0a24050811e860309fc18043a184de12942a14377881e0dc615281d58b9e17442cd418d87ca127c2714125804a11240ff818f0295001e003855f0ab9044624b82fc80e3014403840db881e02c62a380738c0a1722038c3a108da0b1a02cc29d027100ce10d818d02d900c601a803900e61f4403980bd006a1f4c0398035006e1f2c02c847100e602d401a803300621eb43ed82c7059e0b240eb83870faa1f3c421816b016202b42bb81270016004c3e18071043a08fc06d83a680e301cc01a87d5070e15dc3e180330f5a00c405a81d7015a01c4009800b0162049c092873102220754110826483ab08bc1d381e301b70d64075405988e201cc05a8035006600c43d682d1058e0b3c16487d7070e1f543e781d5016202b40b5807100e600d402c87d701b61f0c01987ad024a158c3e481870b490756039803500661eb402c81d103aa113c39888350226158c2bb830706d21f243e187d90fba00ac1018441029605340a981bb04ca0376069886080e702f401c807301ba20121a3c37106ee0f5a06ec037007201cc3f68073007200cc3db8031016a01cc05e8059006a00e401987530ea2037213ac2290b79037609085f10b0e07440ea821f02a6099431783ff023616042b385b706660bd4324834704ea04da039c0bd006e037403987ee873f0484081839d802602aa039c0dd006e00cc03987b082270004432407381ba02d401b803102420b3c05580730026040c1cf839d0e820f5c3f88031024202d4055801302060e1c06e803702261f142bb87aa83d707ac132454d87ce0c821dac1e304590c0613582a4822f15842df83b481bb02f401981170f7202d42f8805901ba054c32640dd822e02f4019803101b904e629c854c822f00cc08b813905921ed209cc033022e11c402c8031058e0e8409c87c0822f11c405a8031024217c403982c703a20754164839f073a0c043a783d70b0e087c08b4301806211c416383a1016a17c41688121017a016401a8039006616140a9862f021a0ffc08d85810ace16dc19983010c92213442d47ab85921faa06ec0b50b0e1ee2002c005000203722bbc36b000a00042bb40dd81ba20dc1da45f1824202ba2dec4f70a65045e08b82648b4b00d43eb873100ae06742de802b06ca0da43ee820308920534075827b0af3034c13240db88660014000836b056616942b0857901b5161605e8059016a00dc01c80330062161c3db87b108e20b1c1d087c10f7204e600082cf05a21eec3de843308a2216403d847b0bb2157c2c285a302720acc3d7836506d60da43d587bf01a200ac10180ea8b0f048442e4563889e10cc00085f108f601ec2ee81390ac6161a2dec0010866113c2de4865886616f623d8833056515de1da85bd0bee15dc06d48638bc616fa430c4f903dd01ce03980aa90b70fac17f803105a20b1c1cf83a1073a0f5c17c80ab10b521363ac88590ec115f6426857c90bf12e40ef456b8ad615f242ec0ab00260402305c60b0b6d216e3de87c110b3114441a48578a7205bc235846f0a992156237816c90a70354080485181a20402427c12f0c71213630385c89097039c0708014909306840ef484787ce0df2422c83b081d210e238816e8be3113c41a45b58c0e16d22f0c5f10bc1210627b850e906f20dc2bb483f8bee168a41ec47102d9163e2fe858e8ad715ac2e4840e9077207c2e5483984e620a241bc5f70b7920d60008433056211ec419c5a30bee1762418c1a103b520be20f852e905b109c21484ce9057107c21084ce8bcf159c2f348298342071240ac4bb1029209e2c482a0904b04ec13b81be90470c3c1eb482183c616660d0827704c9162640f859889ab17d42c444d389a6109426a460d813a1832057c0af001e02c22cec2a10ad315a42ce45938ad2164a305c5e90c151796068801489c7138c2a185e5103f17f42fd481d821a0a04152811f1037165c40cc6070af918361ff810d09760a342a3811f0b0718342e885828c0b181c302481784ee070240ac28307fa151c15288138c0a181c2cb481186760aa61f8840e854f0aa412382a6882704341fa82810239104620983bb0821) (ReplayFast.packedGroup 6 0x10aa48ec04f10ad246e0a381c29233004c08344fb89f610aa48bc04502cd245615a831a83eb07d41324913880e0a7c09c491181d20462487c4cd085524360d28888904f09f4413490b87f6047a484c281023d241e13d8095038924162658888836709ac1d081b30c060934481c5690549240614b826491ff03bc1fd811c91fb0f4418d48fb84ee03a404a811890bf127c42f41438286067247cc10f063d071e0fb81c691ef04ec0ce48f584ee051c46cc1a10381233626184c70855230622a88d8854309ac15048af87e2230244bc037119916062188580911f100444b45b382f6223a0e6c03703991516200854487c70a1c2d9410b807e042a1cac3e3115d0dbe00f836e84eb0e6c13a41f9807a0e520a6c445029903760fc80dc805b111c0164877805e21da3e2c02f0f8922864508073102123ce1ee833f081d039e073811891e315a41804545851a1512477c1530f7d16ce1fc85b2842f100440c8605023a085c2a248ed84ee022441083c9023123ae1fa840f01b6172425c88190f56026408f48e9881a239e039854491230a54448489b83b6077c035889a8bff09dc2ff820690db102409b47cf853e1f3a0a6c029037a05323e9c01b08661f4a192c03706490de6219886d0fd900b6016837891cb11a426748e3882a15522c0c45108f5053e2c0814e91c30c5425b4845908a150a46fc029088a06f40a448dd88c213c424648db8802047a46cc42f02fa11e246bc477106617a246ac81b0545139e24884e68bdf13a423385ee8063005c01848d380720b02468c4910b49233e0a281be919b05e402e4307860e0ac245ec3f51179147628e805a8b0b161402d48cb85020a8a08bc389022e1f72464c4a9095e10aa221c44308820dea150c3df0541231e07a80fb002923161ac83b706f9230e0d381de9183027419e811f0afa10422bac5750ba502460488118917f0f441e683a6917b047c45dc57d081907860a981dc822304441eb41dd83c2096c0ee48b982a608c2409c8130a8922de2378168833f067c0d948b586c203622c9c28d0802151a0e7c1cf0b260cd242fc3e50a85034e27e80d284a7026442f425184aa0944129815303b6152411643a187ca0e82459c15f0f7d22c625884ab085522be13685070a81021e09d81e5040901f6043807c91430ffc14688a080fb01f400a48ad82760652455c1e3041122a60ac822a85430a842c4c5890a85229e2358168914b132414e81db0096077a451c1750fe5228625d8546913f06fc222814a913b0d641d2489b809600520c6c34303192266259808d0389225e14685450b06047a44ac4bf0a8d182e2a3860b066917fe12f81c08b67146c2a245938b2616e2185c5ff0b660c2a449c0ed0a2e08ba448c15303b1185630a80a10c1d17960128148886f01242f2410b88ba053a069c0d303dd02ce09080490166042a081c049020500c6018805c86df0dbc21b45cf8096173a447c4550ab9223601481488437013c10d816c909b00ac2248203029516fe19c86ac857b112c01782bc822301bc08840d181a207f4075405f830e2132018c03100bd030e06185be839b0734192416b831605aa445c1fd0295222617b8498910f078c117488583c60a541174883883e0522440c277105121fe046831e90fb10fc0a4487b804a070a0b5c465087e05b40b5814b1042052243cc44b029521de225814890eb17141c58117822e16b21e3c02500d10c9622a817d029d0c7e18f83c7064920d626a85a30fd6004c41a45a388ba00fc26a85a3029d173e0eb85ce8b8b00f42e2427588de09d2437c12f0c8106e60dc849510dd170620685c10b9521ce0f1820490e306a4215437986f20af2437c06d035521b6419847690d70c0c2af486985320992433c04300d1219621784e108ed218602187ba842711a4163403b8076084a42ec217071a19fa071c0e301b12156218847a8bd300742f44437886e0aca427c1e501b117462e887e088ff0f4418e447d88fe106c23e47cf880e04a2303c2f900e917f621984788bd30c142af45d18fce05ec3ef45cf88d605aa2e1c4550f9d06ce13781b28b0f01242c3459f826a213a08fc10d023d0476086811c8237043408d45758b3e15d22cac5d10b9d15ce2ca85728b6717a42d945c18bfa170a2d8c5fd0b610f0630385c10781170e2e183c09087010c06447eb807e1faa1adc53b06b5125e1ff84968a0314ec28044998a7a12621cfc04f073d00ce02780328393014c42141c3838609540e4436b803e0daa410c2951041084e0bd82128b03160423c45bb803e1574419836a872f0f042dd8396873f08a442a40c5808603141cf436b88660daa42dc01b00b9084e22a821290b3013c11487ac8f9310c43e445f3803201722e2c38b058116ee2dd85f30b89213610d81088bef0d941dc45ef8922152426745df89260f5a2eec2b5077114762ee857281b70fcc06d445788ae123c28e841d0bdd17562fb85de8167004c05941038242040a1c2c02300d10e061c083c5070916be01f85ae8193008406480688427084c0a845af8fba16bc03045c7891e129a2d7c5c70b5d16fe09085f48b47072c056445b8bee168c1d5422780721f72110c221044e099220ec5f70baa1072030c45b0b7d017e02f800100c120f600d82b2906f124426844e789ce117c26848358422041a402c1a904c91fb600d83aa8fd7)) (q (ReplayFast.packedGroup 6 0x137c3aa49f388aa11f423d84330e9e27b417082dd0eae1d542d789f189be1d4c4f7c4690eb927b629e853b089610aa4f5c43506d20c0c15749e9886610c43bb49e7867e127c42249e588be11ac0cc49e388aa11ea0a7c455029d026e1a2809b13b9278614083f506ed277e13784a11089258629c896093bb0fd41ef89bc8043062401045718036061422985710bf916de10884d50fd5117622e85b69027072c08543f985060fe4409897e80e70fd420780730a89239e1f988e68bbf110c25b853d0bbd241627788e2835306a4482489585162252475c28d11d520d60248834908b0f7c42249db84f22504499820c8bff10ec2ff40b187e602c420649d984de1502363c3f307ea0fbc36349b9813626e24a6c09b1299275e016893693ab11c4215479f90161e7c0c287fa91cf239c20749d3806e170a4e8c3f305060dda4e7c1d5054d1f7e15e82ec83eb1f7c0fa87590df627360be87409253097c0f18928922309e448840e386ba038a3f2c7fb0f3e05fc3f2497f84d625fa4a1c279128224cc4a141798f3a05e43f749cb887610fc10346c58d860ec436248e987e623a20bac7e50fe205d43cf49c984f224cc4a08208938f0fac18d40e383ca038a2f2c4450bc9247e1cf81dc917709dc48f41fb87ea22ec08e41f583f607d2434c53903c621a23f9c12101b11e6635483b10d451e5e22784788dcf1b9c3f487f3030a1e5a373c6e70f4205ec3cc46e782fa05e43fe46e58dca1b9a4e2c279138724cc132496f84d625bc4b149c184be13da4dfc3f5050226f6207857d023d26ee46a811e93730a2445e46e587621b924dbc089026d250e08c8015078a036227bc20909ee24664c18942801f003c48c42538c0a20640d0829504a5088e1118128936b013c1d2481d84d620724d9c4490a21088e13280ab844626ca005c00b001202aa27dc4fb07ad26ce06a89b189fa07ba497c27b125d039e1f4827b011e039a4d7c04f10a5266614a8998935b0e14011801101d526ae01581be935309ac2a1456788da159a191c4b3120d0ad61f382b50645269e09f8196934b111425b431187ce0f5c188838289f313e428844ff89fe0d840f749a382a60a544b849a182a60a5441841ed8a7607b4132499f9032181412947ff855a1ffa4cec13d0126070a297c4f70a5d222614c888888c7118c21547af852e1eba448c15311220774116c25f045924fe08d80ed117223bc2a4893e93332064302889304be094a49dc349127525d6232892491ff09f41514253851a094a43cc28511fd00be0178878804f00a40138204921f132c4874097933225d404b499b8bea013402082ec930b043c4c24999801e002404b440188020a3408e4217851a085a46dc28d11b5020e0d380830c0d265e21f843b0415265621484250a65264e1db8359108f0ad4423499188de14ca447c09d111d08b62a4822c931f11143ad498d82be22cc02481dc9317100c09c498984f2244407489849247077c0ed804b0be9060e0c18798905708144c18148900b20ac0a447a982ae07723d2c53d100908b60e9822c81f30d641db83e7056a0dea079c0f901e600520b6c53b124502ee0ef81d908d605b205cc0b90f4a02dc05d87a881230fac13c8090928f0e140108118905f13dc417850e853f0a7c07e894692b709e4072895a930f09a4152498593062234102489388020a3440c86051125260e1028449041122a614b88a89203078c480487190e209924bfc28305491ece02080688f5f101407e81288f2706043f944c18f261ecc0bf87ae89531304254495787a60f241be48a388be255a3efc7df0fce228c3d047df92fe05f40c187de8c1703e407985f087fb0ff43054981808201140ec497f8f2a05dc3cb496b84ee05144b5497d88ca1232406c185101925ee29d853d085525c614689708457078c1154021804201a23d2c7930f4a02f43dc47bd8f261ef43d947918df61d340c2875881731e4c3c880b90f391ef60c287bc92f3010c08045658aca12344abc461027123ee1f488fa87f70fec14683e301de255a0fbc1f704c925de1e6812892e306840ec8831013212e44b888da8bff051c2ff4975801a041a4b9c04502d925c62c18592915303e44544961853a25824b7c9030c0525b63e5886691eb12c447a496b811e06fa4b4c55712cf0a6c2648959125124461f4891092cb22dc0e48167009e0ea24b1c26b0a8122262948138895312a44444961899a132c498495f8966070a4aec5250751256e0a0820492b30a7426681db08de244a44ac3fd1129255e2c1811c91271514449811c92ab0f141e8832292a70584418494f8506253a129c59304a6236a4a8c53d034a09924a7c5f90c06167610b859c925f0254497494d8512047a4a5c81f0a8525260f28598926b02a449a49478a5208ba048c0e50121242e04d82891215251602580ac92370dfc2818540822b12c448d4111822a025408849438a1e08224a0c0df01ca005249fc25f03b524f640d82a492770ad418f47b58a0609e43da493984ee097c0fb81be926f097c12a8206926b029c00a493383ca0052498c59903ce10aa47ec3e7056a23f41bd492f87d60462496c077023124ae0aa80a903b924a60ed892503bd249e13c81e30a4121c617b82f90355148614e85390a4e14844388264924b012c0b6492383ce0992490c423083e14ca48fc265034a) (q (ReplayFast.packedGroup 6 0x143c1b282b30b42158410d8275020a1ccc1c3803d0581086e3a1817d05ce1bf2068c18502f61d04224853b05ce1c3428783b70209031e23c84d9073103163ab8415042901e61a182bf073613641c780790ef603441774079871e0e6c26c84590686000401882e704360314382870b086611dc2ec85d7107e15841b781f90dea1bdc21f807906ca031a062c39b071e086c22c83430002090c21f842d088a1d6415785d90bae20fc2b0883d03f20d9403c873b018a043c388424387360e3c10d8031069e11641a183c907a60e0c12187870e5a0dbc2d0856111a60e1c1dc42438062116421982af0bb220fc392836f0ebd086e1738031069e136422c83430ee21bfc4f484770bae158446983870bee00c41a1877113d2116426c84770bae15840fc873505ce1bfc469838709aa17642f5877709ea0d3c1e483d30a1207c410d83830771086e000843f083e086c1218745042205f43f542af89b211da063c4330002107c222821b018e1c2c3c5874b107a20cc46040c7886613d423b85d9107e054415780c70e0d0e3e3ab841b0e9e0e6c1a1838f05ce1e421c7c43309b2116419b80010a7217f42ec85d7107e158423186f305ce1bf400d88d302a2157c1c9838f07c20bd41e085c9081611f428c84ef09da1d9c3b4848f083911f61a786d688c70b9c37d84d9007215c222dc539055a10642ac40d1804a1dbc219845907920f4c092837b0f0211dc2ec85d7107e15841b781f90e56034439b443f8056222a20dc3430eb10e6e3ab83998a72238a1a1c2e5087e0d0c18e831b87a60f241bd83cf057e145c1d1874f0eae0c6c3af4343887e000446e8760863b000429d884d12ae143a18dc36907121bba113c00107aa0f2418e88df0635073618b81c4832708643a041718ede24143b941138eb200b621f8112800300043a98227039a064c016818b02e211c410c844508920d0a01ac03510b50d0e3ac834304521d6a1a1c01b064b1d7c3aa82cf08fa1d5c22d85d8845314f429c84d909b6133c3ae42278e9e0004113802c839b064c016818b02e20734114832508e208644f6842d0eb2138423c85d9107e0c1c3a7432580021d4a183c01b10d5089e22582268453263c000802d044f1d4c10cc53d0a7627520e6c193005a062c29e853b089a27b40e682190f0611142154219805a062c0c9844d13da073422880010a7a0f541e783c90ea61d843ad84450acd07360e684e10eb107360b8874f0836006c18182b1107e176423e8758816713b42674001800202cc37d414d87360532063c49d083902ce016818b0eb200b40b8853d0a76114c063844b0b4a02cc0d6c7d908fa13640c8853d0eb623843aa419189be1d72059c02d018e27b4237815b02ae14f429d844b0b4a114c2eb856111a60e1c3b0875d03f20cc439880b30e41031e063874f0ebe00e40b8853b0892216c2b7883f0a1e0d940a8414d8a7614e423782290a6d031e3a781710072031c3e441058a7614e4237852c805b00b43a040798056034201dc53b0a7200ea016c001005a1bea01dc46d073214b2016c19100f200b426a85d7007605c401887c90ebd01e601684d50bae162c41f819108aa00ec0b8853b00f205340d68307019f27b408280ce829b05340d6c0310e9e1d5c3f6875e82a310cc41e414d85921d4a03cc02d09aa175c0c88455007605c4018807913da041416c80ce820b10c43af40cf8eaa27c423c4079807600c401684d50bae1634119858b107e06440b889e900f21d3c22a8479006e006c2af805b06861d5203cc2cf0ea500b60b8803b032200b4003c455006e1d3c21980310ebe11ec219801b0bb2176c41f82330abe20f41b7805b06ca1c9401581fd01d6033c0038079021e1c52018c53b060d00b60c8803b02e214f41ea853b079e0f24225802d015a159c3b08581006102b6016853b0ea61f24018c3070ebd00b64f68455006e054410885d70ac200b43ae846908ce1d4c3b08219044e1cc43ab81050e420ca416c8754805b0c940e581cd0e4200c43aa84df005900c62ed82330bae115401b80ad016a05340188714829b158416c82c900d61d5c3a985c50b46012439840ad80b6005c00c8715021e1c92016c5db046617642ea844b006e115429e83d5079e0f2423187c5035a02b402d801700321c54392814d0eb610bc2478327094e10743a982ff0ace00b43b084f50ebd02b605a80bd0e2a01ac1938753009a02b2231c1fd0be61c9222ec56d0ac211741c38530860f07fc4d94191807606443ac4215855a14d2082c56108ba0e1c082419380021bea089c53d0a76118a085c01700321c3a063c5db0466216a062c017085e0c1a030c53d0a72239201dc0010336120c000819b087e25ea000c1930eb216cc0c7818902e213543a0874d08aa00ec398857b0bb220fc0628761042a01843f5875305aa1d5c00082cd0e9d000600080250b76044c1d5872506ca1d7c10187b6818b13543a6857b0bb220fc01d87310ac214f41ea83cf0792031c3ab80c50ea611b42b389ed05a61114224874f0eaa1d6c4f5875e818b1d3401d87310a72042c3f5845d039608441c387d70eba0cc40628720818f135429c82d507361d4c08587eb039608443eb875d06620c9c3908755018e20d22d9c18f0312064c0b885d70eb21d043a6857b93e61d8422a88550ebe14f42d9874f08fa15ec23382dd0eba) (ReplayFast.packedGroup 6 0xc43ad876111be170c38a874d017a1614056403188ea000c2258001003200c446f880f0e5e170c21f87668063000c2258001002e042c21f803c800f001c37d80310ea6000400188770936098c12b81c501e20302018c2cd000500b60bd85ae800f126c003802d006100f638c87130e3e274c38b402d866e000c4f6803d005a11a4279403d800627b42408057066e0bc2018c00700ae0cdc00189ed0062044c178845f00771d7401ac3270ea500c60038057066e000400189ed005e112c23a84e105e20864234847504c6097429c801d03b61b6436884bf0eb9007602b826304ba07d43c84007882e000c00385dd00060004017825704c20af41b98375042a082200dc26304ae0712003c49b066e000c000887707aa0f2400380950641001e1db82bc800703140168759018a007410c8449085a0004084801b005a000c02b8007066e13843a78307107e17643af80310f2208743b0845108ed00c62c082f300761d8200ec74f000e006c00180c5005a1d642708307107e1764082401b8eb6006c003800111be031c3a7401b8e9e031401687590006006c02b80c5005a001c19b82f3044e10cc2af85a7107e15cc2ec801d0062032c02f84d90f2d00c6219801d0062278c3a34031803a0314001821908921e2c2c0880f029a00d200ec0c5005a000c3ac875b02fa11140c94003800600740168752803b031400e87590df6011c01e805f00621c6c00080c8806300f402982d500be1df429d853d0f1211a421584490f160da40188007066e089c18286ea80bf14f429d844513de10aa029c53d0a761dcc3ba844508d210aa01ec74f089e001c26f843308ee176441f85e9008e000401e88df0e2900c600083c907a6255c426837a803b007437d87590e9e0b54018821908921d7c018821908920f4c1e4837b000e0c0c19b82270dd60da43ab4031800e14f429d875d08d210ac224874108aa1d7c01882d50ead00c64f5883f0bb2219200ec6fb000e0cdc11380310892137425c849b066e0f241e9874f09e61d7c18182d5003a1d5a018c025000e137425c849b066e089c000825d0a7208640a4874f09e620c418186ed097e1b7a00ec37b06d21ba2003c0c5005a1d643aa8003000e00743b6877509da018200ec0070eaa007400187530a7a14e416980790e11007606280070eaa0074217800100be00c4029878d0166136422d40b3822e1d2422a80b2822f042410e878f08a202ce1bc82cf0efd014e29e853908d2135c26781cb09b2014c4e68741006e053a02fc755059e001c3aa801d0a7a14ec02f844d0856112423a80570f22006c114832480bf11d402b8791003a017c41f85d90fb1017e29e853b0eba1d5c23487ed085611243af40078eaa0074217847509b6113c02f80c5000e1d3c37d874d0f22006c08b8479107e176c11982cf0eae0de41b588970ebe0004224884d0165045e22784db085e176423b4007818a017c37d80530e8205f4003410591821d02062c0030ea5017e00182d30ea5014e00083cf07a611c4084805300be087416382cf074d02ce10c8722803b000c3a9802d0eb214f429c801d00f311a4059401d803a01e44c7821880f31d040be82d30df5007600e874e806b00d439d401d803a10cc3ae844f08f5007600085d9107e1d6c46f8715003a157c17f801f89de032a001c0790a7a14e406880c50eb2000c11381050196034415f800104c6095c29c8117003e01dc0e282ed004a201208bc53d04c6097429c84cf09a611ac0ec41058eb20344082801f01830ca4390401f8002173c38a8741003e00040be86fb00820302082c74f09b21d64229843311ad03c6020800101810346193875c819714f44d240c7860a1c52060c0c1078d031622f84eb099d007e3a7801f00f3000c3aa401f803e0c0c182800100e71c5446f875a807b032438d401f8002000c11386488007007c1d781050836114c001801f06860afc4f4803d08f6175c2b085c50e6a0ebc00082ef004a01ca01ec41b0006007c3e98453007a0da438580790aba1cf42eb85610b8900f600f83af07a60f241bd800300021b4a001c01f075e0d0c15f82ef003e000c22483af063900161c48005022d000e00f83af06860f241e9837b00061dc43c3803d00f21ce201ec369075e0afc1e783d301da0e2c1d2869e80071d7c00f83af07a60f241bd82bf079e000c06280ed07160e9401e801f08a6031c3a2836910e9031e0bd874c818b1cc403cc025000201ce0658866807b1bbc283836906da1b8c0fe87288007007c1d783d307920dec001831b0ec1000e229801f00020e7c00185c50e61000e000846f12e608441e982bf079e007c1d7839f074a145c19b85390b5616b441f820f10c601e401e874f06d20eac001807280f300041cf873080e70e2c37883b301e20f7c039401f8eae0b9c00f841b018a01e41a18001082a10c429c855509b21e4422984790bb608cc2eb85610bb220fc29c86d50db60f7c474824f0e9e034437d401f883614e400f8433085e05c200fc0c70bb2176c41f82330436007c3af40d188a6006c41e803511a60ac41ab83f705ea0f841cb401f80022134068801f0e520b9c37f80390be5007e000884d089214ec28783650566054400f82e70de9031e063821b8f020416224831c818f114c3af80c701a30004426844908a6031403c853b01a21dac3b18727003e)))) (q (q (ReplayFast.packedGroup 6 0x856046895e84230a7413240cb84f6032a107c3f106ed082e1ef81ba828f08fc0a34209847209ac4138540840f0f7c4b141ff87be10320dec3f504de279a0c1c349122906062a384dd081d05c62648138828f054c1da414586760cf430f410188120cec2df869881cb077c46881d8817b06840a28817028e04040728291129200a444d8961030202f20a2c101012a05c408081bd041611040c0829101ca06844a484b7092205120c0c10105220684138816d01ca252447a88cd028b023c44d410181ca208414881a104e205c44a48881104a06fc24d8145030202ec04c8935030604041d7841703fe154425986af040e0fd410488bd081a091c4a585ca84130f6408c420787be0fc436086cb081a0bd419c80b30b96092c2d8881f0b820c2429f891106ce1b0a0ffc0e5104206844128291030202ec1038925084a220413881bf088a05c40ff42079102081c0674183828a1114148816b019e124422f893082030a4413881a1037e20940a280e50b32060449988210176028c1e380e5052209c40d081bf028a209441081810176166449980a3110205c4080810905e213bc0c1410181ca0a4413881a1037e05144a488251042060405d89351102111406786e712c204020c0c8810302081e24884e904e205c444081a1037e11140ffc92f096d060e20c892f06a506063d5804b019d05c60d080e504e20a44087893904c9031e06381710302060a0b8c795030a1f82080c2910c5e25c432740e584e20984000820504c6039408781be81cb04d413882610002081408785390aaa09c41308001040a039413882610002081406f827104c20004103853b020224442874143926a077a080c29104e204c41308001040e098c1ea89cb088205c40968143130200540348075032e075c080414380021e440ce86ce820309840008205040e14ec1e7853907a603a428789cb088213cc0b881ff02a6050c417810105ce0e9c3ab87990d5d07fe03487910d9d047646a811c83fb0f7414084a5037507d640d849683ab005c2be815083230fbc0c841cd8a4a147c21541cb87ea25320ddc26b0b120a92089c1a103b220a408981be836f206424b41af836e06ec13241ad90ee179418f419393ba091c422419187b61032037c49300de0bf20bfc2fd068d02ce1ef83f3016505f629d83c907a61444289844706f905de28987c106f905c6000873f0e2a06bc3ad4151867a0aa20a7c34506ed0536149898a824b097c12a8204822f1b943464113888a2342085c00d0bc5041644a8583092d014e14183f307be014a078c26b0a29032614780c881a308f41da40cf852220c2065c089037d032611e8886818f0ab43f387a102fe1ff2062c2ad033902b62e880ad02e61e4a060c28b097e027c1fe40bd826a1552059c5630a8502b63f481770ff9026e075811880f30a1c06d40738502261a030c4090ab50176000826304ae070202dc26b10bd014e1358370807f0f7c13589e0807309ec01c4035853a00d201ec1d5054500ee19c840e8073022441440378116244201ac4c903bd00c61f5808b023100be14188e8805b172c40f8394803f0a442bb401d8532224200dc40307ad0066144809a802f027446d4007892212540ef400584de12841ef8542800720240c087f88003001c3aa8003000a0b24000400580060c5400f4001803600b400c80170002000c017801d109a27b443b826304ae00140e682bc800b07c41b2864d030a05ec37a87010df20014237870c805b000c16d875880370b74001401980020074001802f03fe1d3200bc4190002000c43b85390036005c1a88554802f000400e884d002e1cac001802f03fe1d944f6844d05ba0b6c16487030ef61de400c81850072017411985db06a6136423c842f09de1df200ec001000621dc00b801d089610fc1e483d306fe0af400dc317062a006a00ec00305b60b7400087910c99005e00182d90eaa001e001844b002e14f429d85a50eba000c00382cd0069005e0018007059a00ec001800705c21d5c001844b000e0b344f68467002e000400e80370e4a10fc016401d8006001c16689ed08ce005c000802f03e200c400e40378006001c166801706da1d7c018c125005b1d4c3a68741005a1d8200ec75f08621d4c3a08761007e13d43ee85fb0a11005e003800305c61d62003c01700a6005c3a98003089608643a0800313da11a40c88001005e1bec225821908ea007403083cf079214f41ea8567007a07fc00b8007066e113401b803100b608cc2ed80ce807b1bec00b800313da00f42388752807b005c01e805382261d4a01ec0170ea6000c4f6844b0a7a0f541e783c90ace11a40c8874d0e8200dc2e18760802f0afc19b800313da00f423282f100e6018401c800313da00f429e853b089616942328007089a0004029879100f20c9c3c488df0e3a06b400b851c80f30c9c3c240738a7a000c29d844b007a1694193870880a7105c10a403d8df6018401c803d09b2001c00189ed000200bc29c875b0e82237c38a801700a61d640c8801d00b615b426a881309a5017e2048554807b000c4f6803d0eb2014e22f80d0807b00f437d8475057e000c4f68473000e0004017853900720074029805f00c2016c00b807280c3001c00080bd00e5017e2b685b708b9014e1938748807b1bec3a08001000600bc23a801d007227b423382bf000e) (q (ReplayFast.packedGroup 6 0xd2417382d300ca019c042812d125e0d8442883ca8013002409e83668137005c1278349076a01ac204809b059e0b942aa822302b9026e204806b002e093c1da8095069209cc2aa8403013604ec1d988f7043a098c1af850e813724bc20182ab04e600441b38857027a04fc0cd809b04520b441d14223825a24bc3e588510f6e013c45641a584be069411785230855005e0358017044503d620280f4844710241a9824e81eb03d42f8822286cf0d9c062430d846208bc0f481590109057620182ab04e603140cd88f7027e215c114815d06190f662aa838b07b10fde07b80b880ab0b1402a43e1813a18ca1edc7df01890f662018529075a032404d42eb857a0baa00bc3df0aa204b40a885c91032005a1e9c2c502b20152111c22307320e8a127c33d00d604b4320809d0f7103de040810f01ee093a1e5c3a50793100c2aa43bd812a02e21ddc7510751005e35b80170c810e4e2018857039226d2186c393075905e60bc87f880971fec405817b0fe10106025804103350abe0d08273113e20e2145c6450516193a131c1bf0386098c18682ae876b0ab40354007852206841398839073e001c25b43b3827624dc412439783921eb41d442fb834a005417d8396875719140b6862e873f071422281be8737050c1b8439987a613fc1324397802a020403a439386be13fc4a8842a844b03dc2f88224871f121c4d3438d81420b5210cc219102105ae0ee816b09e50e2e07f80f701090e260d284a88453152411481cc86670fc417a833906650c4e201831281831b2c06086bc841f09ac1074319868205b2157c31907ad021615780850029084629c81a104210e0e27886e686fb026416a406b80d618821bcc1c5038600ac2f842d587ea26f214fc1a5038901ae2048137053e01ac34883df139e054214fc69107be0184204813701be054407ec5d30ad20c04335406b811e0b5411b840304f610242ad83790d06222429487af01fa0a7c118825f00d607121bcc4ab09620734274891286eb0a0c2e4859d0ba50dce19c861c838f097c0e3423583c608d21b8c4b5095a10aa157c2af00290dbe25a82b712a90db6295847286d722fc24c41f7800207da04dc3c506c2026a014c29b00510da620880bf8aea02fa1b3c48302de0652186c30d01710abe2f88606811f10242ab40818102023a10bc6050a8a081c4d482af09ea10d410b845686cb09ac4e8435d914e22dc0a641998c560cfc31641578a0e1a8a075c15703310046008800901d50d6e186835281ab03540ec408f811e0052163c35d058d0d5e4a789a886a3088427e899083d70f7c207883b074105b61fa856b0395041e140826b054a041c2cb41438a7607aa049c29b096609dc0d088f5110205b402e8093119a25240a1434f8966025449d4347896624ea1a1c3df06020cd62cd859502a107960d0829b0a72101c0b884c912b2099441884fd044214ca06fc1a104f60a6c47a816d12d623340ef814301be25240f283d30fe50ca6425892c854709bc151432784da279a192c33d0181092e2e3824b0a110b6e16d8540863b0f7c18e840e8647054c00e8099127d0c8613a831d8b92041e40c801681ab0354083431587be0c52083c04f020d0c6e19d89de862f0a2419d80a113b90c561d0883b00750b1e0708846830306044bf40718afe18242a284010a2e03b4064404d88da0b1c038804d0f9d0c4e2948170861310144638128860f0fa41ac83b706fd0c160b8855a86070d8407a80df109d0bfe018813685e70bdc21542ed81fe08c216ec38d0a890b6e2818543093623f2157c26b11950a5e202889c833b09c42d44165821e26ac075406d827e121c0ce4029926a04a2013c12f04f204b4157812f05da1abc01382dd122209e409680e907d200a4281806d07be09d42e5881f13b2195a036c27907d203a448882dd0052078c285850d00da098c097812d052e023c30588bb01c600540b282350a4e155a0d5c91101d209e44c481b5040900a6036829703c6083401481b510ee03cc16d838301c610841e58015035602a409442ed804e04ac096861a804f04ac13c812f01d2078c31086af05c60a9c4bf8301046e1adc3358983004e249c44242e38b36165413a402785ba24440f182791312009c04080f285bb244407481e304f208fc4ad82050002240403682dd01e6038a16ec1e3047e256c454801485b7078c455820d047e223216cc5910c99030614583bd01810b5633b82390d2105ce0b987ee80d7075c035894485170a2c19e84bf01b50b2615680bc858309a44e841818b3616542cb860505060fcc1ef818104150ace28d802e8533127c14c42b18a020d6c1e283d106420af2157c8690aad0aa613389d083eb07d418042a389420a8a0e7c33b097a02840e789be85470cec1ef84e285330f940dd427587be0542130c3ff013a207212ec34513bd096613b886884af04fc46c4225844a087c132424f83d222d2125c5e10bd900360068009020d07e60fc87db06dd000e00187e2849309ac49e422d853208b20c1c3e7030506be00081ae804301140104247813202e20b5c00102d5090e011886682e30a740b840d1851e0342119c43b0f8501be189806e845312b4486409784f22612007c00f012d089e12c8928843b10e42ff421b83420c8a0e7c27f07760ef419a81cf0b720924481403d807a103210cc1b70b91) (ReplayFast.packedGroup 6 0x2c343863907ba005e144838c802707ac1d084a5077e0c2a005c00b0cca005c13f83df041d002e009802100161942010c021002d008e252820a80430f741f8803b11e2174a00fc27f130d005e34383f103d6195c009c12b00d500461ef836480170fc40f5400380061882004c79b016e1e9a003c4030a920eb2001c00303421024003800b0012241a005c06b0006068413982910022050c15680bd025a005c005801303ae054c49182ae802701ac0018011034209cc1488143002e004c09680cf09d213b427588cd10720704225899a802f0a4413987ab003e044c0af80f6802301ac00180070522068413982ad017a026c00887ab019e248c04c800b073a161c41c81bf055e06bc0c581891362004c277801707520edc1ed4017857e005c19086b6802f0f7c0a885c90b6a0ccc3604013800e017a008c09b000601ac15680bd000e068413984090022004c005839d03de108c41684e909d620e40e085f50082052a009c40900d6000c003833d055a0a440d08273003e155427484ed098613ac41c81c100421fe4404806d0c9a06840aa8257010207b42d240118022131c2aa40118522068413987a504ca133c274805c800f01ac0018403000e004444484cd05220684139814306e2241a008c00700d614e40018291034209cc15680bd042224bc06e857901f20592003c06b0806000c14881a104e6084400388890a52050c0f4890f073e0ab4040815f05d9001e0358273000608442a884030a720a440d082ad017a0e6404d8007073a07bc4d884230852053425b81111071001e3d58111000d00262598554800701ac009806b0022000c2a8806705560ab40048017066e011a00bc4ef080a1ebc09480fb018a059c1c140118812000c004835300220d644c980f907ce213400b8555003714e400d401786a60d6c18781c2802310242aa800308120d4c033806b055a002413984030136025449780110a522224011846b08be08c412186e68023100c15582ad00220d7402182e705a6005a021c0430806005c4b282d10dcd00464288243123a004405c86e680af0a1416a404385ca1b9a00bc3a9074a0dbc1144003802e000a012c2c308c20ea2001c33d001201ac1568003004a0aac0218551008f0f7c03280c0808710143d7812901fe03ec0b38178804b01ac0438002804720dc0214003828a102403380d300d60aac156800904e603fc01183eb125e02544a382430792011c00183a900ae145c320888f0d6d000e1db82e105d226b418f80250005015e1d483a504520f4415b84b5138d008e204800900d6034c033802300ee015c1ef80bf02a1008e15682ab00461552012c939035d008e07f8273004a008c1748003078e011440487f902f61fba011c40300460b5c45183a5113a12341e2821d135a0462011c003078e011c01182ea804b100c433896d018a009444484e7000503fe20287af0252245c43380250fc605cc3fc40d380d60ab4004806708120cf43fc817900da2024232897d02d21084268855508062222033c06b00120cf40968066818b210c43d88668173228c10e848c815f0af44eb409b825a01aa032c1d500c9021e2a8800907be0a2a042c549075101b60c2879c80cf0f7c1d540658d9605b437040098012005e0358013825a02ba004c0170012004c1db806500ce0b1c04240138012005c03582ab04e6004c036806500ce122c07b83e90232212c070837903460bec27484b1028606fc215818905860db2036c0130012005c1ac806b04e60edc032806701ee0fa408c80e106f20bec22184b68027002400b806b076a01b41db82ab04e60194245801307860f341e78405010e0e5c1c781970276026c08780b881370464183808109f222d2043c06700ca25e44288853010e04644628265057206d40698196802715441ac8013074e22741f4809a80270aac032827307d204b44bc885110a6004c0438307118a25440be817e8173212c0d18074813711b4166852f06f501b6004801700d60ed420483b70aaa01b413982ab0aaa100c0118359072614e404d810f06b20e8c139835907d20c1c040808702ed026e16b82cd032e04ec09f81b5021e099427c838080db100c011827306b20fa408c80e10bbe0de2021c29f09a1008e02180471139002603582ab076a1024004802302ba12cc036899d07160c3429581a5120d008e004840900d60ed400b802306920ef4004402386b20aac1398095076e03e405c855508060e4c131819b02760b4411983a28013005c03582ab076a09cc2048009004601b41db848b018a066c000813d02b6056411283f709de13b40d2814304420dac215402386a602e401183d301ed008e07f80f68013005c03582ab076a09cc20483b70012026c2a8806d091603140cd88f700020724178833701a622741d4829707da145c0b783df081e1724302802282df03d41ef816c81eb0c9432140d383920d6442c804f074605bc07a83c3084e2144288837e81370aac139835301720edc1ac85550a72100c1c9819b032a122409d81b504ca13e404d889d0faa0b2c069838081370d6408780ab07020b2c1d140238c661514336401780d609cc204824f002e026c1118095125e008c1a482d307b1088e04d8017049e01ac15583b508120d240aec55508062224294815d07160c320aec13d133a279441b409b802e093c03584090136))) (q (ReplayFast.packedGroup 6 0x48413c8091128204b449a893301b214d41e889c50306074402682350692155c29084af09e610f44e3404d8026035414d80a9014e0244204812d02f609e449989350242250406c8363024e019c1c383b90126021c06b855702e2013449085331082228c106818f06920bc206bc0911266250413c891881ab004c0338387081205ec019c12d006601be3e78556806704b429a808301220fac13c829b024603cc06a817f030607740278941002a046406b83d700de13cc0b580330409060e264855682ff020c04883eb04f213b40ee804f1282005408c80d7104505f635989e70d3505ee204812d0ab505a612f81e7121e076a0b3c5390aa9056e4e5856481ab097c06a41398ffe20343d140c7834209dc4674087848a20aa033c0130d52002c14d8303012224d40418308804718fc03686308027008c009866b02b6021c063813100be08f40f1828f0c82059c2e4813900ce0f7c31083190d35059e40c88931216188a063c0230aa2031a04fc09f0c29031e0438023002619ac0ad80c682771acc479869a818f04c4063411781821a62063c17b047a09c4063886901d201ac439813b0c8217242e58819103e242c0b4861e818f04e42e488190c82242c3104087804604c40ad866b002605f406385c9010e059a063c8190c0a045c063864282fb05f4098802282fb008c2a880130cd6056c3208117103217240bdc14502cf0fbc1ef840e82730fbc1c3879903fd045e43c81cb0c31019e47d823d03c60a3c138891101d2059c439800100ce06e40c1402382b619ac0098691022e10240b780fb0d36008c32f41178c820e1c08ac79901e103d633d83fb0d25028613c82fe806f1024347865713be0d1419f83df000a186c3438601006e165408b840c806302341a340138d5200c400981310cd60f7c14480a105aa021e19e8620802700c4335815b002604c4335815b0aa203d430740138262000c31880130d9100c6043866b02b600c431e801787ba005a018c08700621a52043c00b00631aa420485570cd605f4043869102f600c402e408782b61902018c4030a7209e4018808b069a0e242598899042a21fc08a8087039a096c10182b11176131409c417d82b619ac3208691039e1aca0bdc289036e165c4c3865e82ef0cf419d8624805f0a0413583f507be07fc059802f0162172c1ba84a3103e115c282820682e701b4328416f806e04da078c3df01e1013602682131225056e096815b0d2105a6002861282cf0f54438416587c619ea0afc657000a1a3a0aec3b10d49056e095866b068618820acc3af103e0b6a0aac51b11cd014e14183df00a600441d8834104d60fbc152896f0416165c302843507f2151c28c824a82a309ac1ef833511fd051e18f854d05760bca09fc8010fea1f343e387f703f2200a068c23d03c6272c246897d08c20342083c25f03ce039204fc09f07c1018608386af0aa60182083c6af00c21a44099813f10de041c310412982521a4a09fc54f0d6d04a6082866280c31abc09a855b02521a4409980610c3a09840a3413d84f60842030c6b304d6217c3018569060204f40308151027e04bc319415182a206cc0978630827f04f409f8151825e183a09fc1a104d6217c3018569031a0a9c25c89a104b20b62030c12f00c218da09ec281053104a609486b10d261a7435a8299050204bc3214129827e04a409e868d0b3e183430d413d827a04fa0a3c12f0c7504a609481330d1904a609f812902661a5a09fc6ad0266187c09f812f0c7d04fe083868e827b09ac40a4129893e0f9414181ba823b09b44224113867e2782088c23f0455042e4c6894081f726dc488407d85260c8a01ac539053a25240d08277006a2294051807d119e270a00bc339002d03360f1823f12b603cc47740c981920344085804f0f7620aa063c3e30d7d018e03180cc8017002c34d40c5834e09541f48119018a0294425407b8626156a005c00b00f6002c00183f1018d002e095800a80c309f414c400b8c82002c03083dd017a0fd420785cb103e000c06080db93be197a030c00b02620182005c3f50016000c07d400b81b60fd40058339018f07ac32f400b8016100c0b885250a3e031a07fc2371332195206dc6b701fe0f7419c8387051a0fd420785c90ba615a42e5881f01b6085c34840ff8262000c1fa80fb8cbe01ec0f540f9898e1ea207bc2950b51037613d8089105212dc13d81a101120e7a069c29504f606840448829073e050c45888cd12a5032e14a827b0342022401c8143073e0392063c8b10071031614a81dd1186057c425403f91da026c0654013897a0a8a005c0130cca0f7c0628013001600fc30e816d025a18ea009c0c5002601ee1a083728027031c069807b07ba004a069c0c7018a034c00540c7818e03140018650818f002c06280c7033e031c00183dd02da04b431840c7818e034e0f583f5025a183a063c0030c250316098800a81870e8431840c18742197205fc4970cd502f619f83410c3d010e1a2804281730ab406340b7867a066204dc20103ed021e13b81c681030ec40c8406d87e20c6a035c25f0355019e147819c80cb087c4d7405d80061aa2024c295028d011e02480c280870fd40c9404185020472005c00b0d3500fe19e861c80170ce4005403b8742195a010c49f1351002e005803f0041002e0058640804709fc01140218cc6) (q (ReplayFast.packedGroup 6 0x21742a28006804f002c31e86390d8a009a00ac005002600940d08037002a022406e813d104a10942658226806f102400e8558804f190c1598636804b00342048137003b00141648012802b14e414e894904ee084413b81a1011a009406381c5073e007400a4005800a009a017c03b0d0d009e1f8865f062a1a6a010c00b07e21a5418a865a800f05743554005801a1024010816f000a15440028021000e0ebc00686410cbe1adc1ef826f004e1aa41a482db07f6207c0388682804f0f7c006864107ce0d64017881f004d00be1fa86090afe172c2c988db0656103a013c0e912350086003800500261e641a480210992100c02c851f0a4a23240d484f3090a0732010c02f07be0034320801308121adc01080250142022c4a080a5004d00be00283df001a19042a886b702620082003c409005e00340b780050aa21024017800d02de0114017800707be08f40f1801307ea10342e485cb1332207c33087b513b1001e0038131006e22bc3114045801a1902017c00d005e190402281150d21011600680050aa20f7c32086c7021a1adc14680b111d207ec45e832f0b820e44354402f800a003401785510c8203c4348402f870e003432086b7008a1a44351802f0cbd011600686410d6e04c401bc28d115e1882010c1d50c41001e1468006803703d43454005801a001400583df00920fbc02285cb0ba6207c2b4804b003600dc08b80730042196200dc005001a012402285cb103e172440c804b10f201340f18013052a0fbc11e88930036011c34e81310179006e002800d009201142e5881f0b9220640258879009a08f413c81e307de002c009840910d201f40d3806b01a2006c1dc84f7015e2504459886100a20bba026c67d07421952025c0c30c750126005863d0d2a1a9c0de865a808b0fbc09d403385020a1433d40278696018a012c1a701460be403f8074803b0294083401b83c609c406440058812156c0988004800f0a143424005800a102400680e91222004c09b81670aaa001c354800987de188432f825d0d65001e1f383590806006c18882f70a1a142c0e6890f0299001602f80130812003409b82ad04e2024400280070c820fd432f8621067a02744ef83df00ae1a02003c29d03c600744348153009204440d3843709ed0016204800d012204dc13882ad00be004c00380050c4219343cc8641075e102409b82ad04e2001c19e809d0012161c3d9802502122574492402588060a743738179004a056c16881e70776089a004c29d004e1ee44b6808705a602140ee400783c621a441581a7045a042a002c00708120034048805f026e0ab400286a9001200cc3d9879f10fa02ea019c00d00be102409b82ad000e00143548009012200cc022879f10fa1f92019c00d00be102409b82ad000e0014354800904e2004c14e81dd03b2152c12f815b009500261f783df081a17242e58819103e019443c8646800b10240068091026e0ab41388013053a100c00280090f661e7c451887d124a05d2004c09101060024201829d0212013c022804d07521e7c0b18549044e056a004c403053a07740ec854904be20ac0ad89410f3e0b144b683a8800f017c009829d0812003409b82ad0772100c0048091000a001c3d986e7006602e2004c0670ac9001e02f8409001a04dc15683b9000a024402a804500d200241fa810d04e2013c084802707be001a034c97d00cf0b9416f8997087223e2003c2ad00ce0cc41968139000e0d542e040678fee1e6c0c2880680131024006809100be0ee402a8045026e00140bb862700260a7404882ad001a09c4027804d02c60024013c7bd10fa1302004c2ad001225f41728997021e091a004c00d04e20244156804f0212004c05c8149088a112c2248423004e1d441138139012e0cc40044027882217342f3840300260a740068059075a12e40e98955013601dc09f8369030a139431f4005801a009c20885c90b96206440f806507ea184404e811f050a1a0400286cc80ab102400680130106100c04883eb026e0ab4138829d03ba07642a4825f012e20ac0ad8941058a01a401384110b92172c40c881f00ca184403380ed00aa0eb417382e108fd01a637380ad05ce06b2033c3f5013a046a032c6bb000a1ae2027c04f00ca214441540478cc207ac34e403391062492013c33b067a18a2007c1650d25003600681e302f600cc0338387002610240958279004e04b43cc853501ee003c09081d1008e1efc20882370ba615a41538690801f09e429a80f7034e03340348556801b00cc0bd8067070e004c14d8409001a024c06f812d07d224440958535001e01bc05381270f621f440a0855702e2265449082fd09f6228c0754093801a05ec0098409025a09140358968801b05ec0198067070e004c204812d0a6a024c06f82790256003405380a9024e04844a0855702e2248442080d5041a05043d8894281ab0a6c12f835102d100361c3829b01f2023c20384c902e21f3c49581dd118616f400689c9030e276a049c12d02f6004c12282790126029c05481271282023c0b889c112cd02ee4ba8174812705ec009808f00d3101c2648171123e1f3a026c0bb04be069c04b8942808f0cf41b94045808a01a2019c04d02f6004c0338387081202444888033126a011c0714087808a0f1c05d83850249013600980d50152029c204817b0536) (ReplayFast.packedGroup 6 0xc002864104c20002002c0050d21000631081330001001609a8000800704bc000c6af002a005c00280130002000c1ef80070ce2002410d8653067a0b02004c013000a000c00386710002136400b800b0ce61aa40d98052800f001400183df0026005c09681d50c69000e009801700060f7c19e82a88007004c00b8691025a0cf401a86408003004c00b800100060024017823902a1000e00b80b5001e0514003801700260fcc0068002801f001c000801307e6005c1a283df04ba195425d8078800f00040098005002e02d402e800f068a001c33783df050e0552007c017016a017400080130d1e1a041fd801c800f005c05a805d00260fcc00a8007068a004404a83df04da2114207849b0b9220e4302800e80230fcc01b840f0b9218141f183270cf9002600280208003005c05a8145000200440094001802e02d40a2801700260fcc00080030012003601a801c8013005c00983f30002000c096860d0045000e006868e800300240028017016a00540018001003619c2000c29504f606840a1892f012a20e400c81bf073e0584000802b01ca052c0678579020609042f788b8803700244978095002e02d402e8015052a004c1f9840900361a3c09b80e701c209b41a28935108a020c24d80f312ee0ad2004c01307e6001400b80b5006e00fc20785cb103e00241548024801300dc00983f3002e02d401f840f0b96207c004811702be002401b801307e6005c05a803f081e172c40f860d004d002600b80b5007e00dc0098005002a002433888eb003d002600a81a1006e004c1f98017016a00fc20785c9052a00244cf812d0c7e0c9c31d400980121a3a013c12d0095009633a805b0ce5007e0968634803b04b431f401b800a013433840178c4204c400b4015802a04b400bc007011d0056320866b020a004e35b8007800a001c33b400d84ba195a004c3270d0d001e1ef801700121024003812b0026190400686a9002a1a8c0ab8395041217e4341881900f602fa00ac015025619040048409003619ac10d855a803700540e780310d65003600b8007002604ac1ef864105020fd4136801b001a1a0c12489090132032c00e866a802700243484007802e09ec13683df03e20024001805d0c420fbc01686910d46004c003869b02fa0d040f280fd081d001e20380e700121a44204892f01c2007c3358007027a02ac014401f84fe053c1a786b2802f002420483df004a005404586910cbe007c03686b3069a005c354840300f605c4341851f0a4a0824464814702ad007e348866b003e165c40c812b092e1902012c26d07be07c400480130d22188432f81b30d360fac012866b07e20cf413a806d06ee172c2e986b3049a09f42c7881f0ad2132434183950a820a9c351823705b207cc0f0892b036209440538328804b002434882e3003d004e4368009826204b401285510012009c00981a10c2e19d431a809d0086126c24f89070ce5009e0968026801304b4004805d07de00cc2a8826d02f90026019800b00121aa2019c0130aa2009c04a83f11072051424d811c804f15443598027068a036c1fa8022804f01b430940098aa2002200cc1a104e60e6c41c4013825a19ac013813100061aa40098551006600e400c86408073154409880030d5200cc18b860e80670f7c33a861f04da02d433a863f005a05b40e589b90d420cdc01f81590afd009e09685510046009c14483df0262051404f82d4804f05cc334401d8c820864359401b8262005e00286770d2204ac047800507de0054133808b002e19ac14e84c9005a1a8c3208281001a1a0c06281df03b602640a982d91375005e09581f50c8100560988691002e0014339804f07ea09ac4f380150ce9005e01b804f04ce005c01d89e0802f1a6c00ac015002e132402783f50036197c02481ea803700dc00a8017053a013c140884900920df200bc69b009e005c3354015809e001401380150d3a1a4c33c83dd04ce006c08986b48037013c34e801b03fa198200dc04f07ea002c35580050cf2099c00680d30d09005602780150d0e0f7400d88a10d1d006e00280150ce20104343804f04da007400a804f00820fec33d80d3004d005634d800500360054010c1810ce9005600d8037004e013c1fa8267007a00cc0108181018200542fc403387f600be0c086808043099c02783f51346094c2cb85c9119623cc11d864a803700dc013801b0042013c00580d3007219fc24d80448037013c19c802e802b0fec00d8033002a03fa017c3dd051a0fd40868056804f013c02a804f004e04a200ec657003a00ba013c04f00a2013c0138105006e013c005866707ea04340238057881e239c17a85c9078220641c8841280ab1a7400b866c80a30414332403d80161a9c193803c809f04ac320404d805a1a22024c3390d35011e19c8664808b09ac1ab404180161a2a01fc0b700c100f600586948077040403040278502009a01bc3df00c100d61fa831c80670fcc019402d805a0202019c2830079009e14682890db9007625285f90166006e40c860505ba1002006c239001900561348514801b03bc0204007880e0c12002c005002600940038295034200fa003c025000a09dc00981a1001a102400e8015113200d400583df0d8e03ec01c849b004e00cc00d82a104d6150c2fc8601103218142ca8413081a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15418 : (runProg 6 (evenMask 217) (s15418,get4 s15418 0) p15418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h100 h103 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have u62 := (R (R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124) u126 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s15418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7640 u24 24) u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1350,(R u45 Z2398 45),Z3878⟩,⟨(R u78 Z281 78),(R u29 Z1556 29),(R u100 Z2660 100),(R (R Z4998 u12 12) u76 76)⟩,⟨(R Z559 u76 76),Z1931,Z2942,Z5996⟩,⟨Z1004,Z2186,Z3464,Z6644⟩⟩,⟨⟨(R u65 Z62 65),Z1401,(R u113 Z2507 113),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u39 Z320 39),(R (R Z1628 u24 24) u64 64),(R u62 Z2749 62),(R (R Z5038 u12 12) u76 76)⟩,⟨(R u80 Z755 80),Z1974,Z3038,(R (R Z6124 u24 24) u88 88)⟩,⟨(R u93 Z1070 93),Z2235,Z3632,(R (R Z6823 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z115 65),Z1444,(R u113 Z2553 113),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z380,(R (R Z1789 u33 33) u36 36),Z2815,(R (R Z5282 u60 60) u124 124)⟩,⟨Z923,Z2045,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6404 u24 24) u88 88)⟩,⟨(R Z1143 u88 88),(R (R u45 Z2312 45) u61 61),Z3733,(R (R Z7116 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R u93 Z1495 93),(R u113 Z2603 113),(R (R Z4965 u12 12) u76 76)⟩,⟨(R u78 Z492 78),(R u100 Z1859 100),Z2852,(R (R Z5585 u60 60) u124 124)⟩,⟨Z980,(R u109 Z2122 109),Z3324,(R (R Z6488 u24 24) u88 88)⟩,⟨(R Z1199 u88 88),(R u45 Z2334 45),Z3813,(R (R Z7501 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7661 u24 24) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1356,Z2435,Z3882⟩,⟨(R u78 Z287 78),(R u29 Z1567 29),(R u100 Z2670 100),(R (R Z5005 u12 12) u76 76)⟩,⟨(R Z563 u76 76),Z1945,(R Z2970 u60 60),Z6016⟩,⟨Z1018,Z2197,Z3498,Z6676⟩⟩,⟨⟨(R u65 Z67 65),Z1406,(R u113 Z2515 113),Z4795⟩,⟨Z343,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2763,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R Z776 u77 77),(R u39 Z1984 39),Z3044,Z6196⟩,⟨(R u93 Z1083 93),Z2239,Z3642,(R (R Z6974 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R u29 Z1470 29),(R u113 Z2557 113),(R (R Z4943 u12 12) u76 76)⟩,⟨(R u80 Z390 80),(R u100 Z1845 100),Z2822,(R (R Z5307 u60 60) u124 124)⟩,⟨(R Z932 u81 81),(R u100 Z2068 100),(R u128 Z3242 128),Z6436⟩,⟨(R Z1147 u88 88),(R u109 Z2316 109),Z3758,(R (R Z7308 u24 24) u88 88)⟩⟩,⟨⟨(R Z188 u76 76),(R u29 Z1502 29),(R u113 Z2613 113),(R (R Z4975 u12 12) u76 76)⟩,⟨(R u78 Z504 78),(R u100 Z1864 100),(R u128 Z2868 128),Z5798⟩,⟨(R Z984 u81 81),Z2150,Z3339,Z6520⟩,⟨(R u93 Z1292 93),(R u109 (R u78 Z2362 78) 109),Z3830,(R (R Z7567 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1360,(R (R Z2460 u16 16) u64 64),(R (R Z4735 u12 12) u76 76)⟩,⟨(R u78 Z291 78),(R u93 Z1581 93),(R u113 Z2708 113),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u80 (R u78 Z709 78) 80),Z1957,(R (R Z2994 u124 124) u126 126),Z6040⟩,⟨Z1030,Z2205,Z3531,(R (R Z6719 u24 24) u88 88)⟩⟩,⟨⟨Z88,Z1410,(R u49 Z2524 49),(R (R Z4922 u12 12) u76 76)⟩,⟨(R Z351 u103 103),(R (R Z1735 u33 33) u36 36),Z2773,(R (R Z5050 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z817 78) 80),(R u39 Z1996 39),(R Z3048 u124 124),(R (R Z6248 u24 24) u88 88)⟩,⟨(R Z1116 u24 24),Z2243,Z3672,(R (R Z7095 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1484 93),(R u49 Z2577 49),(R (R Z4952 u12 12) u76 76)⟩,⟨(R u65 Z434 65),(R u100 Z1850 100),(R Z2836 u103 103),Z5336⟩,⟨(R Z960 u17 17),(R u100 Z2075 100),(R u128 Z3299 128),(R (R Z6457 u24 24) u88 88)⟩,⟨Z1186,(R u109 Z2322 109),Z3763,(R (R Z7334 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z232 65),(R u93 Z1527 93),(R u113 Z2617 113),(R (R Z4980 u12 12) u76 76)⟩,⟨Z538,(R u100 Z1869 100),(R u128 Z2883 128),Z5842⟩,⟨Z989,Z2170,Z3357,Z6548⟩,⟨Z1307,(R u45 (R u39 Z2384 39) 45),Z3854,(R (R Z7571 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1380,(R u128 (R u80 Z2481 80) 128),(R (R Z4739 u12 12) u76 76)⟩,⟨Z300,(R u93 Z1592 93),Z2731,(R (R Z5025 u12 12) u76 76)⟩,⟨(R u78 (R Z722 u77 77) 78),Z1964,Z3011,Z6080⟩,⟨(R Z1038 u88 88),Z2223,Z3615,(R (R Z6818 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z92 1),Z1414,(R u113 Z2549 113),(R (R Z4926 u12 12) u76 76)⟩,⟨Z357,(R u100 Z1752 100),Z2787,Z5193⟩,⟨(R Z906 u17 17),(R u39 Z2032 39),(R u109 (R u93 Z3147 93) 109),Z6272⟩,⟨Z1131,(R (R Z2291 u76 76) u124 124),Z3688,(R (R Z7110 u24 24) u88 88)⟩⟩,⟨⟨Z147,(R u93 Z1489 93),(R u49 Z2589 49),(R (R Z4957 u12 12) u76 76)⟩,⟨(R Z455 u77 77),(R u100 Z1855 100),Z2840,Z5414⟩,⟨Z970,(R u109 Z2110 109),(R u128 (R Z3314 u126 126) 128),(R (R Z6472 u24 24) u88 88)⟩,⟨(R Z1195 u88 88),Z2329,Z3794,(R (R Z7338 u24 24) u88 88)⟩⟩,⟨⟨Z251,(R u93 (R u78 Z1532 78) 93),(R Z2651 u36 36),(R (R Z4990 u12 12) u76 76)⟩,⟨Z555,(R u109 Z1906 109),(R u113 Z2928 113),Z5980⟩,⟨Z997,Z2182,Z3417,Z6576⟩,⟨Z1343,(R u45 Z2394 45),Z3873,(R (R Z7635 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7641 u24 24) u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1353,(R u109 Z2420 109),Z3879⟩,⟨(R u78 Z282 78),(R u29 Z1557 29),(R u100 Z2664 100),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R Z560 u76 76),Z1936,Z2946,Z6004⟩,⟨Z1005,Z2187,Z3465,Z6656⟩⟩,⟨⟨(R u65 Z63 65),Z1402,(R u113 Z2508 113),(R (R Z4750 u12 12) u76 76)⟩,⟨Z329,(R (R Z1629 u16 16) u64 64),(R u62 Z2752 62),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u80 Z757 80),Z1975,Z3041,Z6184⟩,⟨(R u93 Z1076 93),Z2236,Z3633,(R (R Z6825 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1463 u76 76) u124 124),(R u113 Z2554 113),(R (R Z4936 u12 12) u76 76)⟩,⟨(R u80 Z381 80),(R u100 Z1799 100),Z2817,(R (R Z5295 u60 60) u124 124)⟩,⟨Z924,Z2046,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6408⟩,⟨(R Z1144 u88 88),(R u109 Z2313 109),Z3735,(R (R Z7176 u24 24) u88 88)⟩⟩,⟨⟨(R u100 Z174 100),(R u93 Z1497 93),(R u113 Z2604 113),(R (R Z4968 u12 12) u76 76)⟩,⟨Z495,(R u100 Z1860 100),(R (R Z2864 u24 24) u64 64),(R (R Z5640 u60 60) u124 124)⟩,⟨Z981,(R u109 Z2128 109),Z3328,Z6496⟩,⟨(R u93 Z1281 93),(R u62 (R u45 Z2335 45) 62),Z3823,(R (R Z7504 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7667 u24 24) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1357,(R Z2457 u16 16),Z3884⟩,⟨(R u78 Z288 78),(R u29 Z1568 29),(R u100 Z2673 100),(R (R Z5006 u12 12) u76 76)⟩,⟨Z564,Z1948,Z2982,Z6020⟩,⟨Z1019,Z2198,Z3500,Z6680⟩⟩,⟨⟨(R u65 Z69 65),Z1407,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4873 u60 60) u124 124)⟩,⟨(R Z348 u103 103),(R u128 (R u80 Z1642 80) 128),Z2764,(R (R Z5046 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z805 78) 80),(R u39 Z1987 39),Z3045,Z6208⟩,⟨(R Z1091 u81 81),Z2240,Z3644,(R (R Z7041 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1471 29),(R u113 Z2558 113),(R (R Z4948 u12 12) u76 76)⟩,⟨(R u80 Z397 80),(R u100 Z1847 100),Z2828,(R (R Z5311 u60 60) u124 124)⟩,⟨(R Z933 u81 81),(R u100 Z2069 100),(R u128 Z3245 128),Z6440⟩,⟨Z1148,(R u109 Z2318 109),Z3759,(R (R Z7320 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z221 65),(R u62 (R u29 Z1504 29) 62),(R u113 Z2614 113),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R Z509 u76 76),(R u100 Z1865 100),(R u128 Z2871 128),(R (R Z5799 u60 60) u124 124)⟩,⟨(R Z985 u81 81),Z2151,Z3341,Z6528⟩,⟨(R u93 Z1293 93),(R u109 (R u78 Z2364 78) 109),Z3843,(R (R Z7568 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1368,(R (R Z2461 u16 16) u64 64),(R (R Z4736 u12 12) u76 76)⟩,⟨Z292,(R u93 Z1583 93),(R u113 Z2713 113),(R (R Z5011 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z710 78) 80),Z1960,(R (R Z2995 u124 124) u126 126),Z6052⟩,⟨Z1031,Z2206,Z3543,(R (R Z6736 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z89 1),Z1411,(R u49 Z2525 49),(R (R Z4923 u12 12) u76 76)⟩,⟨(R Z352 u103 103),(R (R Z1736 u33 33) u36 36),Z2776,(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u80 (R u78 Z818 78) 80),(R u39 Z1999 39),(R Z3049 u124 124),Z6252⟩,⟨(R Z1119 u24 24),(R (R Z2263 u36 36) u60 60),Z3675,(R (R Z7107 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1485 93),(R u49 Z2578 49),(R (R Z4953 u12 12) u76 76)⟩,⟨(R u65 Z440 65),(R u100 Z1851 100),(R Z2837 u103 103),(R (R Z5400 u60 60) u124 124)⟩,⟨Z967,(R Z2080 u103 103),(R u128 Z3310 128),(R (R Z6460 u24 24) u88 88)⟩,⟨Z1187,(R u109 Z2323 109),Z3764,(R (R Z7335 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1528 93),Z2626,(R (R Z4982 u12 12) u76 76)⟩,⟨Z550,(R u100 Z1870 100),(R Z2889 u88 88),Z5910⟩,⟨Z991,Z2176,Z3359,Z6552⟩,⟨Z1322,(R u45 Z2385 45),Z3861,(R (R Z7572 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1394,(R u49 Z2490 49),(R (R Z4740 u12 12) u76 76)⟩,⟨Z308,(R u93 Z1593 93),Z2734,(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R Z746 u16 16),Z1971,Z3018,Z6084⟩,⟨(R Z1040 u88 88),Z2225,Z3618,(R (R Z6820 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z102 1),Z1424,(R u113 Z2550 113),(R (R Z4928 u12 12) u76 76)⟩,⟨Z360,Z1755,(R u39 Z2795 39),Z5204⟩,⟨Z920,(R u39 Z2038 39),(R u109 (R u93 Z3150 93) 109),Z6276⟩,⟨Z1139,(R u45 Z2297 45),Z3719,(R (R Z7111 u24 24) u88 88)⟩⟩,⟨⟨(R Z164 u36 36),(R u93 Z1490 93),(R u49 Z2590 49),(R (R Z4960 u12 12) u76 76)⟩,⟨(R (R Z481 u12 12) u14 14),(R u100 Z1856 100),Z2841,(R (R Z5416 u60 60) u124 124)⟩,⟨Z971,(R u109 Z2115 109),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z6476 u24 24) u88 88)⟩,⟨(R Z1196 u88 88),(R u45 Z2330 45),Z3799,(R (R Z7339 u24 24) u88 88)⟩⟩,⟨⟨Z263,(R u93 (R u78 Z1534 78) 93),(R (R Z2652 u36 36) u60 60),(R (R Z4991 u12 12) u76 76)⟩,⟨Z556,(R u109 Z1917 109),(R u113 Z2933 113),(R (R Z5984 u24 24) u88 88)⟩,⟨Z998,Z2183,Z3427,Z6632⟩,⟨Z1344,(R u45 Z2395 45),Z3874,(R (R Z7636 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7652 u24 24) u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1354,(R u109 Z2421 109),Z3880⟩,⟨Z283,(R u29 Z1565 29),(R u100 Z2666 100),(R (R Z5001 u12 12) u76 76)⟩,⟨(R Z561 u76 76),Z1937,(R u62 Z2952 62),Z6008⟩,⟨Z1009,Z2188,Z3489,Z6660⟩⟩,⟨⟨(R u65 Z64 65),Z1403,(R u113 Z2511 113),Z4780⟩,⟨Z332,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u62 Z2754 62),(R (R Z5041 u12 12) u76 76)⟩,⟨(R u80 Z758 80),Z1976,Z3042,(R (R Z6188 u24 24) u88 88)⟩,⟨(R u93 Z1077 93),Z2237,Z3637,(R (R Z6889 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1464 u76 76) u124 124),(R u113 Z2555 113),(R (R Z4938 u12 12) u76 76)⟩,⟨(R u80 Z384 80),(R u100 Z1800 100),Z2818,(R (R Z5300 u60 60) u124 124)⟩,⟨Z926,Z2050,(R (R Z3234 u61 61) u64 64),Z6412⟩,⟨(R Z1145 u88 88),(R u109 Z2314 109),Z3737,(R (R Z7215 u24 24) u88 88)⟩⟩,⟨⟨(R u100 Z177 100),(R u93 (R Z1499 u77 77) 93),(R u113 Z2605 113),(R (R Z4970 u12 12) u76 76)⟩,⟨(R u78 Z502 78),(R u100 Z1861 100),(R (R Z2865 u24 24) u64 64),(R (R Z5735 u60 60) u124 124)⟩,⟨Z982,Z2136,Z3331,Z6508⟩,⟨(R u93 Z1286 93),(R u62 (R u45 Z2337 45) 62),Z3827,(R (R Z7505 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7674 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1358,(R (R Z2458 u16 16) u64 64),Z3885⟩,⟨Z289,(R u29 Z1569 29),(R Z2676 u124 124),(R (R Z5007 u12 12) u76 76)⟩,⟨(R u45 (R u29 Z634 29) 45),Z1953,Z2992,Z6024⟩,⟨Z1024,Z2199,Z3505,Z6692⟩⟩,⟨⟨(R u65 Z70 65),Z1408,Z2522,(R (R Z4898 u60 60) u124 124)⟩,⟨(R Z349 u103 103),(R u128 (R u80 Z1651 80) 128),Z2770,(R (R Z5047 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z806 78) 80),(R u39 Z1990 39),(R Z3046 u124 124),Z6212⟩,⟨Z1095,Z2241,Z3647,(R (R Z7056 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1474 29),Z2575,(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R Z402 u88 88),(R u100 Z1848 100),Z2831,Z5315⟩,⟨(R Z934 u81 81),Z2072,Z3263,(R (R Z6452 u24 24) u88 88)⟩,⟨Z1167,(R u109 Z2319 109),Z3761,(R (R Z7332 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z226 65),(R u62 (R u29 Z1507 29) 62),(R u113 Z2615 113),(R (R Z4978 u12 12) u76 76)⟩,⟨Z512,(R u100 Z1867 100),(R u128 Z2874 128),Z5813⟩,⟨(R Z986 u81 81),Z2152,Z3351,Z6536⟩,⟨(R u93 Z1299 93),Z2382,Z3845,(R (R Z7569 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1369,(R u128 Z2478 128),(R (R Z4737 u12 12) u76 76)⟩,⟨(R u78 Z293 78),(R u93 Z1590 93),(R u113 Z2714 113),(R (R Z5023 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z712 78) 80),Z1962,(R (R Z2998 u124 124) u126 126),(R (R Z6056 u24 24) u88 88)⟩,⟨(R Z1036 u88 88),Z2209,Z3613,(R (R Z6794 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z90 1),Z1412,(R u49 Z2527 49),(R (R Z4924 u12 12) u76 76)⟩,⟨Z353,(R u100 Z1749 100),Z2779,(R (R Z5053 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z819 78) 80),(R u39 Z2001 39),(R Z3050 u124 124),Z6256⟩,⟨Z1127,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3680,(R (R Z7108 u24 24) u88 88)⟩⟩,⟨⟨Z139,(R u93 Z1486 93),(R u49 Z2579 49),(R (R Z4954 u12 12) u76 76)⟩,⟨(R u65 Z446 65),(R u100 Z1853 100),(R Z2838 u103 103),(R (R Z5409 u60 60) u124 124)⟩,⟨Z968,Z2083,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R Z6464 u24 24) u88 88)⟩,⟨Z1191,(R u109 Z2325 109),Z3767,(R (R Z7336 u24 24) u88 88)⟩⟩,⟨⟨(R Z244 u77 77),(R u93 (R u78 Z1529 78) 93),Z2628,(R (R Z4987 u12 12) u76 76)⟩,⟨Z551,(R u45 (R u39 Z1873 39) 45),(R u49 Z2895 49),Z5964⟩,⟨Z992,Z2177,Z3399,Z6556⟩,⟨Z1335,(R u45 Z2386 45),Z3866,(R (R Z7633 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1395,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4742 u12 12) u76 76)⟩,⟨(R u39 Z309 39),(R u93 Z1594 93),(R u62 Z2742 62),(R (R Z5028 u12 12) u76 76)⟩,⟨(R Z747 u16 16),Z1972,(R Z3023 u60 60),Z6088⟩,⟨(R Z1041 u88 88),Z2230,Z3619,(R (R Z6821 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z103 1),Z1440,(R u113 Z2551 113),(R (R Z4931 u12 12) u76 76)⟩,⟨Z366,(R Z1763 u97 97),(R u39 Z2797 39),(R (R Z5232 u60 60) u124 124)⟩,⟨Z921,(R u39 Z2039 39),(R u109 (R u93 Z3151 93) 109),Z6284⟩,⟨Z1140,(R u45 Z2299 45),Z3726,(R (R Z7112 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u93 Z1492 93),(R u49 Z2591 49),(R (R Z4962 u12 12) u76 76)⟩,⟨(R Z483 u12 12),(R u100 Z1857 100),Z2843,Z5541⟩,⟨Z972,(R u109 Z2116 109),Z3319,(R (R Z6480 u24 24) u88 88)⟩,⟨(R Z1197 u88 88),(R u45 Z2331 45),Z3800,(R (R Z7340 u24 24) u88 88)⟩⟩,⟨⟨Z276,(R u29 Z1554 29),(R (R Z2653 u36 36) u60 60),(R (R Z4993 u12 12) u76 76)⟩,⟨Z557,(R (R Z1920 u97 97) u103 103),(R u113 Z2934 113),Z5988⟩,⟨Z999,Z2184,Z3460,Z6636⟩,⟨Z1347,(R u45 (R u39 Z2396 39) 45),Z3875,(R (R Z7637 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7654 u24 24) u88 88),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1355,(R u109 Z2424 109),Z3881⟩,⟨Z285,(R u29 Z1566 29),Z2667,(R (R Z5003 u12 12) u76 76)⟩,⟨(R Z562 u76 76),Z1943,(R u62 Z2965 62),Z6012⟩,⟨Z1017,Z2189,Z3496,Z6664⟩⟩,⟨⟨(R u65 Z66 65),Z1404,(R u113 Z2512 113),(R (R Z4781 u60 60) u124 124)⟩,⟨Z340,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2757,(R (R Z5043 u12 12) u76 76)⟩,⟨(R u80 Z759 80),(R u39 Z1983 39),Z3043,Z6192⟩,⟨(R u93 Z1082 93),Z2238,Z3641,(R (R Z6973 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R u29 Z1468 29),(R u113 Z2556 113),(R (R Z4940 u12 12) u76 76)⟩,⟨Z386,(R (R Z1817 u97 97) u103 103),Z2820,Z5302⟩,⟨Z927,(R u100 Z2067 100),(R (R Z3235 u61 61) u64 64),Z6432⟩,⟨Z1146,(R u109 Z2315 109),Z3756,(R (R Z7227 u24 24) u88 88)⟩⟩,⟨⟨(R u100 Z183 100),(R u29 Z1501 29),(R u113 Z2612 113),(R (R Z4973 u12 12) u76 76)⟩,⟨(R u78 Z503 78),(R u100 Z1862 100),Z2867,(R (R Z5740 u60 60) u124 124)⟩,⟨(R Z983 u81 81),Z2144,Z3335,Z6516⟩,⟨(R u93 Z1287 93),(R u109 Z2360 109),Z3829,(R (R Z7506 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7680 u24 24) u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1359,(R (R Z2459 u16 16) u64 64),(R (R Z4734 u12 12) u76 76)⟩,⟨(R u78 Z290 78),(R u93 Z1580 93),(R u49 Z2682 49),(R (R Z5008 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z708 78) 80),Z1954,(R (R Z2993 u124 124) u126 126),Z6036⟩,⟨Z1029,Z2203,Z3528,Z6696⟩⟩,⟨⟨(R u65 Z71 65),Z1409,(R u49 Z2523 49),(R (R Z4921 u12 12) u76 76)⟩,⟨(R Z350 u103 103),(R (R Z1733 u33 33) u36 36),Z2772,(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u80 (R u78 Z807 78) 80),(R u39 Z1993 39),(R Z3047 u124 124),Z6216⟩,⟨Z1114,Z2242,Z3649,(R (R Z7083 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1475 29),(R u49 Z2576 49),(R (R Z4951 u12 12) u76 76)⟩,⟨Z406,(R u100 Z1849 100),(R Z2834 u103 103),(R (R Z5324 u60 60) u124 124)⟩,⟨(R Z959 u17 17),(R u100 Z2073 100),(R u128 Z3298 128),(R (R Z6456 u24 24) u88 88)⟩,⟨(R Z1172 u24 24),(R u109 Z2320 109),Z3762,(R (R Z7333 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z227 65),(R u62 (R u29 Z1509 29) 62),(R u113 Z2616 113),(R (R Z4979 u12 12) u76 76)⟩,⟨Z531,(R u100 Z1868 100),(R u128 Z2880 128),(R (R Z5840 u60 60) u124 124)⟩,⟨(R Z988 u81 81),Z2156,Z3352,Z6544⟩,⟨(R Z1304 u81 81),(R u45 Z2383 45),Z3852,(R (R Z7570 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1370,(R u128 (R u80 Z2480 80) 128),(R (R Z4738 u12 12) u76 76)⟩,⟨Z296,(R u93 Z1591 93),(R u113 Z2719 113),(R (R Z5024 u12 12) u76 76)⟩,⟨(R u80 (R u78 Z713 78) 80),Z1963,Z2999,Z6060⟩,⟨(R Z1037 u88 88),Z2212,Z3614,(R (R Z6806 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z91 1),Z1413,(R u49 Z2530 49),(R (R Z4925 u12 12) u76 76)⟩,⟨Z354,(R u100 Z1750 100),(R Z2781 u126 126),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u80 (R Z828 u76 76) 80),Z2030,Z3051,Z6268⟩,⟨Z1128,(R u100 Z2270 100),Z3684,(R (R Z7109 u24 24) u88 88)⟩⟩,⟨⟨Z141,(R u93 Z1488 93),(R u49 Z2586 49),(R (R Z4955 u12 12) u76 76)⟩,⟨(R u65 Z447 65),(R u100 Z1854 100),(R Z2839 u103 103),Z5411⟩,⟨Z969,(R u45 Z2084 45),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R (R Z6468 u24 24) u88 88)⟩,⟨Z1193,(R u109 (R Z2328 u77 77) 109),Z3793,(R (R Z7337 u24 24) u88 88)⟩⟩,⟨⟨Z247,(R u93 Z1531 93),(R (R Z2649 u36 36) u60 60),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z554,(R u109 Z1905 109),(R u113 Z2921 113),Z5968⟩,⟨Z993,Z2179,Z3413,Z6560⟩,⟨Z1341,(R u45 (R u39 Z2393 39) 45),Z3868,(R (R Z7634 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1400,(R u113 Z2506 113),(R (R Z4747 u12 12) u76 76)⟩,⟨(R u39 Z310 39),(R u93 Z1595 93),(R u62 Z2748 62),(R (R Z5036 u12 12) u76 76)⟩,⟨(R Z748 u16 16),Z1973,Z3037,Z6096⟩,⟨(R u29 Z1044 29),Z2233,Z3620,(R (R Z6822 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z104 1),Z1441,(R u113 Z2552 113),(R (R Z4933 u12 12) u76 76)⟩,⟨(R (R Z379 u16 16) u24 24),Z1765,(R u39 Z2807 39),(R (R Z5255 u60 60) u124 124)⟩,⟨Z922,Z2044,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6356 u24 24) u88 88)⟩,⟨(R Z1142 u88 88),(R u45 Z2303 45),Z3729,(R (R Z7115 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R u93 Z1493 93),(R u113 Z2602 113),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u78 Z491 78),(R u100 Z1858 100),Z2846,Z5555⟩,⟨Z979,(R u109 Z2121 109),Z3320,(R (R Z6484 u24 24) u88 88)⟩,⟨(R Z1198 u88 88),(R u62 (R u45 Z2332 45) 62),Z3811,(R (R Z7489 u24 24) u88 88)⟩⟩,⟨⟨Z277,(R u29 Z1555 29),(R (R Z2654 u36 36) u60 60),(R (R Z4996 u12 12) u76 76)⟩,⟨Z558,Z1924,(R u113 Z2939 113),Z5992⟩,⟨Z1003,Z2185,Z3462,Z6640⟩,⟨Z1348,(R u45 (R u39 Z2397 39) 45),Z3877,(R (R Z7639 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15418 ok15418)
