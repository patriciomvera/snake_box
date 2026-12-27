import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s22275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 81373255860236) (lf 134704470319301) (lf 134704470319301)) (lf 1144046262788374702)) (node (node (lf 1188989885118226436) (lf 15033983072) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 516147) (lf 7379517383576880857140) (lf 516147) (lf 516147)) (node (lf 778333) (lf 8560172038198548529174) (lf 778333) (lf 778333)) (lf 140204444672243)) (node (node (lf 954862087519248516) (lf 1144026466477916236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1630403) (lf 1130511268139532302) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 8707908146763358076998) (lf 1892547) (lf 1892547)) (lf 1139548161054703804)) (node (node (lf 15637880999) (lf 109961632350236) (lf 15637880999) (lf 15637880999)) (node (lf 1044945627757707400) (lf 1098997064119549979) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905372803301) (lf 3473723))) (node (node (node (lf 1597587) (lf 107212852920336) (lf 1597587) (lf 1597587)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 134149814779916) (lf 65426915254295) (lf 65426915254295)) (lf 16443662515)) (node (node (lf 42333143965709) (lf 1008913529384468508) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362575925) (lf 9298122883533751631926) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 7305739405685070168100) (lf 1810525) (lf 1810525)) (lf 9372063017957968363702)) (node (node (lf 10537312397) (lf 1144052856904466556) (lf 10537312397) (lf 10537312397)) (node (lf 8412670170696942895236) (lf 1130504671606538262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 135256305746036) (lf 7852564517) (lf 7852564517)) (lf 9408965512754617893054)) (node (node (lf 11745452171) (lf 117659287601196) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 16846323828) (lf 130306960629957) (lf 130306960629957)) (lf 9224444023324234301610) (lf 3260743))) (node (node (node (lf 10000375941) (lf 136350381572112) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 8781478919489890746382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641320629)) (node (node (lf 3154255887) (lf 1008913530592428078) (lf 3154255887) (lf 3154255887)) (node (lf 16980091053) (lf 8265096220299510841420) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 8560262117887677497380) (lf 16980353229) (lf 16980353229)) (lf 13872496543863466033208)) (node (node (lf 303139) (lf 1116978477548142608) (lf 303139) (lf 303139)) (node (lf 4899528773) (lf 1130531060959739942) (lf 4899528773) (lf 4899528773)) (lf 7047274567) (lf 3244301)) (node (node (lf 15906218149) (lf 139649654702126) (lf 15906218149) (lf 15906218149)) (node (lf 794697) (lf 8707601867903835865096) (lf 794697) (lf 794697)) (lf 139104396091621) (lf 3318163))) (node (node (node (lf 9597689991) (lf 13422362659) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651826838) (lf 8265060173910305767468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 9076536755975767752724) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 9150688575524852891828)) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 1130531058946473992) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348696) (lf 8781541992974418231352) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1121531562716496056)) (node (node (lf 30239724199943) (lf 918844280247222288) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159881) (lf 1130522266879852612) (lf 7047159881) (lf 7047159881)) (lf 15503777959) (lf 3326247)) (node (node (lf 131403384971407) (lf 131953610063926) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 8707836055084459556872) (lf 16309199059) (lf 16309199059)) (lf 8523751535) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 8929043885775664726162) (lf 139651399532616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 7231862344203410636812) (lf 119311307415701) (lf 119311307415701)) (lf 62129856946281)) (node (node (lf 1006739467) (lf 16644333688) (lf 1006739467) (lf 1006739467)) (node (lf 1564861) (lf 7822320306140008218676) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 8707908120375079010326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204444672215)) (node (node (lf 14429642899) (lf 1117010366271782998) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 1130485979774369812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 134153707094086) (lf 1925283) (lf 1925283)) (lf 2089087)) (node (node (lf 1908901) (lf 123155772080156) (lf 1908901) (lf 1908901)) (node (lf 1663051) (lf 1130533264412213352) (lf 1663051) (lf 1663051)) (lf 16712016101) (lf 3440961))) (node (node (node (lf 1409359877) (lf 100066497314832) (lf 1409359877) (lf 1409359877)) (node (lf 134702322573461) (lf 138552827412566) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 82472901722126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9224480056519836713138)) (node (node (lf 81000834017453136398098436) (lf 1144021518205829148) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4094074925) (lf 9298077857433082495048) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9076626836764408348708) (lf 8389369941) (lf 8389369941)) (lf 9372058511608756486326)) (node (node (lf 14832345229) (lf 12080021520) (lf 14832345229) (lf 14832345229)) (node (lf 6912925767) (lf 1130531059885998102) (lf 6912925767) (lf 6912925767)) (lf 15638241477) (lf 3219847)) (node (node (lf 59926403964965) (lf 138550008840236) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 8707502788712033533960) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727060930661) (lf 3293521))) (node (node (node (lf 13221666949) (lf 10940022812) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 8265060165114212745244) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 108861181181966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104933028053)) (node (node (lf 9346855575561) (lf 819754099167117364) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592311) (lf 8855446078252865290324) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 8781695104366632828964) (lf 794719) (lf 794719)) (lf 136905775554745)) (node (node (lf 1400995) (lf 900815587817930768) (lf 1400995) (lf 1400995)) (node (lf 5973286983) (lf 1130538757541249062) (lf 5973286983) (lf 5973286983)) (lf 7986798663) (lf 3440925)) (node (node (lf 8707709974640019669132) (lf 112162266251316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 794641) (lf 91268592222216) (lf 794641) (lf 794641)) (lf 139104396091565) (lf 3514795))) (node (node (node (lf 10134610055) (lf 13691543628) (lf 10134610055) (lf 10134610055)) (node (lf 66524279136309) (lf 9150593961442522431532) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043093) (lf 8560172037099036901396) (lf 136903762043093) (lf 136903762043093)) (lf 69827109511283)) (node (node (lf 46732801187861) (lf 1144014371850010678) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047702584) (lf 1130538755527983112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 129754720993336) (lf 843877) (lf 843877)) (lf 1040507)) (node (node (lf 12282355879) (lf 1117009263874179088) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125765) (lf 1130538759554515012) (lf 119310502125765) (lf 119310502125765)) (lf 108807751488355205487820872) (lf 3359023)) (node (node (lf 16174669997) (lf 109964048269376) (lf 16174669997) (lf 16174669997)) (node (lf 8929188018558074372242) (lf 127552476479496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8523735143) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 29140480991253) (lf 131955086458956) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 90169349013516) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107241)) (node (node (lf 11476787339) (lf 16912449603) (lf 11476787339) (lf 11476787339)) (node (lf 1564851) (lf 9371909858729212428340) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 134150485868566) (lf 2056413) (lf 2056413)) (lf 136905775308983)) (node (node (lf 118209782145159) (lf 1144037461594194016) (lf 118209782145159) (lf 118209782145159)) (node (lf 112713432342661) (lf 1130522263658627092) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 130856380121176) (lf 1876069) (lf 1876069)) (lf 14093884496544365527102)) (node (node (lf 1908873) (lf 139648446742556) (lf 1908873) (lf 1908873)) (node (lf 1053954476615417994) (lf 16846225512) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16175145161) (lf 3547567))) (node (node (node (lf 2483134469) (lf 112161125400592) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460757) (lf 138553498501216) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610110881991) (lf 7305649321597894688782) (lf 122610110881991) (lf 122610110881991)) (lf 68727597867093)) (node (node (lf 112710479093893) (lf 963864889196724268) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107757) (lf 9298122893429356281928) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 8560172045895129923620) (lf 8389369885) (lf 8389369885)) (lf 66528440393785)) (node (node (lf 1826967) (lf 13690830864) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 1130538756467507222) (lf 118210990497927) (lf 118210990497927)) (lf 15906676901) (lf 3514795)) (node (node (lf 11068532865973856059404) (lf 109962840309806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097415308) (lf 7305577260705321746440) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 68726792233005) (lf 3359063))) (node (node (node (lf 1543577607) (lf 13087637548) (lf 1543577607) (lf 1543577607)) (node (lf 135802102669479) (lf 9150593952646429409308) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 129751902421006) (lf 48934106603593) (lf 48934106603593)) (lf 136905641074869)) (node (node (lf 1204243) (lf 1008905283517022260) (lf 1204243) (lf 1204243)) (node (lf 8523341879) (lf 2056219) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 101166210285606) (lf 1040479) (lf 1040479)) (lf 136905641238745)) (node (node (lf 10773348927598900822020) (lf 1116991671687872528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964745) (lf 1130522266074546232) (lf 48933166964745) (lf 48933166964745)) (lf 16577798375) (lf 3178789)) (node (node (lf 61026049777679) (lf 136351522422836) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190609) (lf 7305793433487435923464) (lf 6510190609) (lf 6510190609)) (lf 139104127393965) (lf 3228003))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (node (lf 1405189058732695606) (lf 8264961095818015064110) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 123709622493385) (lf 8707908119275567382548) (lf 123709622493385) (lf 123709622493385)) (lf 69827109511223)) (node (node (lf 99516339626117) (lf 1080969474624847936) (lf 99516339626117) (lf 99516339626117)) (node (lf 175926223011896) (lf 1130504670935449612) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 108864805060676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056427)) (node (node (lf 100617059360903) (lf 1135039055815114768) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 1130533262130511942) (lf 119310502125705) (lf 119310502125705)) (lf 13282196226605860044872) (lf 3424565)) (node (node (lf 1581229) (lf 123158187999296) (lf 1581229) (lf 1581229)) (node (lf 64327403610181) (lf 130851011411976) (lf 64327403610181) (lf 64327403610181)) (lf 140203907735783) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 1335312) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 117661971955796) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 107761535320076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507124990184)) (node (node (lf 1155085) (lf 878296495806578716) (lf 1155085) (lf 1155085)) (node (lf 2056371) (lf 9150485880549023481910) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 7969741127546529169444) (lf 1728715) (lf 1728715)) (lf 140204310323383)) (node (node (lf 10478020865789331144716) (lf 1144046257687216240) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840311429) (lf 1130537656821645332) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 134155988795496) (lf 7047258149) (lf 7047258149)) (lf 1148555360443678942)) (node (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 7315496973) (lf 1130537662861443182) (lf 7315496973) (lf 7315496973)) (lf 16040960235) (lf 3293509))) (node (node (node (lf 4630814725) (lf 117658683621392) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759956) (lf 139654083887216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 9002749776382260445198) (lf 135804116164807) (lf 135804116164807)) (lf 68727329169461)) (node (node (lf 918828891447050372) (lf 1144008874291871788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685058221) (lf 9372026963314640552008) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8560181053094384680996) (lf 15101304989) (lf 15101304989)) (lf 66528306077785)) (node (node (lf 1581213) (lf 16107044880) (lf 1581213) (lf 1581213)) (node (lf 1035937878814244998) (lf 1130504672680280102) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9003074085041038983332) (lf 3260681)) (node (node (lf 15906218155) (lf 123156980039726) (lf 15906218155) (lf 15906218155)) (node (lf 7449665551) (lf 7305586267904576503816) (lf 7449665551) (lf 7449665551)) (lf 132507057873069) (lf 3277145))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 9298023798844391161900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 7231862348601457147924) (lf 66526426882121) (lf 66526426882121)) (lf 134705544077493)) (node (node (lf 14161191059) (lf 864791194952532022) (lf 14161191059) (lf 14161191059)) (node (lf 12819292335) (lf 1130504670667014152) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 127554489745446) (lf 17114587351) (lf 17114587351)) (lf 1121531563521933528)) (node (node (lf 15369412773) (lf 1116992771199516688) (lf 15369412773) (lf 15369412773)) (node (lf 4899512329) (lf 1130537659237564472) (lf 4899512329) (lf 4899512329)) (lf 16040911047) (lf 3162407)) (node (node (lf 16040452267) (lf 109963377180726) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473472743178256) (lf 107761266884616) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 9298240007368015970476) (lf 3211625))) (node (node (node (lf 9740205138888510980100) (lf 14362001475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711622837) (lf 8855337970971087274030) (lf 16711622837) (lf 16711622837)) (node (lf 1008925627905638600) (lf 90170020102166) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 69826975162455)) (node (node (lf 810733704834072708) (lf 954875284275494988) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 565315) (lf 1130537656284774412) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 129755526299716) (lf 1876163) (lf 1876163)) (lf 14020088513050138345532)) (node (node (lf 1515687) (lf 95667980976156) (lf 1515687) (lf 1515687)) (node (lf 128106595131529) (lf 16845946950) (lf 128106595131529) (lf 128106595131529)) (lf 16175145191) (lf 3211577)) (node (node (lf 131954281660588) (lf 139650862661696) (lf 131954281660588) (lf 131954281660588)) (node (lf 64327135043605) (lf 6789041407241773760524) (lf 64327135043605) (lf 64327135043605)) (lf 140203773452463) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 16308936883) (lf 131954818023496) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 82472767504396) (lf 117112149942421) (lf 117112149942421)) (lf 1144046262788341934)) (node (node (lf 13490004103) (lf 16107044899) (lf 13490004103) (lf 13490004103)) (node (lf 516139) (lf 7896026217641687826484) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 107762206408726) (lf 1007709) (lf 1007709)) (lf 136905775538391)) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1130534357884059662) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 127556637229126) (lf 1892515) (lf 1892515)) (lf 1139548161054572732)) (node (node (lf 15637733513) (lf 112160655638556) (lf 15637733513) (lf 15637733513)) (node (lf 8560262138234951729288) (lf 1130537661385048152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789388489) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 94568939094032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025331) (lf 123159664394326) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003799) (lf 6051198666989325418510) (lf 65426781003799) (lf 65426781003799)) (lf 16577880275)) (node (node (lf 42334217707533) (lf 1080953531236483100) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362575917) (lf 8855446061760190873654) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 7969822192339821985828) (lf 6510321749) (lf 6510321749)) (lf 9372063017957968232630)) (node (node (lf 12684861589) (lf 10469212176) (lf 12684861589) (lf 12684861589)) (node (lf 8412670172895966150788) (lf 1130511268676403222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6778560549) (lf 3162371)) (node (node (lf 15772016811) (lf 123156845821996) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 16846340214) (lf 121509793800333) (lf 121509793800333)) (lf 1941613) (lf 3293511))) (node (node (node (lf 11074117765) (lf 136352529055760) (lf 11074117765) (lf 11074117765)) (node (lf 31339772698647) (lf 9150368772665060474908) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 9002839848374808018958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104664576213)) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 16980091037) (lf 8855446073854818779212) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 9076770951952484466724) (lf 14832738461) (lf 14832738461)) (lf 13872496543862660726840)) (node (node (lf 319523) (lf 1135001672419213328) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 1130533259983028262) (lf 48933166964805) (lf 48933166964805)) (lf 7047274535) (lf 3277079)) (node (node (lf 12684992653) (lf 100067638165556) (lf 12684992653) (lf 12684992653)) (node (lf 925769) (lf 90169080578056) (lf 925769) (lf 925769)) (lf 132507057823949) (lf 3375457))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 9002839851673342902292) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 9298262528114529304756)) (node (node (lf 29139004465171) (lf 1080963977066709046) (lf 29139004465171) (lf 29139004465171)) (node (lf 2089151) (lf 1130533257969762312) (lf 2089151) (lf 2089151)) (node (lf 15101321433) (lf 108863999754296) (lf 15101321433) (lf 15101321433)) (lf 1121530463204868280)) (node (node (lf 56628540203047) (lf 1080973869248479248) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286921) (lf 1130531062973005892) (lf 5973286921) (lf 5973286921)) (lf 9076870068535266164902) (lf 3375405)) (node (node (lf 131403384938639) (lf 136351656640566) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 118756383326216) (lf 14295916691) (lf 14295916691)) (lf 69826572574767) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 7305649320498383061004) (lf 134704738771093) (lf 134704738771093)) (lf 7584211053)) (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (node (lf 1548467) (lf 7896107282434980642868) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 127553416003606) (lf 1827037) (lf 1827037)) (lf 140204444672183)) (node (node (lf 12282159239) (lf 1135024764781297750) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 1130494775867523092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 8707908156658962727000) (lf 1990851) (lf 1990851)) (lf 14093884496544902529118)) (node (node (lf 15637717129) (lf 131951865233436) (lf 15637717129) (lf 15637717129)) (node (lf 630859) (lf 1130534363923857512) (lf 630859) (lf 630859)) (lf 15638241481) (lf 3473729))) (node (node (node (lf 2483101701) (lf 105564055535632) (lf 2483101701) (lf 2483101701)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 6125057700878335901710) (lf 119311441748167) (lf 119311441748167)) (lf 2007157)) (node (node (lf 95118293049483) (lf 819749701120606252) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094074909) (lf 7896161336625625464904) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 101166076067876) (lf 6241820701) (lf 6241820701)) (lf 2039929)) (node (node (lf 990895282651824268) (lf 12214255632) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5839052807) (lf 1130533258909286422) (lf 5839052807) (lf 5839052807)) (lf 15638241445) (lf 3293443)) (node (node (lf 59926403915789) (lf 139649520484396) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 9002650693891923230728) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 68727060930637) (lf 3342673))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855654) (lf 8265096193911231774748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 118756785979406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104933028021)) (node (node (lf 1140973581) (lf 900818892459933748) (lf 1140973581) (lf 1140973581)) (node (lf 4362592303) (lf 9372062999808240975958) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 9003056033251550101540) (lf 8523620447) (lf 8523620447)) (lf 136905775456473)) (node (node (lf 1466531) (lf 1116988373152940048) (lf 1466531) (lf 1466531)) (node (lf 7047028807) (lf 16845684774) (lf 7047028807) (lf 7047028807)) (lf 7986798631) (lf 3473693)) (node (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 925713) (lf 7231952413996934955016) (lf 925713) (lf 925713)) (lf 132507057627309) (lf 3539297))) (node (node (node (lf 11208351879) (lf 13690830915) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023607) (lf 9298167914032467279916) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 8560181044298291658772) (lf 123709622509769) (lf 123709622509769)) (lf 66528440377431)) (node (node (lf 99516339626131) (lf 918839888039215168) (lf 99516339626131) (lf 99516339626131)) (node (lf 1441187619047702584) (lf 16845438984) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 134152767569976) (lf 942181) (lf 942181)) (lf 2072827)) (node (node (lf 12282290311) (lf 1135023662652096528) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147973) (lf 16845930564) (lf 128106595147973) (lf 128106595147973)) (lf 13282196226605860044900) (lf 3408175)) (node (node (lf 1581231) (lf 112163071557696) (lf 1581231) (lf 1581231)) (node (lf 1744981) (lf 8781713103371979554824) (lf 1744981) (lf 1744981)) (lf 8523735087) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 136353133035596) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 6789149493632830849036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16175194349)) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 1564843) (lf 9298239976024551850036) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 135249997512726) (lf 1827027) (lf 1827027)) (lf 140204310421719)) (node (node (lf 963870385950048390) (lf 1117024659922944112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377215173) (lf 1130531059751780372) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 134154915053656) (lf 7315726437) (lf 7315726437)) (lf 115457101795695841518534718)) (node (node (lf 15637880969) (lf 95669054717996) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 1130534364192292972) (lf 1679437) (lf 1679437)) (lf 16712016073) (lf 3178821))) (node (node (node (lf 4630618117) (lf 112163272884240) (lf 4630618117) (lf 4630618117)) (node (lf 134702322458773) (lf 139653010145376) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 7969732108252646506510) (lf 135804250415303) (lf 135804250415303)) (lf 68727597867061)) (node (node (lf 112711552966797) (lf 1008900885470511148) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 9371909869724328706120) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 8781532974780047196196) (lf 15101305045) (lf 15101305045)) (lf 66528440295513)) (node (node (lf 1564815) (lf 14227767312) (lf 1564815) (lf 1564815)) (node (lf 127008023044231) (lf 16845553686) (lf 127008023044231) (lf 127008023044231)) (lf 16443547845) (lf 3547567)) (node (node (lf 11068532865973856010252) (lf 112161863598126) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 909383) (lf 81372987424776) (lf 909383) (lf 909383)) (lf 110016382146554406048989228) (lf 3408215))) (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669463) (lf 7379481350381815316524) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 82473304375316) (lf 66526426882133) (lf 66526426882133)) (lf 139104664461525)) (node (node (lf 1543675923) (lf 1116991674574110772) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 1130484879457419272) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 108862791794726) (lf 15101321431) (lf 15101321431)) (lf 136905641238713)) (node (node (lf 12148121765) (lf 1135006070465789968) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 1130531062167699512) (lf 57729259986953) (lf 57729259986953)) (lf 15638257863) (lf 3195173)) (node (node (lf 11142328850567594852366) (lf 138550545711156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583932433) (lf 7969876220142187741192) (lf 7583932433) (lf 7583932433)) (lf 9298240007368016167116) (lf 3309923))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 8855256906177794457646) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930389) (lf 134150351650836) (lf 136904298930389) (lf 136904298930389)) (lf 66528440148023)) (node (node (lf 117108525670533) (lf 1135012670153392192) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581247) (lf 1130511268005314572) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 118760409858116) (lf 1892581) (lf 1892581)) (lf 2072701)) (node (node (lf 127005875364007) (lf 1135043453861691408) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1130534361642156102) (lf 128106595147913) (lf 128106595147913)) (lf 13282196226605860028488) (lf 3359031)) (node (node (lf 1974445) (lf 131954281152576) (lf 1974445) (lf 1974445)) (node (lf 48933972254741) (lf 134149546344456) (lf 48933972254741) (lf 48933972254741)) (lf 132507192058031) (lf 3342711)))) (node (node (node (node (lf 1335435) (lf 548880) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337380) (lf 123159530176596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 7986913395)) (node (node (lf 15944059559947) (lf 864780749122306076) (lf 15944059559947) (lf 15944059559947)) (node (lf 2056363) (lf 9298059833138968330294) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 8560036937906308562980) (lf 2056403) (lf 2056403)) (lf 140204310192311)) (node (node (lf 10478164998020038606868) (lf 1135043456478969976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670172896167502018) (lf 1130538756333289492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 135255500439656) (lf 7852630117) (lf 7852630117)) (lf 1148555360443678910)) (node (node (lf 11745468587) (lf 109962706092076) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1130538762373087342) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819) (lf 3342661))) (node (node (node (lf 9463472261) (lf 123156241842192) (lf 9463472261) (lf 9463472261)) (node (lf 9002839869819446395028) (lf 138555109113976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 9076536752677232869390) (lf 135804116164759) (lf 135804116164759)) (lf 112434528969722038816768052)) (node (node (lf 918828892453707914) (lf 819750800632234030) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058205) (lf 9298276015816687157320) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 8707755005684329529380) (lf 14832804045) (lf 14832804045)) (lf 66528306077753)) (node (node (lf 1843357) (lf 16643981328) (lf 1843357) (lf 1843357)) (node (lf 8486466154191170060422) (lf 1130511269750145062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1892455) (lf 3293449)) (node (node (lf 95119232770189) (lf 131953073193006) (lf 95119232770189) (lf 95119232770189)) (node (lf 794701) (lf 8559964864919107715080) (lf 794701) (lf 794701)) (lf 139104127639757) (lf 3359067))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7305649324896429572116) (lf 53332287332425) (lf 53332287332425)) (lf 9298276040563618513108)) (node (node (lf 12013723795) (lf 900819991971561526) (lf 12013723795) (lf 12013723795)) (node (lf 1564855) (lf 1130511267736879112) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 129753513033766) (lf 1827031) (lf 1827031)) (lf 1121531563521933496)) (node (node (lf 99517413499013) (lf 1116998268757737488) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 1130538758749208632) (lf 57730333745221) (lf 57730333745221)) (lf 16040911015) (lf 3211559)) (node (node (lf 11745419407) (lf 112162400469046) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (lf 9298226494919463764140) (lf 3260777))) (node (node (node (lf 9740205138888510980100) (lf 14362894422) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1116998273120780468) (lf 9371846805035894243374) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570708) (lf 7305658333195195957270) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 69826975162423)) (node (node (lf 954848892909928580) (lf 1008918479804039244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 581699) (lf 1130538755796418572) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 130855037943876) (lf 1876131) (lf 1876131)) (lf 114852565098911132447113276)) (node (node (lf 1368201) (lf 98966515908636) (lf 1368201) (lf 1368201)) (node (lf 128107668906121) (lf 1130531064315183192) (lf 128107668906121) (lf 128107668906121)) (lf 136904835915977) (lf 3277113)) (node (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 9002650696090946486284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144046262788374758) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 6125057699778824273932) (lf 121510599237781) (lf 121510599237781)) (lf 1144045712696983726)) (node (node (lf 13490004101) (lf 16107462768) (lf 13490004101) (lf 13490004101)) (node (lf 417835) (lf 9150404814656219037748) (lf 417835) (lf 417835)) (node (lf 761883) (lf 108861718052886) (lf 761883) (lf 761883)) (lf 136905775538359)) (node (node (lf 10256777044238822162438) (lf 1117009266760155220) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1728707) (lf 1130538755930636302) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 129755660517446) (lf 1990891) (lf 1990891)) (lf 1139548160517701820)) (node (node (lf 1515685) (lf 116558702215196) (lf 1515685) (lf 1515685)) (node (lf 1044953874296258696) (lf 1130538760896692312) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175145189) (lf 3375425))) (node (node (node (lf 1089541) (lf 95668450738192) (lf 1089541) (lf 1089541)) (node (lf 99517816152213) (lf 131955757547606) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 8559955861018387841038) (lf 65426780905495) (lf 65426780905495)) (lf 16577880243)) (node (node (lf 42334217805837) (lf 1080971123422527516) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575901) (lf 9150485886046581620800) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 8560118002699601379364) (lf 8389402717) (lf 8389402717)) (lf 9150697582724241866934)) (node (node (lf 14832345237) (lf 11543085072) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (lf 15906709733) (lf 3187075)) (node (node (lf 8633859947400709554314) (lf 131952938975276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 8707493781512778776584) (lf 130305886822541) (lf 130305886822541)) (lf 68727060930667) (lf 3342663))) (node (node (node (lf 13221601413) (lf 138549404860432) (lf 13221601413) (lf 13221601413)) (node (lf 65424767508519) (lf 9150449837458353291292) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 101164599672846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664576181)) (node (node (lf 11745222791) (lf 1135002774548742190) (lf 11745222791) (lf 11745222791)) (node (lf 9298023808193998979228) (lf 9150593979034708475980) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 118758262374436) (lf 16980353181) (lf 16980353181)) (lf 136905775554793)) (node (node (lf 1351843) (lf 810743593928343568) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 1130534359494672422) (lf 57729259987013) (lf 57729259987013)) (lf 7986864231) (lf 3375389)) (node (node (lf 15906218125) (lf 105565196386356) (lf 15906218125) (lf 15906218125)) (node (lf 598033) (lf 7305658325498614562824) (lf 598033) (lf 598033)) (lf 132507057823917) (lf 3408225))) (node (node (node (lf 11208302727) (lf 13422362691) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 9371909854331165917228) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 101165002326036) (lf 123709622509781) (lf 123709622509781)) (lf 9298276040562678857908)) (node (node (lf 46731190509587) (lf 1116992774085738550) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 1130534357481406472) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 118759604551736) (lf 15101305049) (lf 15101305049)) (lf 2056315)) (node (node (lf 10847144907794593103878) (lf 1080976068271767568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028745) (lf 1130533261996294212) (lf 7047028745) (lf 7047028745)) (lf 1908841) (lf 3391789)) (node (node (lf 8781505959233624260750) (lf 138550679928886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 8707908112678497615880) (lf 16309215443) (lf 16309215443)) (lf 7584210991) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 31339638579237) (lf 117661435084876) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 7969732107153134878732) (lf 134705007206597) (lf 134705007206597)) (lf 7584211049)) (node (node (lf 11476770955) (lf 16644595832) (lf 11476770955) (lf 11476770955)) (node (lf 1548459) (lf 8855337974269622157364) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 129752439291926) (lf 1810643) (lf 1810643)) (lf 136905775440087)) (node (node (lf 14429642887) (lf 1080987066810892384) (lf 14429642887) (lf 14429642887)) (node (lf 117111747322053) (lf 1130504671472320532) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 127557845188696) (lf 1990819) (lf 1990819)) (lf 14093884496544902529086)) (node (node (lf 1515657) (lf 136349911810076) (lf 1515657) (lf 1515657)) (node (lf 15772262603) (lf 1130537662458789992) (lf 15772262603) (lf 15772262603)) (lf 136905372803273) (lf 3506497))) (node (node (node (lf 4630585349) (lf 107215269134352) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025301) (lf 131956428636256) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 6789140487533087719438) (lf 135804250415315) (lf 135804250415315)) (lf 68727329415253)) (node (node (lf 112710479093899) (lf 864785697394393132) (lf 112710479093899) (lf 112710479093899)) (node (lf 8389107765) (lf 8855392028460266979400) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 7305793448880598712356) (lf 8389369933) (lf 8389369933)) (lf 66528440393833)) (node (node (lf 1237135) (lf 12885426192) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 1130534358420930582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443613413) (lf 3318163)) (node (node (lf 11068316684945203691532) (lf 98967723868206) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970472097464460) (lf 78074452492296) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68727060930605) (lf 3424597))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 9371909845535072895004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 8707908115977032499214) (lf 1777753) (lf 1777753)) (lf 136905641205973)) (node (node (lf 1140973577) (lf 954862087988478004) (lf 1140973577) (lf 1140973577)) (node (lf 8523358271) (lf 9150666047623862812768) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 9076843009546522525732) (lf 778327) (lf 778327)) (lf 136905775456441)) (node (node (lf 1351717) (lf 864790088797028368) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 1130511270958104632) (lf 4899528713) (lf 4899528713)) (lf 6912794663) (lf 3490077)) (node (node (lf 61026049810471) (lf 123157382692916) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167980561) (lf 8560117987306438590472) (lf 5167980561) (lf 5167980561)) (lf 139104127590605) (lf 3162467))) (node (node (node (lf 13355835527) (lf 13691805772) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023605) (lf 7379508373079091216430) (lf 66524816023605) (lf 66524816023605)) (node (lf 136904298930391) (lf 108861583835156) (lf 136904298930391) (lf 136904298930391)) (lf 66528440377399)) (node (node (lf 117108525670547) (lf 918841539252813888) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926223028284) (lf 1130484879725854732) (lf 175926223028284) (lf 175926223028284)) (node (lf 827427) (lf 135252279214136) (lf 827427) (lf 827427)) (lf 2089211)) (node (node (lf 15503646887) (lf 1144030862041055248) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 1130522267014070342) (lf 110514274869385) (lf 110514274869385)) (lf 13282160193960349040712) (lf 3457327)) (node (node (lf 1974447) (lf 116561118134336) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 9003074032256896827400) (lf 46734814781461) (lf 46734814781461)) (lf 140203907735787) (lf 3342709)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 138552156323916) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 91268860657676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175194345)) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 2056383) (lf 7379562420672666271798) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 6789149506826970382372) (lf 1827019) (lf 1827019)) (lf 140204310421687)) (node (node (lf 237595) (lf 1135039058432458864) (lf 237595) (lf 237595)) (node (lf 125908377247941) (lf 1130533258775068692) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 129757942218856) (lf 7852597349) (lf 7852597349)) (lf 140204310388959)) (node (node (lf 1044936279761125512) (lf 98967589650476) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7315497029) (lf 1130537662727225452) (lf 7315497029) (lf 7315497029)) (lf 9150666052579048063176) (lf 3195205))) (node (node (node (lf 2483200005) (lf 116559171977232) (lf 2483200005) (lf 2483200005)) (node (lf 6936804533563976614036) (lf 136355548954736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 8560027918612425900046) (lf 119311441649815) (lf 119311441649815)) (lf 66528305913909)) (node (node (lf 774704907278172292) (lf 1008913530458210348) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559221) (lf 8855446071655795523656) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 107763145932836) (lf 15101305037) (lf 15101305037)) (lf 66528440295481)) (node (node (lf 1826959) (lf 14362001424) (lf 1826959) (lf 1826959)) (node (lf 1035945575462789314) (lf 1130504672546062372) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443547813) (lf 3178761)) (node (node (lf 11611234469) (lf 116559910174766) (lf 11611234469) (lf 11611234469)) (node (lf 581647) (lf 6124994647185017716744) (lf 581647) (lf 581647)) (lf 139104396091627) (lf 3424599))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418967) (lf 8264961094718503436332) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 6125057704176870785044) (lf 53332287348809) (lf 53332287348809)) (lf 139104664461493)) (node (node (lf 10134659219) (lf 1135006073083625524) (lf 10134659219) (lf 10134659219)) (node (lf 1581247) (lf 1130485978969063432) (lf 1581247) (lf 1581247)) (node (lf 17114603743) (lf 118758396592166) (lf 17114603743) (lf 17114603743)) (lf 136905641107641)) (node (node (lf 15369347237) (lf 864791188308672528) (lf 15369347237) (lf 15369347237)) (node (lf 5973286981) (lf 1130533261190987832) (lf 5973286981) (lf 5973286981)) (lf 15638257831) (lf 3260709)) (node (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (node (lf 6510157841) (lf 8707745983091911983112) (lf 6510157841) (lf 6510157841)) (lf 9298240007368016167084) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 136901614297269) (lf 9371765740242601426990) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 7305649325995941199894) (lf 136903762026697) (lf 136903762026697)) (lf 69826975260759)) (node (node (lf 117110136348821) (lf 918844288233209928) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581245) (lf 1130512367516958732) (lf 1581245) (lf 1581245)) (node (lf 1925349) (lf 9076843027138708570180) (lf 1925349) (lf 1925349)) (lf 14020088513050675347516)) (node (node (lf 8486322024707295297670) (lf 1144050653250650128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 1130537660177088582) (lf 128107668906181) (lf 128107668906181)) (lf 136905372803303) (lf 3424567)) (node (node (lf 16174817453) (lf 136352327729216) (lf 16174817453) (lf 16174817453)) (node (lf 64327403610133) (lf 135249057988616) (lf 64327403610133) (lf 64327403610133)) (lf 140203907735727) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 1597456) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593337364) (lf 131955623329876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 8707908114877520871436) (lf 65426915254343) (lf 65426915254343)) (lf 16577896691)) (node (node (lf 15944059559941) (lf 918841536836894748) (lf 15944059559941) (lf 15944059559941)) (node (lf 1126004373065187498) (lf 9371846809433940754486) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 91270471270436) (lf 2056395) (lf 2056395)) (lf 135805189939383)) (node (node (lf 10478164998020038606860) (lf 1144050655733727352) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7822338331541218279556) (lf 16845537300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 130857722298476) (lf 7315693605) (lf 7315693605)) (lf 1148555360443547838)) (node (node (lf 11611234443) (lf 112161729380396) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 16846274670) (lf 130305886871749) (lf 130305886871749)) (lf 16040943787) (lf 3162439))) (node (node (node (lf 10000343173) (lf 131952334995472) (lf 10000343173) (lf 10000343173)) (node (lf 9002857884217955877012) (lf 139654620758136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 90169483231246) (lf 135804653068487) (lf 135804653068487)) (lf 139104933028083)) (node (node (lf 918828892453707908) (lf 864786796906020910) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16980091061) (lf 9372062992111659581512) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 9002902910864219226148) (lf 16980353237) (lf 16980353237)) (lf 66528305946681)) (node (node (lf 1843393) (lf 16912449552) (lf 1843393) (lf 1843393)) (node (lf 1035945575395639430) (lf 1130512369261789222) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449944167) (lf 3326217)) (node (node (lf 12684992677) (lf 136351119769646) (lf 12684992677) (lf 12684992677)) (node (lf 925773) (lf 8707538817509052563464) (lf 925773) (lf 925773)) (lf 139104127639725) (lf 3440987))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925142) (lf 7822320301741961707564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7969732111551181389844) (lf 66526963769429) (lf 66526963769429)) (lf 9298276040563618513076)) (node (node (lf 14161207443) (lf 918834390481076278) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 1130512367248523272) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 8560172056890246201400) (lf 2089183) (lf 2089183)) (lf 1121531563521802424)) (node (node (lf 125906229502117) (lf 1135012667535654928) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 16845832248) (lf 48933166948361) (lf 48933166948361)) (lf 16577781959) (lf 3260711)) (node (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 8707754990291166740488) (lf 5839167571) (lf 5839167571)) (lf 9298240007367613317292) (lf 3309929))) (node (node (node (lf 1188989884648439812) (lf 15033720928) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516157) (lf 8265060175009817395246) (lf 516157) (lf 516157)) (node (lf 1117012018962530504) (lf 91269531746326) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 69826975031351)) (node (node (lf 954862087519248530) (lf 1117004870861127756) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 680003) (lf 16845471756) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 134153572876356) (lf 1925351) (lf 1925351)) (lf 139104664527037)) (node (node (lf 1908903) (lf 100066027552796) (lf 1908903) (lf 1908903)) (node (lf 1044953874296258756) (lf 1130533263338471512) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16712016103) (lf 3359035)) (node (node (lf 3691421747) (lf 116561655005256) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 78074720927756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372026984762366017710) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 6789140486433576091660) (lf 134704738771141) (lf 134704738771141)) (lf 1974385)) (node (node (lf 109960357789828) (lf 16107724912) (lf 109960357789828) (lf 109960357789828)) (node (lf 94905178124558540946620442) (lf 7379562419573154644020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 118757322850326) (lf 778267) (lf 778267)) (lf 140204444672231)) (node (node (lf 12282159251) (lf 1135023665269669972) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 16845488142) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 130855172161606) (lf 1925315) (lf 1925315)) (lf 9335178535360133824700)) (node (node (lf 1351817) (lf 117658213859356) (lf 1351817) (lf 1351817)) (node (lf 1044953874296242312) (lf 16846094424) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 136904835899593) (lf 3408193))) (node (node (node (lf 872488965) (lf 98966985670672) (lf 872488965) (lf 872488965)) (node (lf 134702322573477) (lf 136353804124246) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151174) (lf 6051207674188580175886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16309182643)) (node (node (lf 81000833945388945089052676) (lf 1135014318951071772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8389140541) (lf 8855446067257749012544) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 9002839860469435924516) (lf 6510321693) (lf 6510321693)) (lf 9372063017957162926262)) (node (node (lf 12684861581) (lf 11677319184) (lf 12684861581) (lf 12684861581)) (node (lf 5839069255) (lf 1130522263792844822) (lf 5839069255) (lf 5839069255)) (lf 16443580645) (lf 3195139)) (node (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 76974940848136) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 68726792478765) (lf 3244369))) (node (node (node (lf 11074183301) (lf 139648916504592) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508503) (lf 9298059818845317169180) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 107761669537806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104933028069)) (node (node (lf 95667109314694) (lf 1144009973803499566) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564735) (lf 9371909876321398472788) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8707908128071660404772) (lf 6510338135) (lf 6510338135)) (lf 136905775554777)) (node (node (lf 1368227) (lf 819750793317302288) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 1130537658029604902) (lf 40136939708425) (lf 40136939708425)) (lf 7449927719) (lf 3391773)) (node (node (lf 103915460010125) (lf 109963242962996) (lf 103915460010125) (lf 103915460010125)) (node (lf 925793) (lf 8707610875103090622472) (lf 925793) (lf 925793)) (lf 139104396091597) (lf 3490145))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558581) (lf 8855446056262632734764) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 7305793440084505690132) (lf 119311441764553) (lf 119311441764553)) (lf 2023543)) (node (node (lf 46731190509573) (lf 1135007172595253302) (lf 46731190509573) (lf 46731190509573)) (node (lf 1441187619047702584) (lf 1130537656016338952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095064) (lf 127555697705016) (lf 123709958095064) (lf 123709958095064)) (lf 1024123)) (node (node (lf 10847144912192639614982) (lf 1135019264605519888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 1130534361507938372) (lf 57730333745161) (lf 57730333745161)) (lf 66528037642313) (lf 3457325)) (node (node (lf 1433773) (lf 139650191573046) (lf 1433773) (lf 1433773)) (node (lf 14430134419) (lf 9076842994153359736840) (lf 14430134419) (lf 14430134419)) (lf 8523735147) (lf 3195253)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 31339638579221) (lf 123158993305676) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 8560027917512914272268) (lf 121510330671253) (lf 121510330671253)) (lf 7584194665)) (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (node (lf 2056381) (lf 9150485879449511854132) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 130851950936086) (lf 1810635) (lf 1810635)) (lf 136905775440055)) (node (node (lf 14429905047) (lf 1080987068958376032) (lf 14429905047) (lf 14429905047)) (node (lf 125907840344261) (lf 1130512368053829652) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 129756868477016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 14093884496544902398014)) (node (node (lf 1908921) (lf 138548935098396) (lf 1908921) (lf 1908921)) (node (lf 13758980235) (lf 1130538761970434152) (lf 13758980235) (lf 13758980235)) (lf 16712081641) (lf 3522881))) (node (node (node (lf 1409392645) (lf 109962102112272) (lf 1409392645) (lf 1409392645)) (node (lf 134702859460773) (lf 136354475212896) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 7231862345302922264590) (lf 119311441748119) (lf 119311441748119)) (lf 68727329415221)) (node (node (lf 95118293049477) (lf 954857689941966892) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009373) (lf 9150548940839411433544) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 7969876235535350530084) (lf 6241755165) (lf 6241755165)) (lf 66528440393817)) (node (node (lf 1564823) (lf 13422362640) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 1130537656955863062) (lf 127008023060679) (lf 127008023060679)) (lf 15906676933) (lf 3449251)) (node (node (lf 11068532857727317475340) (lf 105564793733166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 7231790284410349322248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722466349) (lf 3539285))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669491) (lf 8855446047466539712540) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 127552879132686) (lf 53332287348821) (lf 53332287348821)) (lf 136905641205941)) (node (node (lf 1140957193) (lf 963869287243235380) (lf 1140957193) (lf 1140957193)) (node (lf 4228309039) (lf 9298240000213807661152) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 127554355527716) (lf 8523604055) (lf 8523604055)) (lf 136905775325369)) (node (node (lf 10773348923200854310916) (lf 954862082686615568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745223) (lf 1130512370469748792) (lf 57730333745223) (lf 57730333745223)) (lf 16040927463) (lf 3522845)) (node (node (lf 61027123585063) (lf 131953475846196) (lf 61027123585063) (lf 61027123585063)) (node (lf 7584096333) (lf 101164197019656) (lf 7584096333) (lf 7584096333)) (lf 130307497500845) (lf 3195235))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (node (lf 1405189058262908980) (lf 7379517380278345973806) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 136903762043081) (lf 118757188632596) (lf 136903762043081) (lf 136903762043081)) (lf 69827109511255)) (node (node (lf 117110136283283) (lf 1008911880586788928) (lf 117110136283283) (lf 117110136283283)) (node (lf 175926223028280) (lf 1130494775330652172) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 7969885260326791331908) (lf 942183) (lf 942183)) (lf 2056435)) (node (node (lf 15503515783) (lf 1117024657037197328) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906183) (lf 1130531063107223622) (lf 128107668906183) (lf 128107668906183)) (lf 13282196222757368004680) (lf 3391797)) (node (node (lf 16174817455) (lf 117660629778496) (lf 16174817455) (lf 16174817455)) (node (lf 51133264076869) (lf 129751499767816) (lf 51133264076869) (lf 51133264076869)) (lf 132507192090799) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 286736) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 139651667968076) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 101164465455116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175177961)) (node (node (lf 909820592747806859) (lf 17046683715) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1466539) (lf 7896107283534492270646) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 7305658340891777351716) (lf 2056415) (lf 2056415)) (lf 140204310323415)) (node (node (lf 1286173) (lf 1135039060579942512) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 1130534358286712852) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 130857453863016) (lf 7047258181) (lf 7047258181)) (lf 140204310388927)) (node (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 16846258284) (lf 5167947789) (lf 5167947789)) (lf 7449976939) (lf 3227973))) (node (node (node (lf 4630683653) (lf 116561319460880) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 8781388847497343172622) (lf 135804250415255) (lf 135804250415255)) (lf 68727329300565)) (node (node (lf 918820095354028164) (lf 1135001675037114412) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16980123837) (lf 9298239987019668127816) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 7969885242734605287460) (lf 16980386013) (lf 16980386013)) (lf 66528440164409)) (node (node (lf 122058542596238) (lf 15033171984) (lf 122058542596238) (lf 122058542596238)) (node (lf 963880284776317062) (lf 16845668388) (lf 963880284776317062) (lf 963880284776317062)) (lf 15369543845) (lf 3211529)) (node (node (lf 11611234445) (lf 117659421818926) (lf 11611234445) (lf 11611234445)) (node (lf 909327) (lf 7231799291609604079624) (lf 909327) (lf 909327)) (lf 132507057873101) (lf 3490135))) (node (node (node (lf 1543626759) (lf 12080144436) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 8265006130714777223212) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 6789140490831622602772) (lf 66526963769431) (lf 66526963769431)) (lf 139104664330421)) (node (node (lf 12013707411) (lf 1144013272338382900) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 1130494775062216712) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 8707908129171172032550) (lf 1843423) (lf 1843423)) (lf 136904835801273)) (node (node (lf 12148056197) (lf 954863182198259728) (lf 12148056197) (lf 12148056197)) (node (lf 7047028805) (lf 1130534360702631992) (lf 7047028805) (lf 7047028805)) (lf 16577847527) (lf 3309861)) (node (node (lf 11745452175) (lf 105565330604086) (lf 11745452175) (lf 11745452175)) (node (lf 7584096273) (lf 9076680864566774104072) (lf 7584096273) (lf 7584096273)) (lf 8855504637150434525356) (lf 3178857))) (node (node (node (lf 1188959098322862084) (lf 14362632278) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16711622839) (lf 7822320302841473335342) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 8560027923010472411158) (lf 136904298930377) (lf 136904298930377)) (lf 69826975260727)) (node (node (lf 117110136283269) (lf 954875282128011340) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581241) (lf 1130533258238197772) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885)) (lf 14020088513050675216444)) (node (node (lf 1368229) (lf 94568469331996) (lf 1368229) (lf 1368229)) (node (lf 119310502109321) (lf 1130538759688732742) (lf 119310502109321) (lf 119310502109321)) (lf 132506789404873) (lf 3178809)) (node (node (lf 1974465) (lf 138551351017536) (lf 1974465) (lf 1974465)) (node (lf 51132995510293) (lf 6051171644292049518604) (lf 51132995510293) (lf 51132995510293)) (lf 140203773485231) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 89620666875920) (lf 1335443) (lf 1335443)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 127552744914956) (lf 48934106488855) (lf 48934106488855)) (lf 16443662547)) (node (node (lf 24740957921293) (lf 1008895937198424092) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548349) (lf 9150548930943806783542) (lf 1548349) (lf 1548349)) (node (lf 1126021967398977738) (lf 7231952429390097743908) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 9372063017957968363734)) (node (node (lf 85837127663780156267462668) (lf 1144052854756982908) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 1130494776001740822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 135255768875116) (lf 7852564549) (lf 7852564549)) (lf 1148555359906676926)) (node (node (lf 15772000427) (lf 116559775957036) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1130538762775740532) (lf 112713566560397) (lf 112713566560397)) (lf 15772246187) (lf 3211591))) (node (node (node (lf 13221568645) (lf 131954482479120) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424645268) (lf 139654889193596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 7305739393590442262542) (lf 135804116066455) (lf 135804116066455)) (lf 136905641320661)) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 12684992669) (lf 9372081006510169096264) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 108862657576996) (lf 14832803997) (lf 14832803997)) (lf 66527500640313)) (node (node (lf 15033958556) (lf 17046683664) (lf 15033958556) (lf 15033958556)) (node (lf 1646665) (lf 1130522264866586662) (lf 1646665) (lf 1646665)) (lf 7986815079) (lf 3195149)) (node (node (lf 11611185293) (lf 138550143057966) (lf 11611185293) (lf 11611185293)) (node (lf 630801) (lf 82472499068936) (lf 630801) (lf 630801)) (lf 130307900154029) (lf 3490139))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 9076626847213796245654) (lf 8855337969871575646252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 8560027921910960783380) (lf 66526963769417) (lf 66526963769417)) (lf 9298276040563618382004)) (node (node (lf 945853788350218387) (lf 963870386754863158) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564847) (lf 1130522262853320712) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 107764488110136) (lf 1843297) (lf 1843297)) (lf 9187586568371679461560)) (node (node (lf 8412526040113556504708) (lf 1144019866924613648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1130512371275055172) (lf 57729259970569) (lf 57729259970569)) (lf 16577781927) (lf 3309863)) (node (node (lf 16040452239) (lf 123157516910646) (lf 16040452239) (lf 16040452239)) (node (lf 14430150867) (lf 108860778528776) (lf 14430150867) (lf 14430150867)) (lf 1957999) (lf 3342697))) (node (node (node (lf 1188989885118226438) (lf 15033172035) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 499755) (lf 8855446057362144362542) (lf 499755) (lf 499755)) (node (lf 1117015867454554312) (lf 101165136543766) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 113038991888536552793096246)) (node (node (lf 954862087049461892) (lf 1135019269370642508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 1130494775464869902) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 118760544075846) (lf 1990887) (lf 1990887)) (lf 1139548161054703836)) (node (node (lf 12416508041) (lf 105563585773596) (lf 12416508041) (lf 12416508041)) (node (lf 972888033719779464) (lf 1130534362850115672) (lf 972888033719779464) (lf 972888033719779464)) (lf 15638257865) (lf 3391803)) (node (node (lf 12282405043) (lf 117661166649416) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 6051198665889813790732) (lf 119311307530389) (lf 119311307530389)) (lf 1080995317913796782) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p22275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41270bc55306020dbc70b4e6385f6092470f8e451c6b38d43d14e6180aa01f272fc05300f939763ca87fb0e6e01f272dc3a5063d39661d1839f093d37460e580c6881b0c042a8836f08191fce340850e8f9f01542a447998f061fca37ec7fb0f9e13c22e9c5d30bae1bf46e8472d8e5a1e6272bc08b018d39560208121011a06dc05a4ded8286014c040c54b1bd901fe2cc85d6800301fc00080809ca70be4016830a9ca316642ff4e4f8c22153c2ff4e4d8836392e12081129b1718446c54e4385fe390a0d1c1a30539379e6f387949c9300b47154e478286152c12481669c8701247214e45828615340b34e4386ea0c82720c1430486059c3ac87f90e6a01fa2a4c2fb0a92107419647df8fbe1d8271fc2430d76085c6e58e1a9c7b001c00b8533080e0c8271dc1211c73001c009840901f538de0e181b7053938d63e0875e9c6712541d34e318a2615ba717c5570d5214143024e2d9bb21f5a715c2f90a3e0fc4185496f8246197a224c96f0bc225d2223c447092611226c3c0731b0d38a61ef84449c4f1874299850e9c4b0fcc1854e238a66101c6f14d2d85fe34b2001c051020a000c03e4df1808204846f84e218492386a3efc7830fbe15aa70fc549084a0cb270ece0b00aa1f7403e873b8f821cea130c55d00ce0cea12fc25f052209826e7c1411b9d386e0a18e149c33050c12281671bca15c270bc4350675254e0a1816512a601f270ac54300b6059a19ac3010669384e0a180d30486059c0828e118eba1d0e3f187429c1f01b419c423f82ae03dc11dc23f051608ea332c4330669197e06a80f88bbb199427b865e8bb3177427a85d8900b0a3c144871e8fcb1b9c25680a31b8216c40d888050ecf1f943b34e0d87960efc5084e0b8a8215ba704c53702bd381e201849e9c0b022c05a4e038c3a1972700c5330cb937fe17f853702be03ac07a8023015a0c8a6fec2d904b11db60e986e90ed937ee3c187de9bf303d411c46a7811602e2351c6a309fe1a9a6fbc14702eb157c0ba4df5818e067404581c88eeb1fdc3ba4df38d421a7c12b84429be3022c05b43e187c218a23f3c7fb0fcd37be0a4819d0045053e290814e9bdb09140b34deb802a143a0a7c02b029d1fa617d805f06591d563aa87e30fd137a60a3855b0a1d254e3018734885f037421783e88ea71d4c4a98631129d1d4e319863512d5053e0a0834d00a6053c03d87531bcf1fec39b4de58c061f5a3d4c7c10f51200e3ce87f90e690fee1fd87ad90061fdc3d64de385fe0ddc01f83209bc3143c3778623093d377e1ba85948feb0b2c17446c190061b04397c72f0fe9377617c83089bb71d446ecc7f90f39375e0a0814e8deb1b9c37a4dd580c6021a30fc6ef0c3d374e17c851706ae0c226e8c1b90539187e30f849e9b9f084c28c803502a1373628b835b0add372e13787590ff21dda6e4c6570e05371e06a80fa817b1374171871e817702ec00480bc9b7f36fc2704dc589760c341d44dc38dda136434d871c9b4b0b2c6d246538ca6190c287470b8dd219bc3854dc1856216c437c4dbf85da36f63e387c90f191c1637682d709aa1c742ab82b7096e1c142cc81009b7713546dcc6ed05ae1c7a6dbc4c10e09040637587030e0a1874296850e81fb03f400581008e53012418e4727800a1ca43934db58b360e426d9c019011e044c21d849e867b01c419e4db18dda1a0438e84930c5136be40587c2867b0c0421f855d067936b6294831a9b5714640a7440d88660cea200c401081a127a6d4c1ff04b5369e02480fe9b4b0a9c1764da39b261de26d0c7f90fad367e06a81129b3b0a8c69347218dda1c823bdc7e30ef5366e1ef849e8fd70dac6c8472d8e5a1faa6cccd930fb1365e29b804b063d36563e087989b271fec3a94d918aa636326c7c13b12ed1ee63f187b8866f0c0419b4d8d86020ce26c3c3011b0d362e2cc85fa9b131bb40ba855b0abe1c826c3c561067136160a381749b0704ec4bf4d81822e04fa6bfc1a11afb0e3c04b4d7b81e603b40114d798a0a19726bbc4bb082935d6180833c9ae7051c2b081748e831fbc3a047e18fde1f826b8c61d0cb535be25a83a89adb12dc15e8d6b8dd61c126b4c7fb0f291ec640687b08ecb20043b247b78f921eda3b8c7990f821d5a3a4c7710fee1d226b3c5930dc11c6e376871a9acb1e543fd87d89ac718cc15686f69ac31dc43fb88029abf15442ca4d5d89e61a826adc4ff0a0a17ea6acc4f309ea17ea6abc2ef100d35562ab86a09a7f0abc69f4d5390161ff26a4c2ab1a91354631989c69a9f05240a5829c9a4f1ba42f08d269a9b0e3c24f4d4b8dd60b042e887069a5f1b9c6974d498dce12c431986f69a8f1e1c3a3c8010e8d351669b82e88edf20043b74d4386060c1424f4d41899a0f742144d3f896216b437c4d3d83fe34ea523c2a7054a291a69dc19b05720a7269cc1150962046a69bc7ff0f0d34d613689c69a670ae40a981c89a630b2c1648a6e9a5f12c437b4d2d8a660c823e6c7510c071fe43ac46018c0213f4301478f85d21cce399878e8e4b1c943e684f08edb1db4388481183a61db640887e50ed91da640687689a570f7c20b4d2982ae06523ffc8010ffd202e406880a9a4f0b3426887111a4b0bb43a6c80b101a1e12398c2cb05e30a9408a82ed013e1e3408e82ef8e621d3213ec2f104fa0bba691c38d074d) (q (ReplayFast.packedGroup 6 0x308c01e892f07963a2c2b68c2f0a2215c6204832084c3016c03382611cf230ec61b860d1b82063461641239d6200bc5fb818d0f4e015c1da8cb9192e32842a18e6b0c061f5c49780cb079632ec605402f805e048c61580651bfe060c71a412397ee00bc613857102463abc70e8e43184630c42a68193185a0c9c70941239c6a30d4713806704c239e42a18e23187630dc61c82490d5a183428a87df1c3500be0bd81911d62048c0c6802e8247325c1a58c9a805f3ac42b88cad1c4600fc5fb8087005e32dc1e28e63024632b471d823b1ce6316a091cccb069632f2017ce6318ee090c02b8cad019602240178123125500be0a18e630476316c069802f103624a439382170eb61fbc65e41238026102471c80ff024607fc11b4cb7981e0d2c60545718ae2064465b45718ae23aa601f8ea89d6f153402e8e6b1c7e1d6c3018c391ad21f5c7118c2f006e3a2c1de8dd29cfb327c62b8ca5194632a41854e198402037a6f9c5510d8a39f2658c20501bd31d620a849907511e9e1da8c748ae71e9c3cb45719c32019c6f98cb1195e0d5c66044e98ae613a42b84eb58fae15a2759c4111a593ac603383369953333465486b31949370635a8dc09d5f019c6f94ea5878220ea74ac4dd026d31de63b834b18e92fde0c88bf69c3b30c41a08c2e97ef375401d803f004a002c031811304823a5470e8c3518622fdc6178e1f0f26180c722817b1855387674a80631baa00fc01d8e1d076a3a92756c0cb02f63012752cc0b019624ba74ac063066d387619b8cad9c3a32e41ab8cac99630d841aa8cb0997715b47458513195a34f465d47a98f521f72745c5170ad939e62ac833a9cc732941a58ca09c6b30d41a58c309c4f30d41ab8c2e9c4b38d47224e1f872e374a70ec34b068232c2666c6b70d7e3332703c5890d961b44314850e996f381c65b834b1981386670c8cb7068232ba70cc355069232b262dcc5f0696316a6efc5431bbd381e1b08349197137fe2b0833a9be7154c19d4ddf8d7e0c2a2e9c52d0ba536ce0088db29b97350c7034dc98abe37ca6e0c5431c31254e02989529b770d4c70e4dab828a37fa6c4c5431d49360e0298dca8fcb0ac43f24d63828e362269fc6f1093d20361a78e949003014c74544ed80b613b23fdc2ff1c4d1fe602f8e628fe30bec70f47ef80be39e23f1c1411b551f563738dc08fa71bac6e447058e0a36ea385c4cf0e151f462948dde8f9304f46c1411b822a046a37dc6e70df505460a08150823b045408e411f822a047a08cc11502310cb617d832c82cb050c0b2470d8dd21c32389c6e90e251c3e374870e8f8f1b9c69f47c18dce358a37bc6e70ded1be637386f88e231ba4388479186b638923a7c7910e9d1dfe3e4877e8f071f243e3473d8f061cf2395c7c10e551e8e3e087a28e4720043914489901a12223b9c80d0ee51efe3f187f08f4f1fbc3d3473f8ff61cfa002c7f9000913c63ea84f08f771f4c27847818fa213c2244c7bb09111dfe3df8488850f1e0414347238efe0a1a002c72300091cae39580049d47156419a4e4580be3912130c30104c11f3e1a887ce9c1f0c047074e09828a38221f0c6ef07c110be182842e900b13544024db5860636d26dbc6eb1b6d1ca617f87289b5b0bfc6d646298dde18a20d2c14903491c6637687188e3b1bb438e471f8dda1c7a1c8c3030721057e0a2815e863b0bfc18e432385fe0c8a2d0c6f10b411c0e37587028e031bac38046ff8dd61bfa19dc301067508260a5820887d30c141f447078dd61c1a697c2b31a5d0c7e17f831e86370bfc18d4e8d8aba3a326e1c2dd1b8502f637680bc9ae701cc6b94d9785fe365a6a5c4c11a9525be14b829304b508c6118896e9c2b04946e3430b86b60c2a0b3c54302863a8c0b34e1180b6050c7328e111c293aae2ae8d8c9d53019c0434ea780ce3632712c0371c49396e2ac8d8c9c9b14fc7518e209b430dc4180843304c11d662a087591b42382a69ec52f1cb51ed616c8d3c8f3b082c07f47618f061d823acc14305f61d643ce81671c9a0cb23d2c03d1ba91e561c783ac87ef002406343ed9bca15b21c5c5570b32143a185c0371b9a35947124309806e0bec3ad87610ff61e0c3ca87a506120c2c19683f707da13341c584890f6a10a2752c6b501023a8e6f2856e8ccb15743324e2585f2145c7124ea1805a01f274fcd4705cd1ef617d87bc9c0f187c24f80dd07d1103e2078e069d3b0aec09f4e9b85f20c2a743c6d51d0d3a660a181669cd7050c2a18e6a9d2f0af414e417580de051c12b81749d2b145435c8e0a8fef00a403e47bd883e0cb23dac7b50fee1ef2749c08f093d3a460368d749d1f0c3423d4dfb8e7a37ec2b64e1780e2385a1ffc3ff093d3a361808071087e0cea709c05b1c253a2e10b86b11b953a2628f83f90c75372e1228dcb01013a1e203847c9c8714a472147ed8ec218ec3c187ec9d0b00fc0434e438812390a3bec80d0efa0a1a741c1d905393a0615c823c9cff0aec14e4e7d8c3a1a7a73dc5050bfd39e61218e449cef00f404343398602154c1b983388f3319fc3cc87609ceb102c23f4e73842e24a2734c05f1cd139c6348844686430bfc1904e6f89ea17fa736c03b010d13b627684e91cd7090c0b34e5b85fe011472d422b8456088414e4e698a9238d4040c1430101165e2cb85b29ccf106c3514e6581a6) (ReplayFast.packedGroup 6 0xfb61f681649e3b090c0b347718a4600e43b84deb802e37aa3b8cddd0ee2375a744c92901d2248a728c6131ca11cb63968e889ca3156c0ee8e509e37155c2ff4f19807a03ea3e6c7cd1bad3c5e20386609e2b144c2b64f1389620acc37c478b8ece1e2a788c54d1c253c3e3b88ddc9c9f16647274d799af2175277ac0471de9318602a8c609e1b01541964f0b8a7e1acc2b74f0989fa176a401c41d100501e6067807880ef014403b4f078a4e1b442ca4f0587360d7c6ee4f039bba379c03d4e6580a239923e9c4bd057a1f4a780c0a502393bfe2db85c30a1d396e2528e5a9dfb136c348810f08891dd63ba87889df71bc42cd849e9df30424086802284ff171c26083df08ce0c3413f84131a46194a77bc44708960f7c23f4ef584663b72779c2ff06060e9a778c5c10b6a143a777c6450caa143a3b6c19901821db2776c4ff09e619823b6c2d30bd61db2775c0ad00453ba62e383ae9983129c773457785a2330213fc577065e0df20d9c0b1025506be0d9827f035d3b9e157809f02393b961ac835717d13b8e5ec836519ed3b8625f86491dbf0b0c381408f811e127a75fc4c51d7d3b061518ec09dbb14d40af4edb8d12136438e4ed987ba122276ac16904bd2a662fa8ed495032a64547826b15012a66136826715313b5e26a8ed585c21c7a769c74d0e1d3b460bc81e4902317ac40887128f8312943e04ecf83321f9206fc3e701bd3b3615b8d6a9d97127414e4ec9895a1be2763c62307d13b16345871c9d871da40e94cc189963302760c19903613afe1618d6a8fab12b43ea4ebd82060f7422984289d77192c381407f8a5a01fa75cc66704c505c60b88dfc9d6f1cac3dd45b98b8a16e42874eb3859a38762678e1c9d5f0b343874e1f89a2387a666c80919993ab615686390ded377e1608dde9d2f054c11a4e7d8bc61c4273dc495075939e669b86f69ce714bc190477f8efe201a735cd450ded398e0b582589cb70ba472acd370df1393620b8e4b89320eb271cc4b70e0535861568d610ded377e25b8dde9c6b14cc18f4e2790161c423d7c74f0f5d387e2f087109c3b19bc3874e1b82a608da70ac3df088537ee070823a951318c43198a889bbf17246b54dd18aba0cd26dac5eb0e2135866b0821c9b57203c3ff87c09b4712a431886f69b0b13446614ccd8c6234ba665cd530ded332633e870e99870b44660c6710e1d32f60fe877c902703a408f47b78f6e204a63dc55d1d4d2f1620585dc977301c419b4bb598f62ee402f805d17692ee663d8bc500b62ee263dc05100a6015463d480380a60d442a6807d10060cb265dc3731d5d30e661e8215187132e62a68164996f198432d81ff1d2d32d606b82089967326414e4c0980d63022657c2e309ba1c72656c4d50e3932a60368e5a82470fe4091430984820c2474c4ca784160542652c4ff1cf531de29b8c768f3b148c3ce46218c420822651c3bb145915c61b485709943145435d80291b75327e29b804b0645023e0478db4993b1e1c1754c618a820d4c015851918c1326e0d2829c993316740d24c978a0a13d43304c95819e000263bc04b064131866fd807a98bf00241c84431886210ac24f4c5d85ee04fa62dcdab016931660248eb2986f14a461b47eb80e61faa61ec2151879315e0388d9098ab148c6ee4c3d8a42054261dc38d0b4130e66d1826e986f0dac18f4c35836a0a72619cddd1aca15b2618c05b04863a62617c4f31b1930b62918dd70ee23a6a19cc067067130ae0338d90984f01840434c2383be031a607c1df1cad1e7601c8e9b02a20fac3ce4c0d8a8605921d8c0530fed0eae1d5848f0761302e3018c0b1c8a00647254c0b8a9a017c3018dd102c930260f1855b1b0910163ec8d69077e374a1ffc40507fd1ef602e87bc850f1d9c143402f82f600ba603c121047530162ce8bff811a069259ac2dd0539205e25b86fe8f4f15646ba479180b639aa118c4890e89034628b8e4c805f0644017405788ae24d2017cccf187a03440178c9d031a1e44655854300ae0cfc73586030fae0ed41188cc506e232fa118c6bf04611e461b687a681a330f40688c78846315bc28b8cb481a31e9c068818d005e020c042833f06e20db440b8c95194a2cd464f8ca300b2145c3c880d50226090416d816719521ae412a8ca70462395414e4791994a150c6518c9f18ae39f43c8830b0aba1e4c35586b90c06329c74c861d04821a9240bcccf193a016440b8caf0a2e362419e8cc2902f150c02c86bf196a145c5fb830b1b12090408980d5067a3182068c0d10f4f0ed465f40d1831a00bc042808306e20db4180833f01a2035408982410f4e205c6028c0f181a301c02c8bf6902f032c1cb80d5103224c440b802297ef145c35f8166902f0e3c6e28e1507510346017836d06e2034462a8c5d18ae2ffc62c8c5f0a86098435f8d690fb23732068c02f06da0dc40688c95194a150c19e8e7c81a300bc1b68371010603440658ead181e30346ef8c0881a3206c40b8bf7193232bc6068cc100b2150c01b808904c21e4c30180051d3203447254bf78f4e0edc6ba833d0a761564666830b19911e9e1db8d750ab232ca017c17b005d03be07780de8e4f145435d856e84c300cc70f41238a3e3a6a017c191024630d45fb802f184e30ac1308c310a86016c0c68c2d1cd61d7c3d1832d083e30cc30187d71d6e))) (q (ReplayFast.packedGroup 6 0x8a7d4c68b195d3e9632d823a9efb28bc13589de9ef7351c1764df9861a0eaa38bc2bb1bf1089e0ee8f39146507764e68a3303ba089c05e871703f20a9c5388f7d05d91c5e65787170dda07e40ff82b91ef60a727bbc2b9046e08e40ae81251a86143a113ca33044e02f27b9c0f5027d358e0ba8d6300d63a52737c4f31cdd089e51989cd043e07741134c099812358c037813689fb3b245308f7709f939e631586510dee12a45644227844e161c3278fa50d1607e453882a702ba0bb43c387ff1ee629062e78f54844f07e42c984dd05c632bc6d882270dc611d465786890aae0b8c6d884dd05721bb42ff819f0b3604fc14e820107d2127c09283a382a608ea113c6890aae0ae43768d4f054e18ac32886c7044e143c4608d431b4a128473c422785721bb42cc819f0b360a745208201044e0fa40e4849f07463e0a0eec1dd017a28ca794c30f1f0539fe14b828d046d298e06180228e2b18ac3288a6283bb28cc4e6821f05c217e47d48f29195e1c547d684f709f213ec7d88e7f0d4a3ecc29885250476077c0ee8195010a1bb409f8137024a3eba7d9c1590b163d5273fc2e103b239fa7d8c4fb09f213dc38a85f905c21bb429a852703be07740ec8195010a39fc352813f026e130c7d7cef90876353273fc6ed03fe39fa7d6c5f70bf20b843768fad0406076473f4629840618a2531c6f50dee16b42548a629e5328cc4e6821f1e511cb63968036916b22cc45a850e9e5317dc0f38faf0baa14b429885250dc608ec7d2846f0d16077c0ee81951e523a527d7c2e11b623ea42fb85f91f5a161c32781591ea93eb61e58fab921a243c2874fa983ce0f2c7d3cac30fca299a6d8c2030c8236c2520cf8314820c8a7d2c64f0db53e8e376871d093e0fa4198842d06f9087e10f89f09f0312ec1868f5d08253b0e7618744843f28cc4e68f811f3e087a7b4c4c302553a3e15d84c31a9e350c28782030c460a7469f849e94d318ac11e4a558d323da2525c1a1004529067c18007007e35d41c244fd95821f54531421f854e28cc4e68f8103e6099479c827304f229c417387870e8e1ffc520821f14960c341d580991c92262210fca4104e6063413c859114aa0b8c2618ef305761bb46a784dd0e4229a410f829d1a7e0eb427e80ad034934fe1c6838f0349087e14b8c3b043d29a62ae869707023a3c1c244fd89fa14143908d3f0d4a10b421c838494ab29042618ef30576164437685ed0be23e941718d4f043e0a72520c2a704ca09cc53882e70f0e1d1c13c8ac514d229045248f5714a929a62c884dd05c629a405e4db381721a9c6d9813694d31bb42f685f11f45292e5348f57149529460d081e49497294479a8a4a9f4b30140d280950759087e111821f04063d542874fa38576353c07a84bf0256350c602829d043e080c189850e94e30b2c5384a55854e295453082c914823272562ca690fca09f45628ac10f0e1ffc79a4a69854e29a452a8a630592351479a4fa19a8e09f2520c7ff0e8e1f547988a409f3f184c05e4a71859229c27cec01d018d3e6e101829c86270c4c32c85389f33292c7988ac09f2f13dc27986a49f2b3d3c11e4f93897e04aa7c8c29d1a9e067c2874f8f9bd6031a7c6c0c111813e2e6fa8f8b00da0e127c5c0611be93e2600c81129f0f188c2874f8580c23a527c0cf8113e13e0e1c3837d00ce35d27c0c2791f0207e413986ed05c206340c784dd195e02f40ec81df026e3a7419e8557053a080c352843707093e06153826504fa3df63c387ff1ef93dfe6578f1b01793df65178f711b46286c7adc4bb1eb53dee2ab819f0bfd3de626e87189eef12a42d686f89eeb03d40954f73854e3dc65168f6f9d92283a7b6c5f90a1d3dae10f81c89ed31a542874f338b623cca7b3c19f18753d961648d448fcb0a9c3ea87e510120a0c7b1c73305d93d8616d829c9ebf03040e94f5d89320e9a7adc13f1eb30ae407a80b302553b262d58ec89eaf12c47734f55861e14e27a9c7c70962355c77341738a1e3cdc0b9825a9ea305642874f4f852e07227a6c14d035d3cde342868f0a1d3cce05181b09cff39fc09f4f2583a61da43c245f3824208d22f7c5ef0be6143a62dc04b18b53c562a18f149cb70a9c72d4e6186a239825fbc35b17ed39060298e409cfb0b4c73e4f238a2a3c92780c5211e451db6268876c80ef00a403b4ee989823ba270dc2b91c350ec61b383b0985b00e46164cc9855e3c02168c2d119913ab615e8f369c930acc7994c558072315265cc05f19711fc62548eac82470d747244037806e048a2b8c0490ae11996180866480bb01743f84f2b84523caa76fc4c51dbd37fe0398dfe9c13012c704438b85ae36e41c5871c9e9704ac62c83aa9e0312bc7804f49895e0bac6a38f0081e703cc0954f478e6636927a2c1691bf933262678cc89e87135416e871c9e8312d42734f3f85460b9a79ec4ab1dcd3cc62578f309e77132c2704f398bea02f26d7c4e11b5e1c3a79bc64b0e013cd61538da29e6712c408e4df780d637da739c049081e39ca2e8c5d11b6d3cc6050811c8fe71a1c3f94f2f85c6137405e871d0be21fca74ac2e31d290e861ce83a1093d3cb601585191b753cae06b8620981b014c606479d9ad2364c3ce4c2b86f230aa794c0631b3d3c9e2ac85fa9e4b14fc356856e9e4708640a84f21800e363278fc1850471) (q (ReplayFast.packedGroup 6 0x1c047b485a311423ecc567c2af013e06647c18a7d811e06c2450c163057a3da453e416382c6262215ac2cd05d9058e15a813e82c3058c0b08eb6856b28c44dc82b507160acc7d9809f03323d5c3a58767035a053411b81ff1141293e0cc81ac918311a469548a1822a1b9c1598fb3013e06647ab87450e961d9c0d6814d046e07ec3be82cf13bd195635d8c4e87170e2c09f45e39a6e34ba2cec58f0c310e2e15a8acf0dd6191432a85e305ae02f465784dd1a9e155c2ce88a107163bbc6db85ed14921d8e1e98a4e8b3b178c56780bd195e177c15a82d70dd6353c26e86550c8a195c325822911823ee44d181990ec61da40608f1b03a616741678cb713bd3ee605e8caf0aae1bac15a82d71a9e17b44408eee9183195432282b511820e2c6db8a7d877e29f22f1c5e313113ec60ff8fb88bc72b3c32b8229137203044d181f70332286c5198a2d1e7a0b4c2f18ec2959f07dc56783cb149d2b3e0fb8fb107962b3a7dec4bb074d3ec67d88fb38452268a7d8c62b03753e6626d810f026d3e162ae86a08ec71d8c3a282af013e3e0c0d885a31b6d3e0e1578f3d1f3106ee0dd8f568df71d3c37d4f638be21c6a2e2c5ed1f05120624d8491082908a62408f631dbe079c2408f6305721314114822d0256071475f42298902195432286570c963d8c0a986eb057208a40ff823514e203ac44082db094237bc65b4229890217143258f7d03e63d8c4dc8229026603046224f7789ba350a7b1c1f1027d3d660298e989e971bac65780bd09ba155c7bb45d38a02141c2fd42298572174437584c51dbe3afc2de81c50ba608a40954f2f85663cc2320c2b31a7118a61f286830c8218a273fc1ff04b1398e0318f849c370acc7d94a7f813229fa603c2b30962301a37dc8090df534ce25f8f58999b3cbc60b4ac98aa21a82560c2b31a721d3c6664aa3844a0a7253fc2ef1c9129c615c815b01e208d2386c0630225120624085c583e227c2256c03d047512860858e6289030b942408a30890f3d8c404448183ce0a9c0f9813f0572128416682ed0f0a1e1c3ff8a7104ca054c13c82731a4e1dcc40582cd054e1b9c53f8acd154612b4661867101ea1204243870d0dee1714315877d03f608f2538c13f03e60a9c25082cd05da1e1c3ff81531a6512b65668f351591128609f82b9041600840a98a7103fe09cc70d823501ea0a9c7d8862b0dee1bd425084ad0952168c56080b31e9529c60a981f3054e04fc5388e7f04ca0bb43c387ff1a653dc60818e949cff29c40f982a705ce1e1c3ff813f1cfe09e47de4e7f94e207cc15382e70f0e1ffc0a9813f1a673dc405984c31eb2286c25486f90dee168c3158e7f1a653ef61538a2f1ee23cd42618f59143534ee16f8d3a9f771a447dcc10f04b93ede1538fb5859a3dd61768eb58f0a202c6d94725897e3dd21ccc4ad07321be233dc6770cf61c9475a4fb39a7234bc534c0e114d1393625d8e4c981313741718c089f5f0a9c37b4fa38d361c827cec64b1dbd3e362e48eac9f17026408c4f838b6e30ea7a7c2b91e9e08d2797c0c9179d3b0605e85ed1e5d196676082a30eca19627bdcf7b1e613dde6a181009ac7055c11a4c099ac630247bc4f698b8e36da775c2a51e6136d66938aa29b6713446da4db18b261b8a64dc48d09320eba603c6f91aae3922562c48b1cf5298e378819f0539057615c815d0c9e08da344c0b31ed119663c382ec8be70574327823a8b8b0a140e6824a8627080469d422789620acc0dd811a83bb031453141b381e206ca0ddcd571a5d04a6760808f8ece1d2a010c13f1466273410f81dd044e3e0c01080bd011e3df40dd82bb05c6137437685ed02520a740d280110032024404a81370226127c21d8cae8377130c25f8ac48253080c17184dd181217c42f6808f1efa1bb465781290376160c0ac861306262b142dcc30f075506ee15d8d4f116a3a3c28787e511f504a610082030576353c0948d430a1e160c0ac8195010a020c7758db2811f0aec17186ed017a17b404780190402326a047c2e309ba02f46048db10b1a1bb415d8d4f0d12193c37181590c2606541bb85388043008409f808f017a17c417186ed05720a740dd819f033a353c26e8caf0be61fec30e85b909f217142c1815d0cb208d4075812501e20eac01183911f4517ce15c81b5046d16e67bb850f0cb612fc6a141bb857206ec2f9408f9efa02f42f885ed04060a5c17186ed0572353c65786a5011e3ebc6f5850f003a3e340638c44811f17c42f6820305c61bb415c8d4f09ba04a405780ab011e350c77c842d0a1e16e474a858302ba3e2a010c2e30dda0ae46a784dd1b6202f409f85ed0be2301c7bb864f1e5e00843444c0785c636c437682b91a9e0a5c10086890c9e05746038fae8d1332bc34480bd0be217b417184dd1bd63e7408981369f5f0ae42e2815d03913e7605e85f10bda3cbc6f58f9c811f04a4059808e9f0702f47d78f83027d3e4e0cc8ec31ead3e0e26e85f10bda3ea416e81ff0dda0aec6a7829d180a069400e8091012a04dc0878f93195e29542c181591f0614cc73f4f9388f60ffc7c94faf89ba17c42f682dd03fe0a9c37682b91a9e04fc65786951eee18ac3fd8faf1f6320243998da513713ebe34d82dd0dda0ae46a784dd0be217b47d486f70dea12842d18d4314aa160c0ae831308f63e0a7d6c0eb01e2) (ReplayFast.packedGroup 6 0x14043ba824a9a7309dc12d464d8c9a34e2330c5330cc1075e15581d70bc5357604983908b7b0b8c3768d4f0b7a35aa687c0190026031a2dec5bd1e9533a625d849f073e106265ec2cf197913f615984fc840f081c12d421b83fa086a3c7c78f0e21336e28185090bf5330e1508ab4996f0a947bd4c558c92352a486cd391a5e03844864c518bc6355c3f84acd85da351c2f148158b2636423c7c2b3101e2054114878e83af03a40eb4ac38a863a6255ac2cd04da0baa553c5c70dfd29863c2880b1c39295e52887f2834b0bfc18181a51dd1294626085cd0c8e1bfa525c2dd1f4525be2a9850e921f192437f4287800e031a107c2db1f3106b6109820f050e06b2106c2a90419084610881ac921b18ac46048b5850a3a52114c2b304510a160ef81f883c30b2479f4091853a0784048420d8e8a1d2c3be8767050a08340d6474f8bbe3d7a38ac52d1af107560ea896e8e0f39e424c8dc48df71d3c4048d488deb0b4c6d9468f995e02f433381df1ee20932342cd391956193610c8d2e8bc70aac25580e90235140616482ea89fb3cbc6ab8ec884531d1c3ff8d39042e34ba111c5270cb9087e15382038bc60b9a0ebc749043905c6326850e82c712c415986fb1c9104d600d800d016d041e1668e1e81873c7c11e40598bee3db2010c20300420af4375816305be353c76f821f0c9601640ff827309423d140b4810f020e03c409680c280b308a40b180211986080c0f682bd0dd60b7c6a78edf0c963afc26284fd00b209f43c3876503ae06cc4d18171025608b40758c17026a032c62241af8a3205420b8c3930b46082c04c8121074a06bc0d88197053a088c632817119be00d419f852314ad13f61e58aa683630a8c0d84479859219c42688ed304f9080e661813e83b3001c07d40c38186096a09ac1351a8607720ebc3cb077e2b0a0d2c01d001e02d20d1c2bd0cae12f438340f7862e03dc6bb41a189760ebc24c841882e30f2c55a4131867e3152092cd471e7d01667be89f0804328c40108273196e3a740b1802103fe05c402c8cb705b204fc0b48f4501e2096c096810f020e05cc061c0c30a1a140c34f40c381861a7c2858a4b1809030e280855714a2008a02cccb71d3a008413a8cb702c607fc114813f1e8a07b4096813104ea0b640ff816904b61a1434781a300b208dc11c8d5d028a05646b181250a1e22d46a185ad172d016613a82d903fe096c342868f034609046db864f0d8e1b1406188b50b5a2e5c6748d1519b6343c6288d4f00b22fdc3fd8cf882e71bb474180bc81870b64487890d02e500865188cc3027e058c01080c313e20a9c7be827d0f0e1ffc10181a1146611e46da41a183660e4c16f82bb0dda137465780bd1a9e06940eb81d90bf23a540d08c051df21a9223cccc3004227c40618f7d04fa1e144058a33054e349c6c28acc84070a9c1148f6f1f4d030e0f681628043277c661813f04f2058c0f682bb13e20a9c16482ed0f0e1d943ff82290e2a13f41c982df0416030c51980210dda137476d8caf017a353c0d286870bee080c3f984790b121b8a061c13f054e0b2417687870eca1ffc114871509fa1e1440580c302c513f615382bb04523e9c27e8ec90e4a03d45308099047616b47a641d785be0aec0eb86f481870b4406146f59b360a72061c1b3110221f451180c3025a3be40d0c1a1015a35f20d4c1a90de937ee3158dfa998707ac0b14cb78272058c0f78cb681bf0b3426882eb0e9a330a062c2a71a4d030e16f84db026e031406181b31b36008c07580de9d1f119c1ef8e79861a35da0b8c10b02e12ad61e28ab49b6f14b42ea4d9b84020a640a58393036606940ee4d638a6217526aec1a3046e05647d541a38de2068a65bcfb313123d4c5164c9987be119c25d830d082531760858107004530163778f9a94cf0af475d4a579e1e0542380c4bb1b3502460488c9882c7058c37582bd14ae1c045334a6b9a9e087e2628ebf1e96166405e41639462058c52b813914ce1c24105821f14d52b3e73180868367130c15d81b294d70f145004a67845226e44d1876d1465295e62e8162949318746ae865a8f6f1edc21340f1857603c46b1478b85460bb23b5c145029608da38ac7151cf1191616d8fba834b350c26188fa82c7058c15d86450dda0694380c4c51d7e0b8c05e8d4f0b323d2a0d2c701045206940fc476385ba3b120d2c7011492191437687090452058c15d820b09ba0b8c05e8caf0bda17c47d981a5181228c4010876309863a3c2c28159032a398c0d98086834b02f42f885ed05761bb41718d4f195e13740ff8dc30d2a0a7460281a50e4a006400e809507d2143c24f8125046a14d411c47639372066416585df1ebe0a8c3b587651e66283a322ca3304521c040fc816305761d8c7b48a49059a3b7c75f85a30fa6131411486451372268c507819905463cfc051878b036119162da86450c9614b437588811efa0b6c65b8d4f034a3bc4048809502da3e6473f81311b95292638089f091430b6c12d4763946626e411487010eda1d8a408c07102251d8e1698a5714d63ad46d244a185b6128238bc1ff1ec11c0609c8162840703d438b823b04063d421c5c4d11021058e09f870102c60e2c15e8703098229240fb87628e0308a445089b902c60af41c587d30e021c0c2d184c1159e299c1e98a609143058c15e838b0fa6)))) (q (q (ReplayFast.packedGroup 6 0x15aa0e7c53b030e073c5708e3115c5073e279853b12a6073c13741cd8dda1a8c355853b1d32180c3eb875f0e761d743bd874309e606240c38b33039a181c0f9838b13ce0d2c57049e7830e0d4c13786cd041638221c5c18709d22b84137807d039f082c012815e839b1bb435181cd039e29cc53a85e11739073e19f86ab0dda279c2f58ae5171639041e584e8839b1bb435186ab0dd629bc0e68ae517160d4c001827115363b4c54e41cd8dda07440e681cf07162f3c54e4a6f94de2f3e5c8835315d52ee65b5834715d52c665748b77068e2da2584cad7167a0d1c59d4aa196722c845a787f916b50d0e1a18adf16da0d1c5b0434386862b6c1a88b5e86870d0c1ae8adc9507102c32d47ed963638fc5cf42178e5a1fb458f8b3d16162d1c1238425042e2a0a3f6c6b5048a2a845978b09164a145410b861b0fda3912550c6b50f221d743df8aa1084a2dd471f8b0e954309143758e1315422a0c33f862f1631232629b85708fd72d7435a8ba28fcf10d45dc47a18d661afc5ad47798de21bb42ac86048eef155c302476b8de21bbc0a282ff0a6e143a396c5410a862cf2366cb6f16c60d1c570463b856e1c0a2c9c517068a382a28fc3f10a3e18ea112c225196913b62a1856e88c3085c39643ed8a860fb221ec2cd094a3efa207c2bd096e3aea1cfc26b0a010dae365839f06d5100e10a84ec86d706441b5439f8d96100c1cf840f19a90e7e1a4843d073e060c669443d98560d8c3f58bc8881f060c3f5839e88071b2c2018191073d100e36586c508061dac230833f1d1a164c02585890aa21aac21e8cc5028a31dc6cb83eb09da085c2078c6e887b0d8c21e440f866a0bfc207443d880630ac36586c50ed6118419f8e8d0b260bfc02585890aa21aac5e1814518ee365c1f584ed042e2ecc19a840f8d0610f4207850e89db090c13787770d9a180c276476b9a260d8c6158bf288c3012c365833f1d1a164c12185890d560854290846106420fac13786cd8ef21ddc3f386031fa1164e643836318562efa207c38d081d11860128c3888070bfc19f804b0b121b3436285510d960a3c37786f1170e2e842878363069205140a3876b15d62de459b8b4b19763a3410a86911666090c464439f873e0d8c1a68cfe873f2f8c1a48bde84330864678835519fd0dae1b58bd906aa2f8a1b5c36306b233ca10cc349068233ca025c04b0d9a1b2c672819106c62f3a025c6cd19be1b2c6728fcb18fe012c671841f0d8a33ac2c486ab02fa33443f487a10f7211842c98fd48097154436286cd0b12337c1b5804b186e08641908b5d08060e7c7eb840e8807337c2c4836b0d8a1b3402583210aa230dc10c840309762d7465583a11faf10f419a4cab8b1215441d68dd11b220e343418dea8433012c19084bb11820cd2025cceb0092012c11d8c65195608644e34fd587d60fd4190804918c93f2e66f86cd1f96338c1b58e8c9f971b347e54fd380d2303a7e5c3b5025a311203cc02700f1337e3668cdf0d9633943628ceb03222f3c091879b0e7a00b47e5817d1cbe33423f4c54d0fd13f2e3668cdf0d9633942a8833f1f953f4631d84ef18611d563aa81509f9f199c769c2cd099e3b4c7b74fcd8e8e19027e5c34306ba2f3c7538ce29f9312cc2094fc78932123c2094fc58966104c249c49309cd3f0e25d84129f8331444fe41d980260762719c4b51c66139a695c4b308ca34aa7cac2b902a63e527b5c2b9052e3daa7dfc2a71e7636bc3e287cb0ffe1ccc7d786b105d51b063608fae9f770a9c2d68e550f15243e2e3890e94af243c65785bb14ad3ee615b8f689f67129c4914fab85ca3ba27d3c5530669115e263845709c139860158e6094b30a9452c4f01806a3c023acc05f0eb1302e0348c0a9c0f15f47034e9f854a3a7a713c4cb1c4e13827ccc4351f313e8e16682cb059229d27cdc2af023929661578a589d3f3a7c08e4f718a523dc211cc40704711f566ab87d49f3301c419d4f918022001c05a4f898ac2143a7b6cf6d125d116e22d892e9c4f389c3e14f8789963aba7c1c291051208da06cc0d901f53df61c082ff061e143a52cc2b314b11c9615d872488bf117c49740ef87c603ba7bdcc77037e0eaa7b8c04506413dbe15382b488b7116c4994f6d88aa24d27b0c52906413d4616684869e930abc7a44daf899636ba7a6c4c3074d117e22f893a840307fc16e825881df08040774f0989e63c2202bc0571275296e15c8f9087370e6c52d4b358dda07fc59a4f339f2e35c278fc05b1e393c3e14b828d04793ba626f813e9d8b0a8c15388b69a6f34dc13e4487854e121c7d74d459e6a0a9c6a24eb793da11744fa44278f62109a75ac93b04d624aa4a1c2a3054e250a31fc0111f1105c631f81709d3b33246a3878a921f12f44874cb3996604da03fcedf00fe3afa0ebc63503ad3a0e29a865c9b6736cc60b4de18a1e003c0af4cb381b60a7200cc019040a32ca535c2e30dda0b0c5354db585c63ea476d81129b67033c5e746899a1e1a2212ac25304f5036e12a80da999b3334622428780120a1a409cd431f0e127a06dc0db0d131894104420d855612ac40941ad8a5a198a08fc115041a06b408f40f3857e1a22057c4bf057e02bc0794d9b89b638a210ec2a1043935e61e58a2c9aef1a0c1f284408eeb15746f0472383320aa439145d185821742125c1fd0592) (q (ReplayFast.packedGroup 6 0x2d742b18ba306a6015437686b51b82181c30081e7042d073e0c38aea8117061c5758b7901162d741a1853705fe1bc424e8497092205143ba81cf04de0704704820b0fd62d2c6c18ba284df2d0c68f8b7d00a60d9c6e041cf892e14dc0a282ff09221bc424e8775051e0a64464836918ee101c0618e0903822d0c1378d1e81172d741a1800316f201c40e7876b0ab2125c29b814505fe1244378849d0eea01c4289853b01161ad41c5856b167e1f741b3873b000203340968afe8117144c3b5853b16922e6c5c2805306ce1e8471883ed0fba074439d8b050762325458d8afb037e022c62d438b8d6a1f7c6f643438ed60c1c303815f06862cf45b880530a2618245b9855716ee362419f836718ee13ac2048407161e20045ba43438ed614dc17f86f1093a125c24881450eea15641a18b9b0c12347a1a1c76b0ab20c1c3068b93168a144c0298d89067e0d9c63b84eb1192101c58b8801173109be58a8801172908e61b38e5e839f10d41b4833680bb29ec2f08a788007061c14a829904b206240018ad916722d4c0298543039e2d6c11c826f169a0d0c28b86ef0dda3a2c2b786070d56057c6aa805d16a90d0e3ee873b14e509be3b5855716ae125c0a282ff09221bc424e85370eea0ecc5a7423986be0d4c5a68b4f0aba1daa0e7c18700062b6459c8053164206245a9828f053238843af86030e761f5c0e7826f067e0d9c1af835316a22d345a788c91c1208e463b426f9e462d6477a87f71619073e0c4800316a62ce45908e210c061f5c3ad8d690a86061c56c81f3038206fc5aa8af1004a2d340e7833f06ce0d4c63b8b51169e101c2988b5916ae1ab41c541cf8a262ce45908e210c061f5c3338543154215b4298805d8c122d5a012c0270a263c12001c1891722000c14c829504b2009402e815f039e2c7c5a182470c1227820e7c05d02be1ad429f81cf00a637b43af86030e761f5c1c58d83041609bc5398b6484df057c70481bf15ee0d9464a405d8d6a073c30381f300ba0d9427442178686382202ec6b50fae1f6c3ee86030ef61cec6f68b1f00a2091c1378a730416382459d40258006073c14c829504b200940f98b4b00ba1ad429f80531bda3704301833f06ce0d7c1a987d709d615ac28882170687082c6c142178de21bbc0a282171c1237842ac8b66804b01740af83430a262cac0128b4286871ad429f856b0fae180c1a18ded0cfe2d121a1c34300a636221a1cb1f048e278202ec6b50a7e181c0af834316862c7c5a285130cfe15bc3eb8dd900ba164a33fc3530b2714c459e43438c0e057c35a853f00a6020430187d7004a2cb45958e3106a614c4592415f8de21bac1a1402580a6020430187d70ebe1cec35a853f1b06082c2c98d8900fa32547188511004a057c0e081bf15ed164e35a8d830416014c040875f0e7629cc19f836706a613ac10b853116ce31dc4648407162e38fc5cc45318de21bb479342178cce125c24d844b16be31dc1f58409080e085a275cb6d16c22dfc2ac876a839f06240c38ae115ae2b542a186b5039e13ac2988ae50ab22b743fc842513ce0d3c56f44eb9c42180c3eb875d0f7e016c12286b50a86061c6e0856b067e13ac28b85150cfe2b6c573842118ee101c56f45318de21bac303860915c60d0e0e08d62839f388430187d70a86061c37886ef0dda05143b58adb0a2e164c2b58add0c0e0c04287853115c618242fd8ae48007062414c829504b2061c37786ed0006073c5708ad715aa2ba42a187910aba180c3b586a90d421f5c56d84330d56373456f41cf86021bc424e86ef092e12443768145039e2d0458f8b4900a215743ba876b0d5214d459d8433168e29cc59f86cd0e6d073e02983430a7615745c78b310f221d7c301873b0fae29cc5b481cf067e0d9c63b8b850812101c3f64a7386be3a821a1c05306021bc437786ed028a1dac28785110a6a0d0c5398ad30d5210cc53a4ad396622e7c35d8f1c94eb150c02986ef092e1bb424d84450d421aac78e856f16462cbc59386cd0fb129ce1a186ef0dda2e3c5b18b8d0d5200b403e84330e6e2dec366cd6902450d0e37786ed06862e3c5b186a906ba10cc5bd43438dde1bb41b3835f16d22d840e6c4330d51000e0c48299052a09640c386ef0dda07343b5800316322c2436683430d521cb420d8a7306a60d7c5af4a73830e279c56e4003976a1bbc3768a7500062b8456b8ae915b6090c35085170d56059a001ca75000629ca53ac6ef0dda2ca45988b2516461cb435486a108361aac1968e2d0b25000e12180030fde1e445b740038dde1bb43ae875f0e861cec001807d083600b43548b6894e71bbc3768b41167a2d2459d86a10a2e00b43558dba839b073459e8a6f9692155c1d98b44839b14ec0c38bb5031207342ab8b8f15d22cc45bb83530f221d7c301873b0fae073e64a807d0e4e2bec0148b9f037e3bd458d41cd830e2ed40c48299052a09642b181cd04862cca0e6c53b0312061c24b849b1d321d743af87430e761e8c0e6841b088629bc5b78b2515ba384c5878003067e0d7c0e78b5e94df061c196833f13ce0d4c59486cd1c2631dc2048b1293cf0cfc0c38ae115aa0d147098adb15a6073e2048c76839b14ec74c86030fae1d743bd84f30312061c37886eb0dda1a8c3558b79039a072c0f381ed0baa073c4f38ae115ca2b8c1c5c5130c12) (ReplayFast.packedGroup 6 0xbfc1a6834b17b2064467b450b83fe0ae474b44ef8faa332200bc017001e021a275c4d71a850e6618082ff0b220df2182c0e10c81058e433839902c60c142758477110113ae275887302c60c14238888089d71bcc27c850b07d6196c44682ff0c6233f2182c3bb0a620c121ccc86702c61484277853b09d612c41cc87c50a631ffc78982ff0e8e14c47244399889a0e6229dc16308e214ec47c44eb920623ec25d84ea89df148443384ef060b1f141828163089a12c4440839989921382182c53b10d9058e0b1830105fe0df41cc858d06090fc616682ea860b142c37984f9060a196c29d82ff0c760fc442188330c62148467e43f1860a18ec0078117003a14ec05b850b0de613e432d82ff0b2623f43188cfd07e2344a2c9c2ff0b2518ee0078117003a14ec05b82ff106e23e42c9c0a10a4230620b1c16311010e660b18881073214ee25a84ea8733221c1de886c82c70bfc26481630f8a1d1c3ff83991c923c4c298c0990b460eac436439985661d1c3ff83991c91058e298887302c614d61dd886c8a6312c427082ff06020df422e888d078e16344434521872e0e5460344ef8e8e1ffc32083f91a5d0c1617f8305096613bc20a851f8c56038411344ef85fe0c147e444eb86060bfc77983a90b46104e04c8c0687e30fc41f9822682c70c0c17f83050976104c7de83a90c56168c04c8162809f0d9428b802d1bba379c02744e98a4200e43aa851e809f013c066836500f511860288460890314642b64461805601f2208c4151c6a105a1f6c6bb18710e9601c8e9a871712dc31d4385883e2cca1a1cb5d0d7e2e42184c47109cd09be5ce83b316f108e60ef877882bf38ac6b2815e84671bbc376855f04a21a8210bcb910d5a2e820e6c5e50bd62ae20c2c6ef0dda15740e641778de21bbc1808f88800305dc0c2800082cb1bbc37686cf02c9073e37786ed1f0905962ae84330d3d057e35c8dcc8187145c1af8e5281171bbc376869f0d42106c1208024800300040c48b90806f2a0454a8a8704d22a92012ce250fd1000e37886ef060225ba000c1cf00022d74001808b004a00dc01685171b7500de1a980550a822cec01b8b6902be030c274415f86a601542a086ed0fae180c6ec81651d320cb40e58241083638bc5b383b9025a2c0201bcded1bca057a012c08b00022d740018145004a2cec02980371bda180c3eb836502bf150c6e080c39c62181c0af8b64806f2d7c37786ed16d2085c21f855d1d1a1444354833f0482059a012c08b16ba000c28b835f018608cc0128d690fb215bc276872d067a2d22012c00316ba022c061823306be145c72983eb004a1cec3ee856f09da13bc5a3826f08c22c2a012cb5d0116030c1af802506122d1c01b8b0a804b145c016835f1bba0e4c72983eb00062d7404580c304661bc43758145008e035413780530472059c12080ff01f605640a985db06862dc4090802515e90d0e378849d092e124418088110eea10d45c2426f81aa011c378849d092e12440a28b3d16920c043ba815901fd08ce1af8517052a0a64333853f04b615bc3ec87d71ad2180c6f68b3d168e01c40918037167e2c2c21a8d9e81870d7c28b802d0de21bbc3758535018614fc2b787d90fae1f746b486030e76394c6ee8ded07d60e4c331815702a6176c5a1802500fa2bbc02786a715fd030e29a835f0a2e1bc424e86ef092e12440a280c30602143c3ba853b0ade1f7439d834281870d7c28b802d0dde1bac59e8b7709da1f643ee8d690e76394c11c83eb04de2db2045c00116ba000c37786eb0dda051435586b50d762e8429a865b1d060fac11984810186022c10b835f1ca61e4c3cd86030e7a0d0c21b86a30d3e090429d855d1eb22cf21a1cb490613014c53942178de2127424b849116d22d7c18087748187145c5b5408b86a6015400180010d562d7435d8ba10dde1bac74182330a6a196c1f5808b16162cec0148e5d1ca5022e1a9805509021ad435f85410d56040c37286ed0fd62dac58e8ad1086e0c24351400196ba022c0e780c30686000435f86bb170500065ae808b039e030c1a1838506a6085c0008027074a144c28a8b950716397a1d2c0271b750d0e1c2841106850006000876b0dd6144c28a8af9172a06fc1d28f0880032d742b2808b039e030c1c2821706a60154192876b0a76000c3768d8902ce13b412087d70fba180c6ec873b02ca0cb400080c108360fb437186a287db158c57d8fd31609085e3b58b3f042e009c57781bf1dea2d1c40687d71bb21f3c5374217842e36ec0e085151dea2d1a1c2c35300aa0e1459f8b0b0d7e00a43fb821707171cec0af87dd0c0e13a21c2c35300aa1dac29d86ed070a1aac35f86b516222e14014807d0e6a180c6ec8e45065a0904733438586a601543b5853b0dda0e2c6dd807d12a6144c39d81cb0fba13a430385e50c020e121c5c35300522c447348b1b0aae0ecc58b438582be2e4a1a1c3250aca061c1c28c76842f2d0c2898dba81872d2c0e7808b0ed614dc5ae80030dde1bac10b8557086e030c203826f8d8e196a061c76b0a760a3c14c826f018638240e081bf06860e2c1a9805500fa254c39d87dd0e4e179478a8b948717009c0148aec86872e646508b1684df1dac29d80d506a609bc3eb872707662e62137c6031c8a0ed412083b3022601a458142178116073c192876b0aca))) (q (ReplayFast.packedGroup 6 0x2a144698245048e2d2c59985551f32143c5bc8529177101c65ae86ab00e20a5c5d186b10d6e2e8417f8b8680e31aac5ae80010dde0a3c37586ed05322e441a186bb0fd62e1c5d086a1149213cc137406f80e202045bc8dff00de2e4406183430fd610cc5c340c380c62bac0378b9100e2051c0408b7902ee000459b8b5d005609041f68ba10a662dac1af8dff0836158414a86eb0dda0a640618b3304ba118421986910e722e1c55e8abb0ef61ee4138853508c5030e7468f990dc22812037c071028e02045bc81770ac201bc5ae8001166e018c575802b052a0a64293852917422dac61e87571b2a048c5c3840d1f320972040c071010205f45c84081864a01c45ae8001166e018c575802b0dde125c14a86ed0532126c1a9851901022ccc12e84611e5a1cdc3558d931b9206940a8408180022cdc0318aeb00e2095c3f58f2c80e309045ae8001166e018c575802b052a1bb414c8b4b04b609647468b791c8a1d6c3af8d930e7630f47308ba1170e069421b81511be614645c8406f96ba000459b806315d600ac14a86ed05320204120806f01862d2c12c811100e22de4722875b0ebe364c39d8c3d1cc22e845c38df3034a06bc5c840c382d60202037c2950532096c037825c81032d740318aeb0de21bbc24b849b010201cc0378b791666030c5d1844b048e109454b816f17720d4c6f585291721030e0398b7915d6000459b86f10dde1bb42af8deb0d4216243558f2d17210206007804d002a2d74378849d092e12445a580811746030c5bc8071030a073c3ba8b33170e1624371853304862e445fb8b6a818702045d18b4b16ba1bc4376854d01861d7c65c8c3103962ccc0348b0703a21ddc5ce40c3969615340408ba316ba000459b806315d600ac37786ed0e7636547308b8701862e8461e87510c0632e46188b3300d210dc58386a903a2155c5ce40c38dd61bb43638a491c7a0a5c1f58b6b01862e42040c08100d201c458383b516f102065ae8001166e018c575802b16960134040875b1b2630f45d0875f0f461cec5998461065a0c0c5bc432d95d61f3c5dc8e3d170d0c0e24b829500da04da17fc0010dde0a3c375829905fd0c060008b370dde1bac105821517421b4411142ff8a4e1fb4111429b8d62091454242978dde1bb4564426f9c06102c11a41a580022cdc375820b042a084c5d08b1d0d8e2f120bdc5570dde1bb46aa86a908360cb41a7836b1721018e0d281911722018c0bd8b8706b63a145b5417b80c606445c8817b169606945ae8001166e0a5414c8e77163a373c3a886030f222ccc6ea800b007e2dac1a28b791b4210d412d811280c706445c8817b169606945ae8001166e0a3c14c8013000e019c0318b7916660d141a787ef16d62e1c3ad8e3d1b2608dc6e78b1d081203fa0d2c1a504de06445c8426f96ba000459b85190a8609bc5c386bf0ade1f643eb8d930c06373c3c88b1d0f4a2cca137c54300022cdc28c8b5d0dde0a3c37586ed053209bc58e82351b9e1d446c986030fb21e4439384ed16662e8435587eb086e380c279869e84df125c14a803d1cee37540308136834b05ec5a5416396d62e5c0008b3705361274147849115fa07241d781ab0735007614b828d0469005e152839e801f069418087f71102058c00784b909c609bc6a1400f903a1fdc44084eb001e0c0c17f801d07960efc00b8d6f0a4202d42e588508a6b12947a84507859a132c252880089f3135438c43f1854a0fc21e6c2dd0e3d07d62658e7c834b14d4440813b0ba6069438580170cfe1c2c1e685351102058c2e9850709f2003c00e84e509c602dc0fa85db1a861de417f8af7072a2bca33fc70b079a14d444081630ba6003c00e84e509c602dc41081f5114e141c27c85db113216c40518af71a850f361e688ed077e20b200bc89d002e23fa1e6c3cd0cfe1c2c41f467f8a6a19fc440470b8a6a13ac44043cd903a14d4440876b054a058c2ef886d079a3cc4433874508d611dc405887b0e1622323b5c3bf113914d63b5853490bf03fc09547ed950608d23b5c5d306060bfc3b586131e991dae2e981a5834a1daa396cbd910be2f7a2e9c5d30e591ad635a87ed1a361ac467347ed8d5a1aec67646b599d6348435a8d188ba7174c33fc7ed0cfd217e1a28be890a3229400b8916909b0b2c17647ed89ca1fb2421cee51dc51cb6440872d0ba520fe4908017115119fe18082ff0cfe0dfc0c8837c90030a9c6df472d90020f1c39648378d9632ba400c8010a6a130c3f648339b7a0baa0d2c5d1034920067d5880090230b8c76d480183ee217a3fbc3c910391fb63768f768fb7171c75f47af8bc61ebc1fe47bf859a1efa2e4c5c91d7d1f5678381948f7f0a845308ab48f430a9c735479b9a8e046a1d1c27907451de605288508ed7213400b88928eab0b346d7472d879220fa372c7c50ffe1fc21ccc6671f0d058e33f839902c513ae25b86eb09d5058e0b186cd896e1ae626b84e68d4f12dc10cc4d509cd058e10c86b902c61a9c1de88f48d4f1a9c18082ff03220dfa0b1c21902c51ae629084f90a0e175417f84b5060607141d44163922e058c09d88a48d4f0bfc180837d0cff0864433463b9aa63cd22c9c4d3088514ee25b84d309cd14c626c849e8a4312d4779421986020bfc10c401782c60c04290835906822f7c19f80168a430c0417f8cf102c6) (q (ReplayFast.packedGroup 6 0x48e00785ee8223003c79b4101801e3be2068c00f1de1030e007827e8117003c77f4081801e3bba038c00f1af501be0078dee80c7003c6f4405f801e194a02ec00f0e0901460078100809f003c2874023801e008a025c54d07961014240404184ce140201ac1cd00b9009601280511721009601a8b7905f6018c0008b370282125c376849b0a3201045c3834f009e2e740128ba3088210743598ab3155e09dc2f085e70cf62a5a012c04f173a00d45bc8041170e0d3c03186ed00be08cc5a5808b09e6012c351824104a60e14012404b806a2de40278b9d00822e1c1a78001166e1504031841b0fd20634025802b15d5017e1a7854100022cdc28c86ab0d9215bc5d087d90fae364c6ec8f010f7a0ee458e8b33160e035412980690eb2044c5a5841b02fe3c34575404f806a2de40208b87069e150403186ef092e1bb424d804f1696156c02f8dc904a205fc36486a915d62e8420d8f0d1c5a203202fc00f0dde1bc401a8b7900822e1c0278b4b1bd2156c0a3834f0aca018c13284970dd6126c5d18441083a1acc5588aaf0db2193c31581710a662a2c5558b6b07de0fcc6b081fd04ee2a5a027c34f00022cdc28c805f009e2e8c7858e2d0a91013e02f8001166e0d3c2a085190aae022c35584ed02ce1f5c1208dd902f50106061806300821b3c1198b4b006a2de41a9808b0aae0ecc5ce404b80022cdc37886eb0f3e1e8c6c987dd0fc612040d386070c1217545cb4041806a2de40318ba300e22bac1a9804116661fe40404041806a2de40388aeb06a6000459b802b1746150428c856505f6050437586ed00822d2c0378e0b09021aac10b804f0c0e09040258e45004a2e5c3ad87610cde19ac6c984f1157e169c3f1406f86a601540008b37005615043eb87dd0c06376439d8c0d1e1a01ec20d80c118162c1a027c03516f20d4c0008b370056150428c86ed009e0344339806f1e1a376c6eb40d1804a19bc54e406f834e159410b86ab06a6000459b802b0a82146417d81410dd619cc3368f0d0f3e1e8c6c986fd0fba05442d3848104162e5c3038714809f1bac3768abf0ce22a6a025c001166e1bc437786eb0a5a36dc32d81a707d6101c6168b6a808305e40314035801e012c5d180630de21bbc14a829900822e1c02780351722154c70b8529166606042878b4b04c6092442c403580c600d41b2806e806b000459b8519009e01045c3804b1746018c24e849101a22ccc0888035163a15c4204852f0e520eb471d8e6d02422bac07e802b194d04463a88d930c061f647108f2316962e840a3853302ed00d60008b37006a1bbc37581511e02082c5d086d51c0103460208b87009e012c5d1806300022cdc7cc843509e63a1c2b88ba1163a3c8c6cc8f00809f01c4575811102462bf40388aeb0222000459b8b6b0a4600e40258ba300c605e40c78b4b1722152c0688393009e30cc583860d04722e72068c04b1746018c0bc8b4b0a96063c5c8811116d601045c386f10dd6057c1ca8b97038a3c242ed8f990a5a2ccc10b80d082bf000459b852300721bac3b88aa91866069c30385ad0bb22e5a091cb6b093a124404c80cf072e0ea44b0411196d6018c0288b9106be01be0c68aea80a3063c031404180962e8c24b82950532126c226805116d601045998445084237fc5a5826304922a5c1ad835d172232ec575404180a2012c5d1804118ae2e42020c001166e2dac291803900c61bbc375853f0d660d6c0af830b1b9a2e8458e87d9045a03546b4879d074a01041f581ad02c501460288553172201bc1b380c280fb00fc6ea406f809601442b0855300de2d2c03e80c380e22baa037cba317221acc5a5844d092e0a5414c849b16661114131842104922a7c70880c30db10146226804b1746000459b8497093601445c8851900de3c2c3eb860302222ccc2228e211bfe2d2a088c04b00a201bc031807115d601f4040c179169501f60008b3717462e4428c8f0b0fb2364c015815104161f7439d87d70c0614fc226806300a60ec474c8b1d04823164024865f0db204e413d4071831a018a037c05106c22e42028c6f10dde14a46f58d8c8097018c13280511722012c14b806f00c61bbc375827304462e845038d51140901be0318051172205945c3855d1d561bc437780671bd62bac294835d16d501462ae80511d4e2baa028ce8d1666018c0b28b8700022cdc015805106ce01f439a860300de1aac11981cf16960904561406f80c605945c38e8d1666000459b802b06ce014403e873b0fba14642768d871695018e0008b3701022e44037807100c62bac0888d871e5a2de2088c0810002018c0ca40c398b22c72040c06f00e22d740008b3700c62bac147829901022e1c0618ba302222e8411b86dd042a186c54788d31b0613a41a88b4b16d62de429481768223003c0618ba300c62bac0408b8700022cdc01586f10dde149c088850f000615545bc8803169504460618ba300c62bac5ae8081170e01bc0388001166e051c5a582451b06236c109835d163a31645b540c3801e01bc5ae8001166e1bc4377828f0532154414b85890d8a0dac2878ba1046e0854465408180de02045d186cb052d02060078b5d00022cdc0318aeb00561bc414c849b01021b445d08c3d0ea2180c6f68b4b028e381a040c00f16ba0c04037807100c6000437886ef051e0a6417f8237151e) (ReplayFast.packedGroup 6 0x4ac42481cd039e223c11e828f028e052c0a282ff07620fb40e5828904b61a6c44a41cb828a0ec40e588ab11d213bc1d788dc83970a9416485010396080a17fc2ff07732224135885885ff051c0a5814507da0a2473f825b0d361074202429789f6003400f850d028a03ec7d2428f911e073c095884909f6003400f850d081508f644781cf0256212427d800d003e1434205888f039a0a3c42441cf8082073414b82b902562124447884f09a613bc7a08868839b04ac424823d008209d444788590592010413a8265054a003400f81cd040603ec31581ce847b04ac42484fb001a007c286823d0cba03e469582ff111d08f64248265111e12c440c81a5109e0ae41dc833b1129073e020814b028a08f41448edb07ea01020e6c04109620a942598651118207340708787039e204428088e8883b0b24166810f11d11036657889486a318ac1a843f58962099426982a509f6003400f8f4106ba0c8c07d83f3081a0b340e78203083a0fe41fa8cf2883b23dc27788ae881b240427788b88817197407c8d2b05fd0d76259835c880b12c415282ed0396121a185c4ab05e10a3e15c83ec82570c2c424888f096204ac19d8889051e09b442a82b9109e10144428f53103110161d288530e622062147c88f06162124095833b0962101414782b9109e069440c44059a6e34ba17fc2ff045e089a1f9c14b028a3a021f7c6cf0d8e08ea185c12b07de13543b18015003e0c2c0898e9487df04ac171850d05ca010437684fb0a06052c0bb80bd002a007c6da88b484a30f74029421784e60942095c88f112a085c020812b04ca21240a284b11ea23dbc0e5c62b0f0e072c11d4107820e1bd446143ed829605141f5c2370a3e08d2095c2170082212428181470a1a052c09586670d5209d414b828904b20fac48f84b100820a5c15c88b9034a211a1f5c041052e0ae442481450762242c26788b7028a212402083b1059a0a5c15c8289028e00340a4801b07d602d46098f3f025a1e145fc880b0e26177c0e881e511890fae04f884487630b3415284b1076104ae10b8041109204ac15c888f008222541dcc2cd077104ae10b80410256212443b83eb111e0b3415284b105d61e1440582d111560bc441443eb923e23a445c8847024b0b240928f5687730a940a581450962080c53481ce8763080c6fd81ce8257051c13a812a842f21241d888890a1a140c34f8147042e0994095c12b04bd085e44a82cd0772085c48543b9912a0b34152814b028a12c41dc8203039e18ac31980e1119e08f415c88b1034a20e21dcc2cd042d0ec642482a5029605141d8891f11d224741dc82c9002e080c3c3862b0c661d1c46b864101c208f415c88b91eae211a1d8c2cd07d60fc43c2880b076238746c288de87d7222413588e711be19bc76943b991d209ac48e43b192120b4447243af89aa3d021d2c4d515310e6e1538f650ded0e56254863108a61b021c2c4a51f5d0dae27d850d04e609dc32e436789822a9a1aec4d308ca139a1adc4a509c10d460708d2a869f1b3c6574345813e04621a1c4a5090d0cee37682e31a9d08be117886e865b0bfc48d88d50c6a241a17fc2ff119a18c4469430386ae30ca17fc6330c72241216ac2d5056e353a117c85501d22122095c147002a007c0a588a1022502e628485030e3a0c0c38c404190320cb442a80b905fe0104132800d003e045c07c812b10de12cc1538503002a051413e87870e8e1ffc0e68e491e5e193443b809910d208bc4318d8d064e32fa05cc0b9111d0bfe02082f710b508a6133827c808304f405c888f10aa0ab417f885b065a22140208d27112901061568145030a08a442c8787008108a63ff8747055a08a217fc85b10320bfc196c13b10910bfe42a8145065a225426a818515320bfc16482cb11750cb61568f6f0f0e1d1c3ff822984521a1217fc2ad09aa061417f87470f0e0b9c133885885ff3cbc2f1886905fe3d02185c01500363ce4063430385c217fa180c4b308e6139a095c0b910aa223c628884881731b3423b800d002a021c180850308da0cec23984fb0642007c07f885510c60c0c074884908ee003400a8087096e140c0a3814505863b7c09580b90daa1f52181c303069a0d64633430397620d045d743018d9a0bfe239886e8173003400d8ddf1ed202e209ac00d003602d42e88134853312dc7a085c71cf50a5e006801f0296051411b82350ca203ea14ac6eb0586353a147c88910aa18cc447427f909209c604f884e84df16d4137871f091612546b5828d0b4109be14482931ad6123c2d042638bea1c8212ec5531d21095e1e083c712c509460b48da8848b0f1c11cc3c9127108ce26f83c71946284205bc011000e02da117c4b3061a35bc238849908290146028871c82ff131c0bf422d87ce042422242238d2e1a4c02742179c3a1d341f842158e1a002c6ea41dd854e395417641cf854a1e6c1f841cd8e8e1ffc48641cb81c23f320e3c4d5096e1c74028871e80a712ac07487ae805700ac02987cd1d3106be6bc883a835b00b41ac80531e0506967d08ee680a3155c6b5859900a106163458f42830301b419b417f89461382021c043038e08bc76e417b8d4a2cd434f400f801e295a0bbc00f14b505c60078fac82d7003c0b84167801e317202cc00f00b1059600781dc82c7003c760415f801e29520a0c00f0fe5))))) (q (q (q (ReplayFast.packedGroup 6 0x75416682f3196e21aa179c4d71e81075640d81d5077e21aa0eac4b503a90b5e0ff864485ab04ec4254227861a089c3158f811f8e168c2098dc4858309ac6a242bb8c561be42d18f80856f04f442e42b18c620fea11ac2c302c908c625582311e79079617c82fd0c6212a41fd8f3483ab086444b414189b63852078c16904ee0b640ea81e48057092401540ef828204da046c72501ea07fc15d827301e208d40008717011a0a5c0a380ee852f07fc13980f10942008a138c27119ee0d1c681427186be0d4c67842278976089c69780e1100e29fc63a42418b76013a111c58d070d07be13582691389071e4e8826713e906be2528dab0aed05c616682a7087a129417586b70d7a332c7c3400d85ae0adc260800c82d733541248c8680a3271c4c080e913f90036006805082cf00341114165801a071a007c00d001d000e006800282c700347be415f801a204a0a5c00d02e10526006816a828f00340b34059801a01620a0c00d02c904ae0068162825300340af4127801a0502091c00d0245044600681108203003408040d1801a0342061c00d0185022e006808a810300340404071801a01c2083c00d0ff5017e006805e80bb003402e404f801a013a011c00d0045016e02d8e4681f3134c6ba401f8e663dba00ac0a502523322006c819001a007c14b82b0801b003400a81ef10b5005600a83c9078e20f200ac1af001a079c00f8015027604ac44d88ad11e220ac7a988f2802b07ac006c00d03e2049c00a80f9003e041c46c88e911ce22ec4718da5052e1e14470880b03e9041e00f80f9024e05240d78241028e223c08384a5054e072c24382ed0c561e14405814b0996141c7c385770e221134333860b0dba244a0a5c3c9108d051e09380f90292007c0d78241020e0034132818f04fa1e143c3880b0ffe052c1538e5b070a168c315827112323b244808147027d09c626585071f0e15dc388844d0cce182c36c8912848303e447883d71055052e462891f03ea24520a4c01f04e1049e1608126828f02cc0a44127801a049c19d82bf027d049e0f8800c802b00340f88015058204fa00ac00d05b6049c284850301f20afc16a85fd0482069c00f814702962d2c5ce8015025a09640c7818d06d60bca00ac01503a2214a179caeb169608f45c88ba10a2a150c01542d58dda0b746a742c1803e04f4138c29710b5049e15f8d4e81f307cc006401b89660c2200acb071a9d00360068015003603e40938271105622b445e88ef0276226c05a809f018e03045fe4271801a006c17982f5027204f46a780b5113e20ec459809f15f9049e07c8127079220ac09c881e824f206426f800d0036045c05a813f05e60bd46a7827115f903e607c82c10792209207cc2c101f20f2441140f9803e3b1416582ed0f0a1da416081991f6a0b5425281dd0b460b0400f812701f10b56422891f0e9e02f2160c01f052e22fc459883b00420b943b6891106760b041624297827604aa07cc3c9094a137c41188250596077407c85b1106a3a9414b8830824f3b14006801b016a049c19d810705da1e1440583c9104a1bd442342c182760ac61e4887c846f18cc2434145889e36fa07cc2a705da1e1c3ff814b028a12a43f88f35090e209c420862b04f203e411b41498292051415f81c885330f7c2328444852f37e441742958a2a1aec78f428f8a4e149437f41138016001c089427f856234dc37c4263859a132c3c7422f854208ba12dc33b1e9508b626d822c84a70b84131424b8b7e3d9a11ec001166d047e157811e82c3050c0b0422f84ce092a10ec2cb0cb1073e0e08f7a839b09ac23c417385c605ca0d6c2c10b7901460288db8826b20cc270401f803e206207cc1450576101442440b98a4606b2020c26703fa087200fc6eb00820b046a782f3058e0b7c16d83c9003e238407c89110042234447782a104ce0b9c3c2880b017103e602082c1067502e637a88be8083007c0e6804105be03e2020c1cd0082007c0fc80b91ed103e614a813e81730b0c09f4041803e21a41e8887c803f04ec0e680b9039e07dc05c8135003e010407c401f8172052c0a282bd0fa63da400f823505ee03e61df88ea803f003400f80fa8083010425b84fb0a1a171c14c83ab1e2e1bfa05cc0b9026a010425b84fb0a1a1b3407c85c71ed20eac37f82bd1e2d03e607c827d0f0e1d1c4348eeb1091080e25b84e681f301041dc80b91bbe010409a86eb029203e415e8716820f0b3416588c6817304d402086eb047a02e408382c1057a03e4117410785ca05240a5833b053a212416f820281731bac0a4814b04ca09f43c2880b01720cec14e82df020e225205cc26504fa1e14405823d09ae0b9402081470292052c14482c1057a09ec05c8cdb112a07e476884d1025a3ae4387423d89ae04d417280410dd60b1c1668d4f05820af407c8895017208ba07cc01f001a03e40a2827f047a3044600821311a502e613d80b9017a094c45a423d84da2152117cc17109e027c1e588a28407073c15282ed0f0a202c08383cb1231073e1e588f08083103c02041cd8dd60b520e5c4a503b904ae006801f0256072c23280fb039a08bc2368465065a13ec286865b18e50736424888f096204ac0e5846508da0a5c13284fb0a1a196c00f800d01f60fcc22681cd1112351431882cd0d82199c20641cd896222bc0d288348397) (q (ReplayFast.packedGroup 6 0x1e40a5838f075101e6096806b0c5203cc07581b309b6092a037c62909b603cc2378447088639c4346849b02ed01ae07980eb0366136c09680ab026634cc05984c307920afc035814b00de37d41c78c050b46172c2e785bf009e088432d8601034e106c19f857f00f2158c115823d0882063424f842d029e3adc7d181cb078e25c20a7cc8719aa3434689829519c901e60b681791bee1ad44ad89731f46072a035c12d0266018403584db1a660fdc19f80f301660afc0d3841b00f230140e4822b0b9e16fc2bf8dea80f3004407980eb052e136c69981b3009a0fdc05580b309860f2408b81a7037207cc300833f07260eb424c844b149202a403c8c15184230440a78c1a81532f7c1d98bf080f301e401387370e7e02a203ac15309b604dc14981c90b9e16fc0b780750106063477b8d711f0505be0b781791bd63e0c1f2861d089509e6036827900de3012115c195047a08aa0dac1b5070508f611e8afd16962de45c880310fd2376c3f143f781e602cc26184df004a11fc221849907510bd617a81b3083204dc1498d7d02960afc055815d0c52054c0e485cb0b7e18041848deb0afa0fda247c64b1a9509e60d980f30166130c15f806d029601bc1c783830392173c2df804f065e088601283a882ef05dc1108f2b1b6105de15f8a6302ee03bc3278a40849702ac0358061002209e40f981950c0216242be824b1f1d0ea61d48e73075911060ff869d02ed0ff631883fc87070004551415d852209e40ae422d891a0f9c42f41019b4e00f41c140ef8af6161c02740ab85be03ba04bc3df1dfa02bc26d82bf1c5208b4220810d025e04b4080806f084a02ac04b86211d9509c6138872c8917079c12c448189320f9c6d383a8806b0a0473b8d8d1b2213cc2b881f3108600d223cc4610391118e07982810166136c15f80d7053a118400081c884b30a04687825888c3173c2df8309088a111c1f284378cc6109640a86d8883b3bec125414987be052418483151f851066086812d020201bc6be441789b608b42228da7193510161668f6f05da0a841e38a9287f7112c1fd844287ef0ccc0b7856284b30fdc07f4205840a09621fdc44d0cce1d5214fc3d113910a3e4b4896d12d6253c0d789568503004c00380fe8247065c1d88281082e048c14784d71bbe1f6c7b482bd053e24d44f783fb083a006c4c38419059a101417344198832299220ec41d1269048e25b84d709ce377c2e387db0dfe3da414486eb14a2243c23b863d0daa1b4430c8123084a3e440218e6d1cae065409b8063071a372a212c3ad07560e3463b8e230843018c0ca428f896e135c2738ddf0b8e1f6c37f8f69051a0a24402871d0b8a012c2f8832d0c3a017c027810708fa0a3c1d383ab07020e3c04280b4883329345658a9103ae2b1a20bc935077e2832025ccaf02561b1c2e08816807300e40254281882e28920ebc26d1e7a075c3a382811939105e1e58934881711c435344058f0e1d1c4d08f3d14310fee513826d139508463b282a105960664108872287eb02f46578a5100b10f8e25382f080b31a0402c434787c60d1a06ec62301ba0fa20cec2a106b50076139815303fe2cd400e84a114e20674075802283a70fec20241bd836a06f414e4197945224d41d883f5032e28ac166840b13421e2c3c3874703a5102e20c81a70276261c25882cd10ea3dbc0ee84870f0a146c405840a832f24d40cb83a5144a079c4d08f53082d065e49a89b71b4a1e1c3a381971342074e7ab8416832f0b8c6d287850ed20b2c20c8a0d0276261c25880c10796289465780bd0bbe17c40e981970842289c11b89cb057205ea210c3ed083b0f144ff4419883228ac166813b196e261a20cc419136e04ec1d2898709fa289220cc2ff082f04ec4c3440b89a2387c3888eaf0bce17a42cb861b0815089615f80b301e60a7411281c888273d5c0608ec2881b16cc205c7e10815075623882ba836306c4190416183aa0582002c1d50009102e0ea8780880b07543dd43fb83aa1caa1fac3b1027a27ba1f9cf911cd90fb625a847704310fae69d8f6b0be5088e186847504450ee616581991e4a3cfa1d8c385144505ee602817a870b0f2449a436b84f21b8a15dc2bb0ded06c600583e8811f3a742d780a519920a0c04781b086bf0ae40a981ff07d50d6e1668d251cf90d4e2398f4086a30b341518f7485d71e143e187fd05d60d6c35e8384868f03b473c432d8aba0cb219ec62b0b46393215ac2a505690cee25e805f0dfd0cb66ba833d00da3a52184c68d0d06013a137c5ed04dd0bee7bc83df09ba0bec74a42538d36094a17fc2cb196d0bf635786f685f3136c0808136815b02b4058802284ff16b413f40f587be12fc17c8657034603d43928d3d0831059e0b384d907be0b8c0808f79026e0bee6cd844b08ce32a217cc4c507be195c07a8467082d075640d83c903a90bde171869b1f6107560ea887e85eb0f9c08480eb1c31003626e800c85e71ffc3a3864106a234ba14cc4d30531075640d81d5078a219216ac31d0636001c61742b785c205920f2cd4904da34da0eac4d703ca080c0ea889083cb075415b844d08ee11ac23882d511160bcc16681e510f10bce17e8891112e21c41718165057a215c029c63500a5079617e82fb099e19bc3db8e1c83ab07542388477089a0adc43881e51115075640d82b705aa) (ReplayFast.packedGroup 6 0x272411780e30c5e0582055c0ab02b726747a9813b130502ae17182a713b60b2417687870ffe1d1c3c2877309aa1bb40cd813b130612c408d811d1e2602642d1822d142609ac6d182371416272417982b91a760c4c50681c903f619cc0ad80ab049908b607082c90dda02f465785f7024e0fac4e481fd04ce1a3a115c6ed045624e43f289a5045a27840c28a35048604ec3da898b139e1bec775424393760bfc11ec13b131508b6164813b196e262a115c2a71d92201c40482ef0e66369411581e7124e3bac09d897884570a9c764880705de08ac4928cc90276248a115c2a71d92201c1778eeb0fca363a112c9f113d627cc11281170f91031611580c5027628ca062c22b018a04ec51840c58456045c06287c913e10316062822b027628b2115c22b142e264451c8a3f09fa24fa115c22b045a28544fb898f059a32dc49e422d818a08944f5422b942227cc4c582cd196e24e2112c92d09fa25fa0e9c3290656074a10bc1ff02a60ae410b422185721c5a055c1030155085e3ff87471c3507be2ab817a83c7184c75f4171854e0b34265843d02e20bac3c3880b0ffe0bf47c341d185463a741418cc9014a29f20e3c1c70721072e2d585af1351071e2cf829c83830f3c1e8893882ff113c0bf41b980120e120dac36d1d5106ce16c8216835f145c181417988e614ea0bbc4a5054e04d2040c2bd01021c0a0b7c5ab039505b6535813e82d70a8c492414f89b2292c34d814e82bb043c34d82fa8057152c0154085810a05561888380829f078c12f414b8dda14c20a4c3e5074105066c38c7b04bd00260f88008825f036472c4101891a3d7207fc64f0b021b8a079c2c90596251a077c631090d03b61ef84691df903ae26c8252807b1d4c01e89688013002477440d79d1224ca06ac3c707762592004c1f3001101e675a892c8013002403c806a812f166c6ae4035812e00d44eb40af9e361c7a04bc03513c609b44e14079995e1a5c3498dc305c61bb403c819b012d007615f801c812f0044112407985c61bb405e8caf1b861a4c34b8f1b0022067c1124075878e24e2038c3c912590026004806b8792011a034c27505ad011e1dd8930807b25cc31c8950806f01ac499403583de071a004c5d1001100462e785bf009d002600480f30166130c1e482bf09b6083c0088037006a0f7c05780ed083a1064055813705220a4c6be807106660cc401e8469012d00f63028d7304f605dc22f803d190e312c66a8ce51a2207441218946807b117c26f84331cea0f8403a804f0a561ad44b9850712e900d601b80110012083c05983c900d200f401a80f30502363427f84f30d1a10da01ac3c9007a116c0048011006e24fc02384db01e610d409b82c705be00d4713403d879202cc004820f002200dc03480f3050211bc03c80d5083210fc6d3803d084a359c369838680f311bc19780f30502136c05984c3057e04dc1498461082e072421c8683083a05540274069927e011c26f85dd051e09ec0bb82cd00d601e4034847e80f309ec2ee8d1319ca1d4c0e3895880d7117449d4069889a10cc1b4836f1c4e0eac35a85cb089100de0088009041e136c07980b309860f2469981b301d6106405581371ae60a4c1638d7d02960ccc19880370c520574190804f0b7e326c20e403788b6011c26f893f08fe312c6d78e2719aa05ac0e8894680230024008803700d20f2403c406981e602cc23780d701e6083c26d846f1aee32d405982bf00d2035420c812f01dd01a6079828108de136c05982bf02f2110c1888461193500de008800909b603cc05982f48023002410783c900d209ec035845f002233941e080368023009426d80f301660afc26f814f08fe0044003840905f20a4c03a81c1075501d60e485cb04ad01ae07980b300d601d406bc0af01da10640a0407580d600241e4820f00d205dc07980b3057e011c49f807501aa10646d3803d06fd01d626d83fb02f2111c1f283e715920402035c0090792083c0348177089a119c023893f059a389c79d87cb0e6617ac03581e9080901ae4a28cc3129501a626f800909b603cc05982bf1a6606cc0758419026e0a4c6be80750295011e25284a312d500262e8806b001201a403680d709b603cc09680b30986011c3468e290902111206bc06b00d203cc234848a808f04cc079809704b2035c0cd804708c603fa04bc4db09860f7c04b841d0291035e26d80f301660afc12c819b08f101a6004806b00da137c079812d09b601a4012814f01ae36342ae8d9a80d3136c03680f3057e01a406b80af01da32646cd80ab1c0618742e78e831be9035e24580f280d303cc233848a8013002401280f3025a01ac15f813302de011c034816d01fe035c61a417989b60504116844282ef257c4ae895b12aa06bc4a6416f81e604b403580b309860afc034816d04b205b426d819b039212042e785bf0612112a0b6c469028101a626d8009004a137c079812d00d601a40a781410915053e23f83ff00df0e3c038400981e604b4035806f001103be53180ef02010026096800880df004c003806e801301ac079800900de079c68740098012079c063406980d60f24034807983e6095a034c069000e004c079806f81fe119c0a0406b89b604cc03785d100d501be07980eb03660afc13c406b81e604cc15f81b501e6136c09681330166130c035806f004a))) (q (ReplayFast.packedGroup 6 0x340384165801a3ba20a5c14b078e273a006c1eb02ca0034035416583e204e40fb816f02ca26ec4bc89931ea6249a0b2c00902de0f1c0a5816503ee26944c58939022a066437381f7037633043198745146a32f47d489e082df07dc0b7421d829624a210dc55504bd01be2c68223061a11d41a3837d00ce02b46e2806f0e0d08463448cb281a3190c06841fd865a32ba0ebc6871ec506f6136827c82b712a40ad4001800206f200ac06b0029074615281d681df12a40774135899604d20bfc6e502fd04d61668134827f13cc09f41c1891a392a0abc1570959052e105800903da0912046c3df0976052c1c6808c8347312c1da8cfe81ef0f7c07b416f946e0f5c49e416d9876013a0b5c2bd1ed1059e3e2817e827f160c7944009801203d60fb82448013002403840d58a36103200ec26b0039023618b831502cd015e13982f6803f0a8c527400987920024493401d8ce60e52004c1fd0792002400f80571f56172400e405785ca0b2c7d5805701aa048c263808d094624cc0d187250b46026410e892481ab03d406a84a31265035616584c90119015e01b80f500ad02360b58dbe803b17441194009803e0f247d5808d0012065c26382cb127624f4252800900ae0072046c943127624f416584a502e20b9426f82ed068603bc49f878d0c5613743c18457024601ac0468932803b05c40bb893f04d60074495408d87be3dcc3928e8f004a33a200fc01f011a03544d6813f091e0f3c4d9413f85ca137c4c9816d0546349c4e040d5811a007c303813f079224a424780d4827f023400f82e509be05b41e4893f124a132c151835a811b007c17284df011a249c494893d059612946d28fbb02de1e3449289310f0606e40bf8f5b126502361eb801f803e04fc4e78a37011a0704508413f81fe04fc4948f9d1f1a02347568923124a24c42d181d0827f04fc4d682cb053e17443ed899507c625ea09fc2e509be3e7409f40ff879224f2046c4c114cd007e07f82a7094a137c00f89cf127226ec0348da505960ec43c3878d098e07041ea87ff0f0636fc5088a0302fe113415d8a1c803f137c7d48211135a249c4e080690762023400f87ca811b12941e88f3b02fe26cc2268455136a26c4046822712f108461e4892904223d1c3e5421189be01a41d882751f5224fc2528f3b02fe11347b689330b1a19447e786de81ff08e407f83c9125503fe0fe82a7094a137c1648211025620441d884c70436099407f844d1b7d086e26f83b1098e193c2c082c9054e129409a844d06d5084610882178792249a108c2c90422099410683430a0e18ac2268da50b1e1e1436f880b0731084616482a71cb614042d187851016083426587110bbe1672106c3c9127d07f61e48928835307f4154878703521dbc10d41a98dce1e143c3877d0ffe06a2103c4b11f7507ee2e3826f1ed20cec14485f10e36154430c41cb9dda0a240e4cac50756041c38e405f80be013a0d6c38f004504663a38f9b0232120c108404180821d24106404181d218d4020405387ba114c0294165855a0acc4bd415b87ba0ff208fc3dd0efe368a08ec2cd0c763872071c4cd1db1028e38f871d194a155c78d86a5085a3bea050c2bd02c902764be867d130d00560518014811f26f433789b6810328ec3378a2880bf0b640b482770222081a00ac05f03e60052025c1291e85005602f81ed013a017c00a899d13d626cc02580e2802b012c00a89af13262704166813b1d3a25e200ac08f023a04ec0ad813b0142012c1df8199059624f4491893f096e12bc00a8f490dd2168c08f8d6b057a24a2025c08113d626744d989310596066402580bd0276177c2098982809727ac4ce8931142a12dc13780bd04b6177c15e80c10772012c4e4826d1425020604081ad135e264c3f28926835b02040d689991d9e24b20d6c081023b04ec0ad85b1002a3b3c4914081811e02041df8926810302f42f885ed0276056c04081ad0097012c3534081823a02040d6c3bf1279020625b8080823b0b2c1df8923127624a41368f4881c70d4450b40a383ee017a04eca0f077e24da02fc0e3027a0274051805f0239056e4bb82ff1249017e0fc805f13d6023e1df892c80bf017c706893080bf04ec02f808f12ee249465b82cd0592056c0c28996811f04ec04783d31245017e09d805f035a26746ce8a16835b056c0b0cd271b3a0a944bb415b9356023c4c8405f856e3b5c15e82c30bee17e41de8a1313062724136827d0f0e1d1c2f18a0b0676017c2eb852f07863f1423889fa8147028c08eca11077e24e2062c2a11599028e04e83bd027627ac4c182a50146349c50b40a58bca17844e040a3896e06b204ec0e3027a0272050c0a5014602844bb40a592460294492409d818a1bb404e8a15146e27dc518815b030a28ec49e81611352072c0e8811c82c305844df82ff0239058609d87b5131e274c775826d1f41056e4fb89e50592285449e8cb7023b04ec4c7409d813a038e6bc8936813b089404e80c4815718cc136821e813b08ac5088931013a038c4d98da50f0e056c0c28a130276260c10b80aa81c708ac04e8a111262056c0c28a130dda04ec3da8983015707944e4409d84562844498815b142224c405589b3054e276c16482ed0f0e1ffc3a38caf0cce04ec4c184b1023604747898d2f01c2026404e809b0b4616a42d2862b1f2a) (q (ReplayFast.packedGroup 6 0x11f40d08315075a0e34051409b81fe01040748051059602ac0b68607046611cc00a84b5148e0bb4172846d02461e1c3ff8747130213544978861140e081c4fe8e490c8234bc789899b017a039c072862d07f207ac7bf8e6f194a026c31b85a503a633c40d8841c81bf0b940fc40ab808203a430382e502f607e2020c0ff02760104028c0e91361010649780df0082260415280bd0bbe213402881990211014616587850ed23d7a020c2cb008226040868a0512c602ac55b84b11b4a0bc424381dd04061e1c52f862b0b4603843a38e4901323e52020c98101be00540868a0501fe0b942e880410246014416581ad12c6297c08c87871e7e09b417180a1139d06b600a80ff01be04341d781fb08f9014606f8015021a28140748a7902d607ec536805314ed010600a80df0ba226040868a0501d2370c4ec8051129229e4529816b03f6027c536804114ed01460868a0501be370c4ec826b01d234c44c082a505ce1e1c3a3805112c6046600a85d114be1d1c08c8f3d139e1f4c556405181be26041528015021a3da40b585c706ce07ec137828900a23bb47c581c8821b05b406f8a03130203a407f81851a6202f42ef804301d224bc4d88a0701823e4c084c1f3133503a600680e9141103de26a86ed08ca1c04084810d01ee06b2074c0ff074a280c1e5892e81572adc0558a8c81bf2824006c92f001a266c07f80df059a1e2c3c387471eae08ba006c00d01bf03a4503400d81fe08bc0f981f113b2037c50281e3001a0b3411289ce81bf0a9c13580de83e307cc0f1800d139e09cc1af41e381d2281c07f81e31f8208ba0f1c0ff09ae0b3409d8981015600541a98a0481d303fc09d8015001a03fc0748ddf140503a607f81e303e20d7407441f1801a280a0f1c981001a0b340f185c703e1078e4c080ff09ae078c11b804308fa3d0211bc00d059a07c20f1c981001a0b340f181ed03e3258c52f830b1559078e07f81f1140a1c240f1816b06ce3bb464b860500a203f469a8619031e31920f1c00d14f20d4452f400d859a05b44c082b5001a1e120b6c13b01fd03a60218a05002a27fc0b587bf138d018e2468492808708dc02180150c3215d42c0804306ce3da431e828d02d9010e0218210808b04e40b280e902dd010e25b86b90086184436888168087010c1b38014808711cc23b840f0c8e18f436a84b70c26377c0218e091c4634b418d8045075a166c2104043896e184c6b581e31bbe005469183ab00c6010c7c88e6d032908de2e3801484670ebc00a42079406081c503417b8ba20052057c2b905c602f46578557015e05ea117c13b130108b66968533020e10041c6831e84571f7c3c841538c5603840a9422589620a9417684870f0e18ac3a383050745088e03687a68423005410887db0271084600a8fb91b01025604a829c840b084414e4119822a0a8408c414f821e053c1074023828e08140114119813e0462110c4c10029087e1cb82610ae605c20cdc19b0c16183468a421d8bba03f406b803d18c5085e0ab8d28841b17341204203854a1e6c42641f584e6142a0f8c4d308da080a0cfc3711d61030e0618d96833734743078d16815f1354149819b033e02bc65641eb866a37442ac84f88147028c0948cac82a71bb40a98f0f044107a623b8202837b01bc07a41b9804203d20d4c17702961db4004419d82ce047c07a826d004205920bfc379007e0c82004c009134505de00489b882e300241ec416f8012286a0b3c00913e1059600489cc82b700244ef414b801228ca0a2c009145904e60048988826b0024518411f801228ba07fc009140103d6004893681e70abc1a240c388e2327a03ac6ef0de2013a02cc05900e30b84656405980b23b5a037c0091af1011e164804680d712a408f4047855a0ba43d08485035100de22987ad02b500860048020801b202c70f400981ea3ba41e4800903d600dc49e84a5001a24fc49682cd0012011c4928fbb03da24e2023c00903d201d201bc00d127e24b401b81b9124a01ac3ed806e806f00dc49680471dc224ca037cd9d1271011e006893f043a0b341508046806f00dc006893f127624f42528171027224b201bc21d027200dc0378071037224d4496892500d6367449c80c302ed00de037892d126624ec01b82a104da128c09a407180de059c49640098012085a023c4a309960512004c3c901e6011c038800901fe0b4c7d989230bd61bd41e082ab00d6389c407892f048a11343ff82bb1f7224f207fc0f3008e01c407f80088237263c2f18a1e81ff248c1558fb30416035c499811b18a21d1449e880b00d607d47dc893881e70f240238071001224b407980ff124503ce079800900e224b4035816502de24f43df8c55127503ce023800900e205bc49180f3126503fe2f58262808f0f2409c814b00e2002407f816502de05fc02380b30b9624cc6fc8177878224ba0a5c139029505be0dc8164829701c407f81650296172c75f893c82cf1efc49d414b8b92052a0b2c92506a224b20a5c3bb12cd03fe03884cb001224b40ce893881e7059c2f14071801a0832037c93f001b01bc0068f39001101be0a5800d82ca00340b782451022048c0388a6b1e723ea407f817f098e06f41e480f31256099c0bb8f6d00de011a0dec3c91265059e3a3816682df0594535816f079224ea0b7c0ff0f82202439981bd00e3) (ReplayFast.packedGroup 6 0x4f44fb826b03c21e1c3a38f3d01e6287c070846507be03dc73c8118802f1c240078a3b00d2015c4f28015026a04f44fb826b0276263c26e8caf03e6199c02080170f121cbc7a0844d08d605fc36140698e12003c09a81f3015d01663a287470f621e1c426839f04fa26fc4f28265036607fc7a286671d79004609e8010808718743304041808627cc0a2801500b2014c007804105c628d42e88235014226944c589cf1272074450e840b01f1016600a8069146e17440348a37127201644f0804313e60b340a289a50f1607343c28787146a04ec405874713160b4479e8a2502f22872034c939008627cc02c89e11106051400a83930276262c03484d1059a1e143c3880b0e8e1ffc75787110cee15142f3806a80d3010c7b789f280b3051411e8059146a010c4f982cd054a01a45128d251d6501a649c806900b228d4268804313e60b344418145002a0e4c087806f0f0a1e1c40587ff1d5e1c4437a86670a8a19a42f389bb053201ac50e8a370bc63cf437589cf0f6a2692037c043056a27ca034c059146a134402189f30e8a1d1c40587871d5e3acc37a83f10cce28944dd8265021e3b5202cc04313e60b340a2805900d203b409d89cf143a03144c5405989a2010c4f982cd028a220c00a8393144a016451b89391ede3b4c3c287870cf219d440587470ffe1c442f3823d00d734bc7898f5701a9016651282db028a135c00a813b03d2262c5288059049604440a28e39051609dc36d817d1a7101660a489cf0c56192450e81eb04a1010e09e8144808328dc4f98709001e28d43768145027624e44c581e5139e010450e863101de06ec16482cb134a27843da89ba80831c240078a35028a04ec4c581e5139e24e426a86ed054e005425a804113c207fc02b805d00861e1c3d9884d04fa26ec1328d3b036605a46fe89a50cce040c09684cd037618ac35e823f0852051c1ed8e931afd010e25887470ffe3d5c3208faf02a62692020c709001e28d40a2813b131607944e784b112720a9c164826b0a020e6c17881dd1d3e1e1c31589a50b4602643a3864101c23e52008c0f503ee01ba007c0530017003c0f3800a801f004400781bc802307cc005400f801607cc40880bd002a0fb41718cad0d0e002c3408011096a13747bf8e6f01163bea005c00b001200541f681851022003c0898acf017a0b8c6568059124a2684073813b025a02c46248c1b01922f7a007c0150016002405e8e95027a003c0208284801f0b8c65680bd096a137440883f50086003c7bf8d0f1d8e3bea005c2e31022005403583ed017a32b4005805984463a3474a400b85c601ac65686870d0200541f684b5043220dc36380590016083440b405980d6005425a8219089a1374180813b00b20b8c65686810cce204402e80bd07da024409381b11df5024600a8a51127a287c4c783dd1e7a1d1426680e7084d01660358811002a0b8c65680bd07da12d426e86f3008204ac02c8ea30b12086409d8301027a1b1c00583190a6e0a1474a8dc707de0b1406d817280170b8c6568681017a061440886ed043204ec09e80a3069e2b3c10a800b02ae3a5410482c5012104ae00a86f3008204f40fc408b896a0c040d88d2280830b8c65686870d0202f41f68185096a137437683a5027a3d0409585ed011604ec604822f069e20dc363813f042e0564020413f858a0812035c2e31022005407a81bd017a04ac0eb8caf03fa17b427b85c30b0203e409f830f02c61b1c0c3853880a7096c131805304ae28fc0a58015127e135c0f989ab034a04ec4c884b11eae355c03541a588ee3d02035c25313f228fc153814b002a28f479a81d51441014e49f814b09ae094c4fc8015096a04ec4c88115054a096451c8f41089a098c00d847708d6288451e8a2b0956133402983dd13aa05ac51f86e7045a0694035830713560e242e583a684c703e449f425b947209661e5893e84af094c4fc8015008605ac51e826d13a9094e09e814a849b0ecc1da8c40849716ec40b424581660052121c0630b25090602d82490f3108e609081d8846f001c190422f9a7e2ffc1d64037806e368a116c2b11e6907be0f7871e845700fc18e84b30821046626981191c2901ee19f807a844b0cfc2b4421f867e15b20b8c33f02e100361e1800c84230d64006420786ae0032101c363001907c622c800c83d7114400641e3869a00320e9c34b0019071e1a4800c835b0d0400641a186ca00320ccc361001905fe2b3800c82f7150c115402385b6008a01cc34b007105b61ab821e81bb10ec06e415f8a5205fa050c0a10371052620781b880eb01d40af41198966134c14c83df1a56157420a8d8d000e08b202ec12300ba065a086c355001904260918ecd032d03fe0e3849e81f30f1400640738ac201cc07c40e99dda3632073c327001902c631f8113016902b60a4808a8157011c0ad4093893e024c09b40a3870209c4006409b816202b40a381211961014610881bc80832b3c0ca400d801a27a409e80fe801b003450480ab140e026c502805105960104055816d148e0bb43c387ff0e8e260407f87c71c9219046978f1301de026407085a301ce0bcc02080e900a20b2c055816d148e0bb404d8a050f0e1ffc4c087c71a5e03bc3a38e49013219040708f130b4603fc00a80e70c56181c051833c81cf18ac5448f9514b9028e17184b509aa)))) (q (q (ReplayFast.packedGroup 6 0x56465781fd020e028a00cc1f3013a046c0fb86190be217b4087801b1e721bb405282dd027a09cc12782c500323b1c07b8046814b063408d810f003601bc07b8caf03fa3e5c051807518be0c8a04ec14b002901be005805f80be043407f405f81ea0052007c53f0ad6379402d400b80161b5c088811d024e003c02f806f030a01aa037c211040e2fa2035cbd9034233da007c00b0dae04440c680e880170474088800f1f4e002c0c88056801f002c08880a501461f9c0808111023a002c05280a31bfe065400a8127039e01ac0088123001e133c374806f066e37447c880ed04be04e4123842302ce02744ee89970712045411840a5823a067c088800b012d017e08e819e804f081c645400b82ca0444093802700be03a46f184f309ea14bc0f686190016181202fc027024e017c6f1852f001e01043848d590335017e0138165022203a2013c0f30222049c08e856502be20dc2c78027014a0b7c09b81df001e017c02040a58c02159403480a50081009e2c7812d023a04440938f61022620dc294815f0d96159407b80f3001e01042be80270c02017e2f08068804f049c078805f004e3bea0b7c54f1b15059e007867d1255059608e8127022206120a8c16f190904a6095811b01fd025e04b81ad040e340a035c165034201aa022c10f008903a60bc80e903c62fa2074c1d302f1025e67881d319ed02464f7816713e900c637683cd093e3bec04b85b90095000e001803117ba074c5f240318342078c6804027885e03740b9400381220054018800301d233e40ce8d8719ae06943f386651912347c124805b0eb61d746c987430352106c095842b0252399472c8c7718e230746638571004e144427981511b1a082c14041a9834a199468f8d8719ae1f9c644805b0ebe1cec0c281810812313463880cd00ed06961018d0a833b001c67c400397122d94294800281d300c45ea8be5000f14a42a980071e420c7a003c0f50a523e9c6c8812b000e0c8409480fe806306845ea803103322f82018c19d02520b540ce812918ee2f0428c8435177a10cc68f842b023a04ac20d8ae31cb22e946c38031178e016c3ad8d9302a2082c04a8bed1c7a03a204ac6ad012906760c08ba91d460edc5f54185866e0cd4279823682ff0c940c8817f007e309c1da8c2482ff05fc0e9820718cd05fe63581ad18d101c603885fa82f3340c0d08bde82ef05dc5f181e319fd05de10181c717bd025630d809482e7356c038cf7900e232920b7c1ad190505965db820717750316062816517a606b45ed41678cde014a0b2c1e3042233ba098c1710ae604c2006c00d01f224e20aec0f51a9902665fd80cf1755002604c800882b735b40044159902e00220abc2430011054e115800880e701cc004404b8096002202ec05d0011018e03180088187030c004407180e2002200dc01b0011052e1d7800882930d7400441479c6600220a2c38b001104fe7a08008827b3d0c004413b9bbe002209ccd6f001104d63e480088257134c004412988ca0022093c4730011047e2388008823b11b4004411b88d6002208cc4b30011044623b8008821f1354004410d89ae0022080c13b001103fe273800881ef139400440f5896a0022079c4e3001103be00484b50a9e393c69185fe81db03b4108820717cd03b667a81a117ad03ae63f841f19c50236046859481b71ea411240d597de078c68240c98166086c2ca40c58406071c0868bd0816702346af40b182e21ea410f40af85920b02050c2e3014101fe03f85d8801300240de81ed015e06a407a40af83e606f2055c4cf059a3494757406d930a00444c7897f023a2632028c06d014500260288008808f011c07f409b8dda137424f4099896a1e5204ac54b048102362c2808d008102461088bee811b162c006408b895209fa037c06f0422081c5e6406f9796068466e406b84223202034cbf11a2e078c7d38d0680b305ac0fd8f6906ce171c13781ca80af015c0d681e317b1015e5ef821119e1011e04a849e808b07bc38e403b8342343201bc03719e608445f14037821a080c5ec4021802a002409d80170042003411383cb124500860048471001900260de81f7002a00840dc81650e12003c08f803702ba056c13486ed09ba1c041c7808d002e18cc07a816700ae0eac02c8047001100de0dc816f00421c24007811f002e059415681f7033a059c79a88090e661fd40bb80eb0452056a010c0f50e12003c08f80170dce005400883b102ce008426682a702ca18cc02b803b02de11ec2ee8f3507ba12a42298037045a2e043fe8489008a0c1c1c48f4c807703d407c80150976005c07a801100ae0c3469183a7020237e400a838f195e005c384800f023e004407a802102ca0164196803a80b3059c00a80b303ca04e201dc709001e047c07a816700420594319819d002a0024023815b0d2a04a434c858302c6398c01d809b0169015e384800f023e059c01081650c66067400a85cb0b6e170c6578009025202aa00bc93d002e274c384800f147604d400a8069008204f41d783a513ee04ec4df82a104da0b2c17387870e8e015c08d4017927a01ac09a8017143e015e23880f8802f005c4d481350276263c02b801113ee3cf451482af0e12003c51d84cd00b101ae119813480d30f2c49e4057802e26a409a813b131e1c240078a3b0dda005402b89e5127a) (q (ReplayFast.packedGroup 6 0xc5f4801f0016001400a8019011a00245ef80071b0e36447d386651c1e2f24026841b02922fd45d6824900b60edc3ae8bf10e86184408283ab01a608e45d9400980062fa400f800b002a00640468025064a011c02b812b029202b4294800918ee3dc406a801d03e62f0c5d381ab1ae2269c4d4899f0c622fca00cc54f0aa602a2004c00700161f44023812b029202b4022844a8007007c00180090016015c00c85530422383c62383b70c2a33ea004c01f000a00340f1800701f218546838e4318da05f46698547031e01dc67187350c0630c2001c015042201ac074801f000a000c0c08ea3189e0edc034400381d200940958149086610ac72c8c771a360e8460f8ccf1b0e0024001401f82ee00dc00f80270332080c5f4402782ee00dc00f803b17c5007e7d3812b029203fc07a8dac8013336428e81ab0055001600a80051906002400f8529004e32140e381e3190e2efc0058e431bc6060c7118c53029231f464880430326062c0598c7f019231e411d8c9304260a6a013c01f001200140038c82803f00240028c83191606840e98bbf1d523212004c0051906002401a4005803e0014183821102a20ce45df401f800a007c1b78c850766323c00a8307076a30a430a81df01dd007e0138bbf002a00c41c98005060e04fc00f807304ba31f461480cd0172062463c4027802a0014183837b06e604fc0a38c85021e05bc1d98c8e800b00540138c8b060e00140148c030272033c0658495071e2efc614813f030e0dc403080c718f232140ed803918f900a600283cb0059001600280290059001601380310726322c1838c03075604e4019826102da12541c787930f2e183409f8741191e394408f8c7d02860124026804f18520224053800500a2045c0ec8c5280a30394499404f80c20142024c7a7190a0ed46118c288053322c3068c8f0c1e32343038027038a00a401881011f221e9c6078c85076a30a2016c015009200b401383930262061c63c402d804e322c5df8015005a0e4c6e9857302e101260138c8b060e00541c9803100922efc051802d019a30a41118c8f0a7a06ba024c015006a009c1b88c8507660ed46478c2900c2303a014c07f017500261bb8bbf06d232141ba811f02362ccc079801502aa002406780cd180630a472c83b3191e077c687810102660fa470286271c6d002600a830f06d20ddc1ba815507262efc0248c53005203cc64280551916047c599804f0012323430781710f561cf403d404f86d232141da8c290766323c02781df1a1d013e24c837519160da46428541002a0e4c1d98c8f01e603dc08f811b1d8e0fa464984ff0a0a187c0388c910c0e145435680db02e101261b48c8506ea322c08f804900b2013c06780cd180637c46144059809203cc08f8b3300b2033c6018121025d01661c98369190a0dd46458541023e016464685130c1e02c202cc04901e62ccc1d0810101b1013e061832318f214bc630860f1919012e08c8197021203440918145032d011e00a804381ce010a022cf710381010e0918fb9032d00d6086813e806303d409440239ba2199409580fe803f0dfc062401d82b2056c02140198aa6023200bc3b7187d00067cf800080130e8419140018b22011400c809d023601740fb86190be217b42ef810f00363ce40378101195e0b8c0048137006203dc05f8d0f050e1a947cb80fb0c3a01d40ac8389000200d403c81f30476053400b801d0046007c4cb826b1331008e09a826b12f9007e3738115013e12c47ab87450e96038c3b389ed003e26d200ec9a7131a278c4de82cf1f250006022861905c6043c00481370bda027407b8caf0be201bc08d8f39003600c47cb80750dda343c7638093018e01841c486a50c3a05643338101003201740fb80011b66007449d400185c6043c00481370c323ce404e80f70dda32bc08d801b1a1e3b1c04980c700c217c4037804500621a9430e81590c4a0a1c08080fb003200047a78db3043900260f9812d03ee32bc087801b01ba027408d80450032017403780f701360e2400480830216011c799804a80130054087801b195e037404e82e301ee026c1c481f71e7205d430c811b03fa011400c805d0be217b4037800900b20eac0e4808500460ddc025c04b009e0294666893a814b01140fb806f0149013e037804f014b01e404cc0cb019a2e9a027ccaf0cce0404087801b0039012e022801903ee01bc025804f0caa3112027c1f71e72040430c85df00de005c4c689a713c627d449d89bd05923e4a025c09900f2310a022c09d02361864087801b0dda01140808f91017632bc0fe8c0f010a3a5405a80dd02b9011612281b7038606fc09d809d023618642f885ed021e006c376806f195e0b8c71b80450c4a1774659804f181e3d5405b4019813a046c30c85f10bda043c3768019020232bc0fe81f3017606340b180a30c463962018c2dd0236043c09b80f71a1e3b1c0184019820206340f98265013a046c02e81f70c3217b42ef810f00363ce40378047003203d41d683ab07120c3c657804b0cce005c00e80a501da27d2052c0a512820304521401d802e041c08880f1130a00744bf411193ae0e544ee40f181e224cc00e892c820f26641ca899e81e312c408a86e71eae04943a280e313d903b649d89a7024a278a052c977148a0ee45214047813a046c30c85f10bda) (ReplayFast.packedGroup 4 0x1bc00f81910c2a063c0a48f61050e083c0078006803f0064004c00901d1007603785c706ce05ac30c8eed0c09006600a83ab0c2e025a007c00f00f1004e00f8003086a004a00bc0110121004e005847c801f003c04c80cf1759003e04c8bfc801301f40014007849a005c670400580620052001c009000e025c00a80f50006002400280671cda04e424a80231b0e03fc005800d03ee06340a080f900f224ac668824919d90026001818d000600fc0438065036a0014004800f083605240af8d2d0026074c0bf8cd91e22339a009cc6d19c6334c6848e3f1a05003e0048003007e309c0da800f005e004c711823b001a011c07c8c6d19c6084c49440138012000c031803502a500260068003007e309c0da8c59010e019400780131c86057c2bc81570346012c02380091a11004e0018607010e019400980050032011c0a481011e31006665f8ce319a6340c68485190d7605ea007c1870005002600281eb03e2107c0758cd3080632fa003c1910007007c0028003000e06841038bd90aca03a4005800908fa106c2198bf51b0e36345e48e3d012a2fca004c1490669001e001801f000a06842b280e90aba15842ac802517e22f245fa82070c1a2f640038bf30a2a1ab4007400789e613fc00584071dda196c23e831b0442056c1ce84308007))) (q (ReplayFast.packedGroup 3 0x177407e80d718e5000e005893b000224e4002800b1b3a0a8c0d3844d05ca014c49e82e3004224cc0458da304ca01e413687fd000605a449487b1029e08046d489350206199c6a04007801624ea002c0111259000e06f8001821a0014001801b03e607dc0f68015000e0024001800100a601bc00b80811f6e023a004c06f000600040298123020201b452c80ab133224b43b689ae800f0434001801b0b220004037836702d6325c00e4005800a000e02f800f0006002404b4003800e011c30a8fa70006341c09683b71891001e08081f3000e0fcc0a4801301d23dc402b4007800e017c007c7e70005001e00c81ed03ee) (q (ReplayFast.packedGroup 2 0xa000c0010081000e00a8035001600141728003000e002453580a10ba203f406b893b125209b400080bd195e319414282551d290026002800302021744029800102c224e2003c001000d000e0008003000f047c0064003927a0014001892502020024003892312662b0405780e103ea24aa004c00b007a) (ReplayFast.packedGroup 0 0x10796))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22275 : (runProg 6 (evenMask 217) (s22275,get4 s22275 0) p22275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h40 h64 h72 h76 h79 h80 h84 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R (R Z6916 u64 64) u128 128),Z2170,Z2170⟩,(R Z2837 u103 103)⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4104 u12 12) u76 76),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u29 Z1473 29),Z5588,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z7356,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3026⟩,⟨⟨(R Z511 u76 76),Z4618,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6132,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z7782,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u84 Z1024 84),(R (R Z4911 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1867 u104 104),Z6641,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2665,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3980 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1336,(R (R Z5041 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2199,(R (R Z7035 u64 64) u128 128),Z2199,Z2199⟩,(R u113 Z2928 113)⟩,⟨⟨Z262,Z4172,Z262,Z262⟩,⟨(R u29 Z1501 29),Z5696,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z7513,Z2329,Z2329⟩,Z3047⟩,⟨⟨(R u80 Z708 80),Z4732,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1762,Z6252,Z1762,Z1762⟩,⟨(R u49 Z2531 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3263⟩,⟨⟨(R u93 Z1082 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,(R (R Z6708 u64 64) u128 128),Z1967,Z1967⟩,Z2731,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4038 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2236,Z7124,Z2236,Z2236⟩,Z2976⟩,⟨⟨(R u39 Z310 39),Z4404,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1535 93),Z5797,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z7546,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4765 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1819 40),Z6428,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u49 Z2578 49),Z3375⟩,⟨⟨(R u88 Z1134 88),(R (R Z4978 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6801,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,Z2771,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4081 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1411,Z5476,Z1411,Z1411⟩,⟨(R Z2266 u12 12),Z7213,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2996⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R u93 Z1594 93),Z6008,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7701,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3103 u128 128)⟩,⟨⟨Z953,(R Z4859 u72 72),Z953,Z953⟩,⟨(R u40 Z1835 40),Z6544,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u113 Z2617 113),Z3506⟩,⟨⟨Z1190,(R (R Z4998 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u109 Z2115 109),Z6864,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u39 Z2795 39),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1304,(R (R Z5020 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2177,Z6949,Z2177,Z2177⟩,Z2841⟩,⟨⟨(R u1 Z195 1),(R (R Z4110 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1484 93),Z5610,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z7383,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3031⟩,⟨⟨(R u79 Z551 79),Z4682,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1735,Z6172,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3211⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4916 u12 12) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1871,Z6656,Z1871,Z1871⟩,(R u84 Z2669 84),Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4002 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1343,(R (R Z5045 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2212,(R (R Z7067 u64 64) u128 128),Z2212,Z2212⟩,Z2942⟩,⟨⟨Z273,Z4188,Z273,Z273⟩,⟨(R u29 Z1505 29),Z5759,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z7520,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3051⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u39 Z1782 39),Z6272,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2551 113),Z3320⟩,⟨⟨Z1102,(R (R Z4964 u12 12) u76 76),Z1102,Z1102⟩,⟨(R Z1972 u104 104),Z6743,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2745,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4050 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨Z2240,(R (R Z7144 u64 64) u128 128),Z2240,Z2240⟩,Z2984⟩,⟨⟨Z354,Z4422,Z354,Z354⟩,⟨(R u29 Z1554 29),Z5843,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7553,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3082⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1823 40),Z6444,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u49 Z2589 49),Z3454⟩,⟨⟨Z1146,(R (R Z4982 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u40 (R u39 Z2039 39) 40),(R (R Z6817 u64 64) u128 128),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2775,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4086 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1417,Z5500,Z1417,Z1417⟩,⟨Z2271,Z7251,Z2271,Z2271⟩,Z3000⟩,⟨⟨Z478,Z4510,Z478,Z478⟩,⟨(R (R Z1628 u24 24) u64 64),Z6024,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u84 Z967 84),(R Z4886 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1846,Z6564,Z1846,Z1846⟩,Z2649,Z3536⟩,⟨⟨(R u88 Z1231 88),(R (R Z5002 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2133,(R (R Z6873 u64 64) u128 128),Z2133,Z2133⟩,(R u39 Z2804 39),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1315,(R (R Z5025 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2182,(R (R Z6958 u64 64) u128 128),Z2182,Z2182⟩,Z2867⟩,⟨⟨(R u65 Z232 65),(R (R Z4115 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1489 93),Z5642,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R (R Z7396 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3035⟩,⟨⟨Z558,Z4706,Z558,Z558⟩,⟨Z1751,Z6208,Z1751,Z1751⟩,⟨Z2522,(R (R Z7829 u64 64) u128 128),Z2522,Z2522⟩,(R Z3235 u64 64)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4920 u12 12) u76 76),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1920 u103 103),(R (R Z6672 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u84 Z2673 84),Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4014 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1352,(R (R Z5049 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2220,Z7086,Z2220,Z2220⟩,Z2958⟩,⟨⟨Z291,Z4346,Z291,Z291⟩,⟨(R u29 Z1509 29),Z5777,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z7525,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3056⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1800,Z6288,Z1800,Z1800⟩,(R u113 Z2555 113),Z3337⟩,⟨⟨(R Z1119 u24 24),(R (R Z4969 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1976 u104 104),Z6755,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2754,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4064 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1395,Z5184,Z1395,Z1395⟩,⟨Z2244,(R (R Z7166 u64 64) u128 128),Z2244,Z2244⟩,Z2988⟩,⟨⟨Z406,Z4450,Z406,Z406⟩,⟨(R u29 Z1566 29),(R (R Z5950 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7587 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3092⟩,⟨⟨(R Z907 u20 20),(R Z4835 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1827,Z6508,Z1827,Z1827⟩,(R u113 Z2603 113),Z3488⟩,⟨⟨Z1167,(R (R Z4988 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u40 Z2045 40),Z6839,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2780,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4095 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5527,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2279,Z7278,Z2279,Z2279⟩,Z3006⟩,⟨⟨Z502,Z4538,Z502,Z502⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6060,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z979,(R Z4899 u72 72),Z979,Z979⟩,⟨Z1853,Z6584,Z1853,Z1853⟩,(R Z2653 u20 20),Z3566⟩,⟨⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5007 u12 12) u76 76),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2150,(R (R Z6880 u64 64) u128 128),Z2150,Z2150⟩,Z2818,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,(R (R Z5036 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2187,(R (R Z7000 u64 64) u128 128),Z2187,Z2187⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,⟨(R u93 Z1495 93),Z5669,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z7494,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3043⟩,⟨⟨(R Z692 u16 16),Z4718,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1757,Z6224,Z1757,Z1757⟩,⟨(R u49 Z2526 49),(R (R Z7841 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1940 40),Z6692,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u113 Z2708 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1356,(R (R Z5053 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2229,Z7092,Z2229,Z2229⟩,Z2965⟩,⟨⟨(R Z296 u72 72),Z4366,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1531 93),Z5785,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z7533,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3066⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R Z1814 u103 103),Z6408,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2574,Z3355⟩,⟨⟨(R u88 Z1125 88),(R (R Z4974 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u39 Z1996 39),Z6770,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2764,Z3729⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4074 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,Z5462,Z1407,Z1407⟩,⟨Z2250,Z7205,Z2250,Z2250⟩,Z2992⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1590 93),Z5988,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),(R (R Z7622 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u84 Z924 84),(R Z4846 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u40 Z1831 40),Z6524,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2613 113),Z3498⟩,⟨⟨(R u88 Z1178 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u40 Z2056 40),(R (R Z6847 u64 64) u128 128),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2784,Z3794⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4099 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1454 84),Z5547,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2290 u76 76),(R (R Z7319 u64 64) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3016⟩,⟨⟨(R Z506 u76 76),Z4596,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6092,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4907 u12 12) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1860,(R (R Z6600 u64 64) u128 128),Z1860,Z1860⟩,(R u84 Z2661 84),Z3582⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5011 u12 12) u76 76),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2156,Z6890,Z2156,Z2156⟩,Z2831,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1287 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,(R (R Z6931 u64 64) u128 128),Z2171,Z2171⟩,(R Z2838 u103 103)⟩,⟨⟨(R u84 Z177 84),(R (R Z4105 u12 12) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1474 29),Z5592,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),(R (R Z7361 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3028⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u84 Z1025 84),(R (R Z4912 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1868,Z6644,Z1868,Z1868⟩,Z2666,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1337,(R (R Z5042 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2205,Z7039,Z2205,Z2205⟩,(R u113 Z2933 113)⟩,⟨⟨Z263,Z4174,Z263,Z263⟩,⟨(R u29 Z1502 29),Z5698,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z7515,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3048⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1763,Z6256,Z1763,Z1763⟩,(R u49 Z2532 49),Z3317⟩,⟨⟨(R u93 Z1083 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,(R (R Z6712 u64 64) u128 128),Z1968,Z1968⟩,Z2734,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4040 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,Z5112,Z1368,Z1368⟩,⟨Z2237,Z7125,Z2237,Z2237⟩,Z2978⟩,⟨⟨(R u79 Z340 79),Z4406,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1536 93),Z5807,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z7550,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,Z6432,Z1820,Z1820⟩,(R u49 Z2579 49),Z3427⟩,⟨⟨(R u88 Z1135 88),(R (R Z4979 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z6805 u64 64) u128 128),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z2772,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4082 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1412,Z5489,Z1412,Z1412⟩,⟨(R Z2267 u12 12),Z7245,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z2997⟩,⟨⟨Z465,Z4498,Z465,Z465⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6012,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u80 Z2468 80),(R (R Z7704 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3104 u128 128)⟩,⟨⟨Z954,(R Z4864 u72 72),Z954,Z954⟩,⟨(R u40 Z1836 40),Z6548,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2626,Z3527⟩,⟨⟨Z1193,(R (R Z4999 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2796,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R (R Z5022 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2178,Z6950,Z2178,Z2178⟩,(R u40 Z2843 40)⟩,⟨⟨(R u65 Z221 65),(R (R Z4111 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1485 93),Z5611,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z7387 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3032⟩,⟨⟨(R u79 Z555 79),Z4686,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1736,Z6184,Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z7818,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z1031 84),(R (R Z4917 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6660,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u84 Z2670 84),Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4006 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1345,(R (R Z5046 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2217,Z7082,Z2217,Z2217⟩,Z2946⟩,⟨⟨Z281,Z4322,Z281,Z281⟩,⟨(R u29 Z1506 29),Z5768,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R (R Z7521 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3052⟩,⟨⟨(R Z722 u77 77),(R (R (R Z4739 u12 12) u72 72) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u39 Z1783 39),Z6276,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2552 113),Z3325⟩,⟨⟨Z1114,(R (R Z4965 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1973 u104 104),Z6745,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2748,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4051 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1382,Z5173,Z1382,Z1382⟩,⟨Z2241,(R (R Z7157 u64 64) u128 128),Z2241,Z2241⟩,Z2985⟩,⟨⟨(R u40 Z357 40),Z4430,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1555 29),Z5861,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z7554,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3086⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4823 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1824 40),(R (R Z6448 u64 64) u128 128),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u49 Z2590 49),Z3455⟩,⟨⟨Z1148,(R (R Z4985 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6829,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2776,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4087 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1420,Z5501,Z1420,Z1420⟩,⟨Z2273,Z7259,Z2273,Z2273⟩,Z3002⟩,⟨⟨Z491,Z4518,Z491,Z491⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6028 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z970 84),(R Z4887 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1847,(R (R Z6568 u64 64) u128 128),Z1847,Z1847⟩,(R Z2650 u20 20),Z3538⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5003 u12 12) u76 76),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2136,Z6874,Z2136,Z2136⟩,(R u39 Z2807 39),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1321,(R (R Z5026 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2183,Z6960,Z2183,Z2183⟩,(R u88 Z2870 88)⟩,⟨⟨(R u65 Z233 65),(R (R Z4116 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1490 93),Z5648,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z7397 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3037⟩,⟨⟨(R Z562 u76 76),Z4710,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1752,Z6212,Z1752,Z1752⟩,⟨(R u49 Z2523 49),(R (R Z7831 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3237⟩,⟨⟨(R u84 Z1035 84),(R (R Z4952 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1924,Z6676,Z1924,Z1924⟩,(R u84 Z2674 84),Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1353,(R (R Z5050 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2223,Z7088,Z2223,Z2223⟩,Z2959⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨(R u29 Z1510 29),Z5778,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z7527,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3060⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1811,(R (R Z6292 u64 64) u128 128),Z1811,Z1811⟩,(R u113 Z2556 113),Z3339⟩,⟨⟨(R Z1121 u24 24),(R (R Z4970 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R Z6763 u64 64) u128 128),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2757,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4066 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1396,Z5421,Z1396,Z1396⟩,⟨Z2245,(R (R Z7187 u64 64) u128 128),Z2245,Z2245⟩,Z2989⟩,⟨⟨(R u1 Z408 1),Z4458,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),Z5964,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R (R Z7604 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3093⟩,⟨⟨(R u84 Z920 84),(R Z4836 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1828,Z6512,Z1828,Z1828⟩,(R u113 Z2604 113),Z3489⟩,⟨⟨(R Z1172 u24 24),(R (R Z4989 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2046 40),Z6841,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2781,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4096 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1441 84),Z5528,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2280,(R (R Z7291 u64 64) u128 128),Z2280,Z2280⟩,Z3009⟩,⟨⟨Z503,Z4546,Z503,Z503⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6064,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2506 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3158⟩,⟨⟨Z980,(R Z4901 u72 72),Z980,Z980⟩,⟨Z1854,Z6588,Z1854,Z1854⟩,(R Z2654 u20 20),Z3572⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5008 u12 12) u76 76),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2151,(R (R Z6882 u64 64) u128 128),Z2151,Z2151⟩,Z2820,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1329,(R (R Z5037 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2189,(R (R Z7008 u64 64) u128 128),Z2189,Z2189⟩,(R u49 Z2895 49)⟩,⟨⟨Z249,Z4146,Z249,Z249⟩,⟨(R u93 Z1497 93),Z5670,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z7495,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3044⟩,⟨⟨(R Z694 u16 16),Z4722,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1759,Z6228,Z1759,Z1759⟩,⟨(R u49 Z2527 49),(R (R Z7842 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u93 Z1070 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6696,Z1943,Z1943⟩,(R u113 Z2719 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1357,(R (R Z5054 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2231,Z7093,Z2231,Z2231⟩,Z2970⟩,⟨⟨(R Z297 u72 72),Z4374,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1532 93),Z5786,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z7534,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3067⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1815,Z6412,Z1815,Z1815⟩,Z2575,Z3357⟩,⟨⟨Z1127,(R (R Z4975 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6773,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,Z2768,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4078 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨Z2253,Z7206,Z2253,Z2253⟩,Z2993⟩,⟨⟨(R u65 Z446 65),Z4474,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5992,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7626 u64 64) u128 128),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z926,(R Z4856 u72 72),Z926,Z926⟩,⟨Z1832,Z6528,Z1832,Z1832⟩,(R u113 Z2614 113),Z3500⟩,⟨⟨(R u88 Z1180 88),(R (R Z4993 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,Z2785,Z3797⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4100 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1462 u76 76),Z5550,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2291 u76 76),Z7323,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3017⟩,⟨⟨(R Z507 u76 76),Z4604,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3183⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4908 u12 12) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1864,Z6632,Z1864,Z1864⟩,Z2662,Z3585⟩,⟨⟨Z1254,(R (R Z5012 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2157,Z6898,Z2157,Z2157⟩,(R Z2834 u103 103),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1292 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6946,Z2175,Z2175⟩,(R Z2839 u103 103)⟩,⟨⟨(R u84 Z183 84),(R (R Z4106 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1477 29),Z5595,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R (R Z7369 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3029⟩,⟨⟨(R Z536 u12 12),Z4662,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4914 u12 12) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1869 u104 104),Z6648,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u84 Z2667 84),Z3614⟩⟩,⟨⟨⟨Z35,(R Z3994 u72 72),Z35,Z35⟩,⟨Z1341,(R (R Z5043 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2209,Z7047,Z2209,Z2209⟩,(R u113 Z2934 113)⟩,⟨⟨Z267,Z4176,Z267,Z267⟩,⟨(R u29 Z1503 29),Z5714,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z7516,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3049⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,(R u113 Z2549 113),Z3318⟩,⟨⟨Z1091,(R (R Z4962 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1969,Z6726,Z1969,Z1969⟩,Z2736,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨Z2238,(R (R Z7127 u64 64) u128 128),Z2238,Z2238⟩,Z2979⟩,⟨⟨(R u79 Z343 79),Z4414,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1552,Z5808,Z1552,Z1552⟩,⟨(R u109 Z2365 109),(R (R Z7551 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3080⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4813 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6436,Z1821,Z1821⟩,(R u49 Z2586 49),Z3451⟩,⟨⟨(R u88 Z1137 88),(R (R Z4980 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6809,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,Z2773,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4083 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,Z5498,Z1413,Z1413⟩,⟨Z2269,(R (R Z7247 u64 64) u128 128),Z2269,Z2269⟩,Z2998⟩,⟨⟨Z466,Z4502,Z466,Z466⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u80 Z2474 80),(R (R Z7717 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3105⟩,⟨⟨(R Z959 u20 20),(R Z4872 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u40 Z1837 40),Z6552,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2628,Z3528⟩,⟨⟨Z1200,(R (R Z5000 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6869,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u39 Z2797 39),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1309,(R (R Z5023 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2179,Z6952,Z2179,Z2179⟩,(R u40 Z2846 40)⟩,⟨⟨(R u65 Z226 65),(R (R Z4112 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1486 93),Z5613,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R (R Z7391 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3033⟩,⟨⟨(R u79 Z556 79),Z4694,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1749,Z6192,Z1749,Z1749⟩,⟨(R u113 Z2519 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4918 u12 12) u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u109 Z1905 109),Z6664,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2671,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4008 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,(R (R Z5047 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2218,Z7084,Z2218,Z2218⟩,Z2952⟩,⟨⟨Z282,Z4326,Z282,Z282⟩,⟨(R u29 Z1507 29),Z5770,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z7522,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3054⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,(R u113 Z2553 113),Z3326⟩,⟨⟨(R Z1116 u24 24),(R (R Z4966 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1974 u104 104),(R (R Z6747 u64 64) u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2749,Z3710⟩⟩,⟨⟨⟨Z88,(R (R Z4052 u12 12) u76 76),Z88,Z88⟩,⟨Z1383,Z5182,Z1383,Z1383⟩,⟨Z2242,Z7158,Z2242,Z2242⟩,Z2986⟩,⟨⟨(R u40 Z360 40),Z4442,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1557 29),Z5863,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7555,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3087⟩,⟨⟨Z883,(R Z4827 u72 72),Z883,Z883⟩,⟨(R u40 Z1825 40),Z6496,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u49 Z2591 49),Z3456⟩,⟨⟨Z1161,(R (R Z4986 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u40 Z2043 40),Z6833,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2777,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4088 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1426,Z5511,Z1426,Z1426⟩,⟨Z2274,(R (R Z7264 u64 64) u128 128),Z2274,Z2274⟩,Z3003⟩,⟨⟨Z492,Z4520,Z492,Z492⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6036,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z971 84),(R Z4888 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1848,Z6576,Z1848,Z1848⟩,(R Z2651 u20 20),Z3540⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5005 u12 12) u76 76),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2145,Z6875,Z2145,Z2145⟩,Z2815,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1322,(R (R Z5027 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2184,(R (R Z6970 u64 64) u128 128),Z2184,Z2184⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z239 65),(R (R Z4118 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1492 93),Z5653,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z7490,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3038⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4714,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1755,Z6216,Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3254⟩,⟨⟨(R u84 Z1039 84),(R (R Z4953 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u40 Z1936 40),Z6680,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2675,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1354,(R (R Z5051 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2224,Z7089,Z2224,Z2224⟩,Z2962⟩,⟨⟨(R Z294 u72 72),Z4352,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1527 93),Z5779,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3061⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R Z1812 u103 103),Z6360,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2557 113),Z3351⟩,⟨⟨(R u88 Z1122 88),(R (R Z4972 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6766,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2762,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4070 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1402,Z5449,Z1402,Z1402⟩,⟨Z2247,Z7202,Z2247,Z2247⟩,Z2990⟩,⟨⟨(R u65 Z434 65),Z4462,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5968,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2411 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3094⟩,⟨⟨(R u84 Z922 84),(R Z4838 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 Z1829 40),Z6516,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u113 Z2605 113),Z3493⟩,⟨⟨(R u88 Z1175 88),(R (R Z4990 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u40 Z2048 40),Z6843,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z2782,Z3774⟩⟩,⟨⟨⟨Z139,(R (R Z4097 u12 12) u76 76),Z139,Z139⟩,⟨Z1443,Z5531,Z1443,Z1443⟩,⟨Z2282,Z7311,Z2282,Z2282⟩,Z3011⟩,⟨⟨Z504,Z4556,Z504,Z504⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6068,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2507 113),Z7757,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3180 u64 64)⟩,⟨⟨Z988,(R Z4902 u72 72),Z988,Z988⟩,⟨Z1858,Z6592,Z1858,Z1858⟩,Z2659,Z3575⟩,⟨⟨(R u88 Z1242 88),(R (R Z5009 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2152,(R (R Z6883 u64 64) u128 128),Z2152,Z2152⟩,Z2822,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1330,(R (R Z5038 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2197,Z7022,Z2197,Z2197⟩,(R u113 Z2921 113)⟩,⟨⟨Z258,Z4156,Z258,Z258⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5671,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2325 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3045⟩,⟨⟨(R Z695 u16 16),Z4726,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1760,(R (R Z6232 u64 64) u128 128),Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R (R Z7845 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u93 Z1076 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R (R Z6700 u64 64) u128 128),Z1956,Z1956⟩,(R u113 Z2720 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4034 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,(R (R Z5055 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2232,(R (R Z7094 u64 64) u128 128),Z2232,Z2232⟩,Z2973⟩,⟨⟨(R Z299 u72 72),Z4378,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1533 93),Z5787,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z7536,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3068⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1817 u103 103),Z6416,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2576 49),Z3359⟩,⟨⟨(R u88 Z1132 88),(R (R Z4976 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6774,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,Z2769,Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4079 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1409,Z5466,Z1409,Z1409⟩,⟨Z2254,Z7208,Z2254,Z2254⟩,Z2994⟩,⟨⟨(R u65 Z447 65),Z4478,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1592 93),Z5996,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7691,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z927,(R Z4857 u72 72),Z927,Z927⟩,⟨Z1833,(R (R Z6532 u64 64) u128 128),Z1833,Z1833⟩,(R u113 Z2615 113),Z3503⟩,⟨⟨(R u88 Z1181 88),(R (R Z4995 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 Z2084 45),Z6851,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2786,Z3799⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4102 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1468 29),Z5554,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2292 u76 76),(R (R Z7331 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3018⟩,⟨⟨(R Z508 u76 76),Z4612,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6100 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3202⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4909 u12 12) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1865 u104 104),Z6636,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u84 Z2663 84),Z3589⟩,⟨⟨(R u29 Z1255 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,(R (R Z6900 u64 64) u128 128),Z2159,Z2159⟩,Z2835,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1293 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6948,Z2176,Z2176⟩,Z2840⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4108 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1483 29),Z5598,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),(R (R Z7382 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3030⟩,⟨⟨(R u79 Z550 79),Z4666,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R (R Z6168 u64 64) u128 128),Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3209⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4915 u12 12) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1870 u104 104),(R (R Z6652 u64 64) u128 128),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2668,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3998 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1342,(R (R Z5044 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2210,Z7054,Z2210,Z2210⟩,(R u113 Z2939 113)⟩,⟨⟨Z269,Z4184,Z269,Z269⟩,⟨(R u29 Z1504 29),Z5743,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z7519,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3050⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u39 Z1770 39),Z6268,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2550 113),Z3319⟩,⟨⟨Z1095,(R (R Z4963 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1971 u104 104),(R (R Z6730 u64 64) u128 128),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2743,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4046 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1370,Z5155,Z1370,Z1370⟩,⟨Z2239,(R (R Z7136 u64 64) u128 128),Z2239,Z2239⟩,Z2983⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4418,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1553,Z5842,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z7552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3081⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z6440,Z1822,Z1822⟩,(R u49 Z2588 49),Z3452⟩,⟨⟨Z1138,(R (R Z4981 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6813,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2774,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4084 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1414,Z5499,Z1414,Z1414⟩,⟨Z2270,Z7248,Z2270,Z2270⟩,Z2999⟩,⟨⟨Z477,Z4506,Z477,Z477⟩,⟨(R (R Z1627 u16 16) u24 24),Z6020,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z960 u20 20),(R Z4874 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1838,Z6556,Z1838,Z1838⟩,Z2645,Z3531⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5001 u12 12) u76 76),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u109 Z2122 109),Z6872,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u39 Z2801 39),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1310,(R (R Z5024 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2180,Z6953,Z2180,Z2180⟩,(R u40 Z2852 40)⟩,⟨⟨(R u65 Z227 65),(R (R Z4114 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1488 93),Z5614,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R (R Z7394 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3034⟩,⟨⟨(R u79 Z557 79),Z4696,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1750,Z6200,Z1750,Z1750⟩,⟨(R u113 Z2521 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4919 u12 12) u76 76),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 Z1906 109),Z6668,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2672 84),Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1351,(R (R Z5048 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2219,Z7085,Z2219,Z2219⟩,Z2953⟩,⟨⟨Z290,Z4342,Z290,Z290⟩,⟨(R u29 Z1508 29),Z5776,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z7524,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3055⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1799,Z6284,Z1799,Z1799⟩,(R u113 Z2554 113),Z3333⟩,⟨⟨(R Z1118 u24 24),(R (R Z4968 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1975,Z6754,Z1975,Z1975⟩,Z2750,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4062 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨Z2243,(R (R Z7162 u64 64) u128 128),Z2243,Z2243⟩,Z2987⟩,⟨⟨(R u40 Z366 40),Z4446,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1564 29),Z5864,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3088⟩,⟨⟨(R Z906 u20 20),(R Z4831 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1826,Z6500,Z1826,Z1826⟩,(R u113 Z2602 113),Z3458⟩,⟨⟨Z1166,(R (R Z4987 u12 12) u76 76),Z1166,Z1166⟩,⟨(R u40 Z2044 40),(R (R Z6838 u64 64) u128 128),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2779,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4094 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5522,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2276,(R (R Z7277 u64 64) u128 128),Z2276,Z2276⟩,Z3005⟩,⟨⟨Z495,Z4534,Z495,Z495⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6052,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),Z7734,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z972 84),(R Z4898 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1852,Z6580,Z1852,Z1852⟩,(R Z2652 u20 20),Z3564⟩,⟨⟨(R u88 Z1236 88),(R (R Z5006 u12 12) u76 76),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2147,(R (R Z6877 u64 64) u128 128),Z2147,Z2147⟩,Z2817,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3973 u12 12) u72 72) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1323,(R (R Z5028 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2185,(R (R Z6991 u64 64) u128 128),Z2185,Z2185⟩,(R u88 Z2879 88)⟩,⟨⟨(R Z244 u77 77),(R (R Z4119 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1493 93),Z5666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z7492,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3042⟩,⟨⟨Z671,Z4716,Z671,Z671⟩,⟨Z1756,Z6220,Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3255⟩,⟨⟨Z1042,(R (R Z4954 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u40 Z1937 40),(R (R Z6688 u64 64) u128 128),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u49 Z2682 49),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1355,(R (R Z5052 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2225,Z7091,Z2225,Z2225⟩,Z2963⟩,⟨⟨(R Z295 u72 72),Z4362,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1530 93),Z5784,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z7532,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3062⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1813 u103 103),(R (R Z6400 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2558 113),Z3352⟩,⟨⟨(R u88 Z1124 88),(R (R Z4973 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6769,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2763,Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4071 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,Z5459,Z1406,Z1406⟩,⟨Z2248,Z7204,Z2248,Z2248⟩,Z2991⟩,⟨⟨(R u65 Z440 65),Z4466,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1583 93),Z5980,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7618,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3098⟩,⟨⟨(R u84 Z923 84),(R Z4842 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1830 40),Z6520,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2612 113),Z3495⟩,⟨⟨(R u88 Z1177 88),(R (R Z4991 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u40 Z2050 40),Z6846,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2783,Z3793⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4098 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1448 84),Z5544,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2285,Z7314,Z2285,Z2285⟩,Z3012⟩,⟨⟨Z505,Z4594,Z505,Z505⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6084,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2508 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4906 u12 12) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1859,Z6596,Z1859,Z1859⟩,Z2660,Z3581⟩,⟨⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5010 u12 12) u76 76),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2154,Z6887,Z2154,Z2154⟩,Z2828,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3978 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1335,(R (R Z5040 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2198,(R (R Z7026 u64 64) u128 128),Z2198,Z2198⟩,(R u113 Z2927 113)⟩,⟨⟨Z261,Z4170,Z261,Z261⟩,⟨Z1500,Z5695,Z1500,Z1500⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7512,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3046⟩,⟨⟨Z696,Z4730,Z696,Z696⟩,⟨Z1761,Z6244,Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R (R Z7848 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u93 Z1077 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6704,Z1957,Z1957⟩,(R u113 Z2726 113),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4036 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,(R (R Z5056 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2235,Z7119,Z2235,Z2235⟩,Z2975⟩,⟨⟨Z300,Z4402,Z300,Z300⟩,⟨(R u93 Z1534 93),Z5788,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3072⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1818,Z6424,Z1818,Z1818⟩,(R u49 Z2577 49),Z3373⟩,⟨⟨(R u88 Z1133 88),(R (R Z4977 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u40 (R u39 Z2034 39) 40),(R (R Z6778 u64 64) u128 128),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,Z2770,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4080 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1410,Z5469,Z1410,Z1410⟩,⟨Z2259,Z7209,Z2259,Z2259⟩,Z2995⟩,⟨⟨(R Z455 u77 77),Z4490,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6004,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2435,(R (R Z7696 u64 64) u128 128),Z2435,Z2435⟩,Z3102⟩,⟨⟨Z934,(R Z4858 u72 72),Z934,Z934⟩,⟨Z1834,Z6536,Z1834,Z1834⟩,(R u113 Z2616 113),Z3505⟩,⟨⟨(R u88 Z1184 88),(R (R Z4997 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2110 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2787,Z3800⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4103 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u29 Z1470 29),Z5577,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2294 u76 76),(R (R Z7352 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3023⟩,⟨⟨(R Z509 u76 76),Z4616,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u84 Z1023 84),(R (R Z4910 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1866 u104 104),Z6640,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u84 Z2664 84),Z3591⟩,⟨⟨(R u93 Z1281 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z6903,Z2166,Z2166⟩,(R Z2836 u103 103),Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22275 ok22275)
