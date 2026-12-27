import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 819749701120606252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 123159530176596) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 16846340214) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907719) (lf 3178821) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 1008918479804039244) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783495310) (lf 1008900882987483180) (lf 130856783495310) (lf 130856783495310)) (node (lf 59930162339885) (lf 8781316788803793485836) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 7084261372214724771856) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1080969472141819968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 9002749780780306956310) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 112161729380396) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 137998105182220) (lf 8389369941) (lf 8389369941)) (node (lf 66527500640313) (lf 15570108496) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335443) (lf 3440925) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 954858789453594670) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147913) (lf 16107159664) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 138005219033156) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3490125) (lf 24740957921293) (lf 24740957921293)) (node (lf 7717953587) (lf 1135024764781297750) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 9298167915131978907694) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 135249326424076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 3178881) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695606) (lf 9298059812248247402512) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526963769417) (lf 9150548943038434689100) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641205973) (lf 747687702660694052) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960965571011592206) (lf 1335422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 131953073193006) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 85222083821588) (lf 1826911) (lf 1826911)) (node (lf 1121530463204868280) (lf 1044943972181000260) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 1080963977066709046) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 864776898818342940) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196222757368004680) (lf 666607516205088776) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552835717) (lf 3277145) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 131954482593904) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 864791192469504054) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194347) (lf 6789149494732342476814) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626117) (lf 1080971122617221136) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 95667980976156) (lf 516139) (lf 516139)) (node (lf 1117015867454554312) (lf 1135024762298269782) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528440148023) (lf 8560118002699601379364) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100780689) (lf 1080971123422527516) (lf 15100780689) (lf 15100780689)) (node (lf 581699) (lf 112162400469046) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 90170355908644) (lf 15101321433) (lf 15101321433)) (node (lf 8523800687) (lf 1108004263508508752) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 1116999922857476160) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960038027404) (lf 9150395795362336374814) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712016073) (lf 1107960283043233800) (lf 16712016073) (lf 16712016073))) (node (node (lf 9961448974183116652550) (lf 3211625) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 109960827043856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 8855355995265201438784) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990184) (lf 101165002326036) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615985488007) (lf 12080144436) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 100066161770526) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 137997836648456) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 118759604551736) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29140078338053) (lf 918821190502998046) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 112163608428616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 2056260) (lf 1892515) (lf 1892515)) (lf 8389533761)))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 918841537910636588) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 14228111444) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1044936279022436408) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490069641) (lf 3293509) (lf 13490069641) (lf 13490069641)) (node (lf 131404458746023) (lf 1117004865827602499) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 1116987274044571692) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 738667309266403340) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361882121) (lf 3219847) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 810727106220032016) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 8855355999663247949896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329300533) (lf 10066984982) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038606860) (lf 15033983072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 131952938975276) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 747682759824424974) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554745) (lf 16509747280) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 95668451393582) (lf 101166211170440) (lf 101166211170440)) (node (lf 127556839325832) (lf 8264852999531353325596) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638257831) (lf 1130531063107223622) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3244369) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 1080987068958376032) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 864790092957876276) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 1098955282677628940) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161436819) (lf 702640711203520528) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 918813497277120528) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043093) (lf 1008918475173527628) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664461493) (lf 9076545771971115532324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 711654507528044572) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 100067638165556) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 738675561106538518) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 130849266335812) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3375405) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 107214598553654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 8265060165114212745244) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 675614716265152520) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 136350381621368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 8855446061760190873654) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175194287) (lf 135249460641806) (lf 16175194287) (lf 16175194287))) (node (node (lf 954848892909928580) (lf 1135014318145765392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548467) (lf 109961632350236) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 1117015861346893920) (lf 1007709) (lf 1007709)) (node (lf 113039213253971786519461942) (lf 1107975676206022692) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 123155906789520) (lf 1135014318951071772) (lf 123155906789520) (lf 123155906789520)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 16845684774) (lf 942181) (lf 942181)) (lf 8523849825))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 107215269642304) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137707148) (lf 8855446048566051340318) (lf 129757137707148) (lf 129757137707148)) (node (lf 15906726091) (lf 1044909887320621064) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3342697) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 123154966773776) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 8265096213702441074752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175169768) (lf 134150351650836) (lf 16175169768) (lf 16175169768))) (node (node (lf 963857191810515078) (lf 12885426211) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 116558836432926) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 13288128580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12148121765) (lf 1008895937332641822) (lf 12148121765) (lf 12148121765)) (node (lf 15503909063) (lf 131954818023496) (lf 15503909063) (lf 15503909063)) (node (lf 1990851) (lf 2056272) (lf 1990851) (lf 1990851)) (lf 8120967233)))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 1597573) (lf 1597573)) (node (lf 127005338427527) (lf 1116987276527599660) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1130538758749208632) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3227975) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 1135019269370642508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 819750798149206062) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307900154029) (lf 9076536751577721241612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250834952) (lf 3473789) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076626847213796245654) (lf 8265006115321614434320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 9150666034429723279432) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641320661) (lf 891795194289618966) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14832345237) (lf 16107724912) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808193998979228) (lf 98967723868206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101304989) (lf 698140415546802196) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238745) (lf 130857453863016) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1409392645) (lf 1409392645)) (node (lf 127555698213000) (lf 1008905283517022260) (lf 127555698213000) (lf 127555698213000)) (node (lf 1663051) (lf 7895990175650529263644) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 127553751547984) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 3424597) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 1135030264486920288) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 918833288486420532) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007367613317292) (lf 6789077437138304417806) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190509587) (lf 864780748316999696) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 9150666003643397701648) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493385) (lf 9298167936022699835476) (lf 123709622493385) (lf 123709622493385)) (node (lf 9298276040563618382004) (lf 11006509092) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140077751713934) (lf 900805692213452828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 116560312827956) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 85222218137622) (lf 1843423) (lf 1843423)) (node (lf 8389566573) (lf 1099005860212703300) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4764803079) (lf 3522861) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 918841539252813888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947140) (lf 963856090620674076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 9127460872) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 138551552360572) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 9298276005921082507318) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974385) (lf 9002686729286012026900) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248516) (lf 10469531676) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564851) (lf 123155772080156) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 1135039055949430896) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 9076770951952484466724) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 123158188490896) (lf 774706001822973982) (lf 123158188490896) (lf 123158188490896)) (node (lf 46734412128261) (lf 112163071557696) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581)) (lf 8523817025))) (node (node (node (lf 13356032135) (lf 3522875) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1117002666804314179) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 1116979577463177246) (lf 16040845511) (lf 16040845511)) (node (lf 15772246187) (lf 9003056017858387312648) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 3408241) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 9664708624) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 8855401031261475225664) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 1044916484390289428) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 13423108168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 136350046027806) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 747682759690207244) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 15838576708) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15369412773) (lf 1116982328389730334) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 16846225512) (lf 7852597349) (lf 7852597349)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 107213927465004) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745161) (lf 138553498501216) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 138003205521476) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1117009266760155220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226405969936) (lf 7896161322331974303790) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104396091597) (lf 118756651761676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 864770301748576272) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 1135017065716875336) (lf 66526426882121) (lf 66526426882121)) (node (lf 134706483601589) (lf 8560181045397803286550) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 16912449571) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 112161863598126) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 10403086356) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 135255768875116) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 3020251147) (lf 98966986276916) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 8264961085922410414108) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3408215) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 1117024662070427760) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 9298167918430513791028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324271) (lf 7969732108252646506510) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801122309) (lf 954842291477438480) (lf 46732801122309) (lf 46732801122309)) (node (lf 1116998273120780468) (lf 1116971880881782800) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1008925627905638600) (lf 9150666042126304673878) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2023543) (lf 130852890460196) (lf 2023543) (lf 2023543))) (node (node (lf 12953313425) (lf 954852741669879836) (lf 12953313425) (lf 12953313425)) (node (lf 12953575609) (lf 136351522422836) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 11007123492) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703804) (lf 1107994367903793222) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 1080969474624847936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 8264916051025648255006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016101) (lf 74772159954952) (lf 16712016101) (lf 16712016101))) (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 95667175669776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109332) (lf 9150485886046581620800) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584194641) (lf 9002749779680795328532) (lf 7584194641) (lf 7584194641))) (node (node (lf 10256777044238822162438) (lf 11544059948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 10470015004) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 134151559610406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 864777994370547742) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 131954281152576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131)) (lf 8389599345))) (node (node (node (lf 9740205138888510980100) (lf 3473729) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852390) (lf 109959619084355) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130856783528134) (lf 864785694911365164) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722662957) (lf 6051198665889813790732) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10671480967) (lf 3424627) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 8855139796094808195088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 9298167925027583557696) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 8560181044298291658772) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 13691805772) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 98967589650476) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 16845471756) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 118760544075846) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30239724199943) (lf 89620801896478) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 136353133035596) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 16375832692) (lf 7315693637) (lf 7315693637)) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 12282355879) (lf 900814494413422636) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 131955623329876) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 101165472186424) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3195205) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971431) (lf 1080976071694614604) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 9150666019036560490540) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792233005) (lf 82472767504396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 711647914417700880) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 9298276011418640646208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867093) (lf 9076536757075279380502) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478020865789331144716) (lf 14362001475) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 116559775957036) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 1044920335097200652) (lf 6241820701) (lf 6241820701)) (node (lf 113643491687329514818043960) (lf 15838576720) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597587) (lf 3473693) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 1080959579020197934) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906121) (lf 138555109113976) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 108862053679174) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3539277) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282405043) (lf 117656200593475) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1008901982499110958) (lf 16309199059) (lf 16309199059)) (node (lf 130307497500845) (lf 76971183210508) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732695604) (lf 900799098767605776) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12691900407449987481672) (lf 963882478899740748) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905641205941) (lf 7969741127546529169444) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399830) (lf 1032259) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 136351119769646) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1044920335634071572) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 1098987168514752580) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 1116992774085738550) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 7896107269240841109532) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044872) (lf 7305577260705321746440) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552966797) (lf 3359067) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661720085) (lf 1135043456478969976) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 8855337975369133785142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 101164599672846) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670533) (lf 1116982327450206224) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 98966515908636) (lf 417835) (lf 417835)) (node (lf 778333) (lf 9150666047623862812768) (lf 778333) (lf 778333)) (node (lf 69826975260759) (lf 891802890871013412) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15101075613) (lf 1116982328255512604) (lf 15101075613) (lf 15101075613)) (node (lf 614467) (lf 117659958689846) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 1130537657895387172) (lf 15101305049) (lf 15101305049)) (node (lf 115457101795695841518534718) (lf 1099005860212703312) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 1135012670153392192) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049612) (lf 8264961087021922041886) (lf 129756131049612) (lf 129756131049612)) (node (lf 9150666052579048063176) (lf 891787498379329544) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961448981879698046982) (lf 3228009) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 112159850332176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 9150503900445091135552) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990184) (lf 118757188632596) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118208171532423) (lf 13087703092) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 105563719991326) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 85221278613512) (lf 1827019) (lf 1827019)) (node (lf 1117028512710705334) (lf 129754720993336) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 55528894341157) (lf 954852741804097566) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 116561655005256) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 13288824902) (lf 1990891) (lf 1990891)) (lf 8389402689)))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 1008900885470511148) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 123159664394326) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1098979474550980664) (lf 16443547813) (lf 16443547813))) (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384938639) (lf 1117004870861127756) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 8264952088618760306734) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 7305649320498383061004) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1224988445433233416) (lf 3391869) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 819734305474789392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 9150503904843137646664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 129752439291926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663780156267462668) (lf 16107044899) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 136350985551916) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 10403037198) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456473) (lf 129756868477016) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213028) (lf 819754099167117364) (lf 127555698213028) (lf 127555698213028)) (node (lf 1044953874296258696) (lf 7895981168451274506268) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577847527) (lf 1130537660177088582) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 3293521) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 1117015863829921888) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 7527172400960118521908) (lf 16309182611) (lf 16309182611)) (node (lf 8855504637150434525356) (lf 6051198666989325418510) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 954842294296150032) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509769) (lf 1117004866230616140) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664330421) (lf 101166076067876) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095703) (lf 878296495806578716) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 10403102742) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 134148203872324) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 900825483422752832) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9298077833243826683932) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 8559964864919107715080) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046286980976582794) (lf 3490139) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025196665124454420) (lf 136352529105016) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007239381) (lf 9150593966940080570422) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040943791) (lf 1044913185855406094) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087519248530) (lf 89619862372368) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548459) (lf 112160655638556) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 1135030259856408672) (lf 778323) (lf 778323)) (node (lf 113038991888536552793096246) (lf 7969885242734605287460) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 123158188507292) (lf 89620667678748) (lf 123158188507292) (lf 123158188507292)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 828753601303609382) (lf 876647) (lf 876647)) (lf 8523849793))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 918844288233209928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681671) (lf 9150593953745941037086) (lf 16040681671) (lf 16040681671)) (node (lf 15906726059) (lf 1098953083654373384) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508519) (lf 131951059927056) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 9150539929242110165056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 7969822183543728963604) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851410) (lf 12886237248) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 666609718919331852) (lf 2056403) (lf 2056403)) (node (lf 8121147497) (lf 655428) (lf 8121147497) (lf 8121147497))) (node (node (lf 11611185285) (lf 1008913529518686238) (lf 11611185285) (lf 11611185285)) (node (lf 14430036103) (lf 136352864600136) (lf 14430036103) (lf 14430036103)) (node (lf 1990819) (lf 14496784472) (lf 1990819) (lf 1990819)) (lf 7584096321)))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1135001675037114412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 14362329174) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 138001997414468) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3293511) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 112161125810252) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 864786794422992942) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091621) (lf 101164465455116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 8855301925681393827856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 1080973870188331080) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641320629) (lf 82468741349398) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14832345229) (lf 16644333688) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045)) (node (lf 136905641238713) (lf 134155988795496) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 127555698196616) (lf 1080962877555081268) (lf 127555698196616) (lf 127555698196616)) (node (lf 5167996939) (lf 8264925057125391384604) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 138004279394384) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 123156242088032) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 8265096207105371308084) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 6125057700878335901710) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 878307490117713936) (lf 46732801122323) (lf 46732801122323)) (node (lf 136902151184565) (lf 9298239956233342550032) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930389) (lf 9298276022413756923988) (lf 136904298930389) (lf 136904298930389)) (node (lf 9150688575524852891828) (lf 118758262374436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671595665) (lf 900827138327379996) (lf 10671595665) (lf 10671595665)) (node (lf 12819226783) (lf 117659824472116) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 137998776270870) (lf 15101321375) (lf 15101321375)) (node (lf 114852565098911132447113276) (lf 1108013059601662020) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 963875879145463872) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344237589254090412032012) (lf 8855446047466539712540) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803301) (lf 118756383326216) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 17043571204107) (lf 3408225) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 85771570872336) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 1116992771602710582) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856913489) (lf 9076473705580984451092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 131951865233436) (lf 1564843) (lf 1564843)) (node (lf 614427) (lf 1135043453995942008) (lf 614427) (lf 614427)) (node (lf 136905775440087) (lf 101166210285606) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 303139) (lf 783715955963707422) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 116561118134336) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 91269867634726) (lf 1925349) (lf 1925349)) (lf 8523751521))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 1117002671837872200) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966907023) (lf 1134993975972691998) (lf 14966907023) (lf 14966907023)) (node (lf 9224444023324234301610) (lf 9076842994153359736840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 3457393) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 7084252365015470014480) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 963875881829974080) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 1071938082557165588) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 138549069316126) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 9395462156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121131113) (lf 15972810820) (lf 8121131113) (lf 8121131113))) (node (node (lf 125906229502117) (lf 1116979577060089886) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 15838961772) (lf 7047258181) (lf 7047258181)) (lf 3293443)))) (node (node (node (node (lf 1204363) (lf 3326231) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 819750800632234030) (lf 12416508041) (lf 12416508041)) (node (lf 99135754527527676485877828) (lf 15033417824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 127553751547972) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1135023665269669972) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078722576) (lf 963865986225324078) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104396091565) (lf 129751768203276) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724123619464) (lf 3408255) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279136309) (lf 7527172381168909221904) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 7896161338824648720460) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028069) (lf 1044917583902015510) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 34636696838159) (lf 16912769148) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523358271) (lf 116559910174766) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 16845537300) (lf 14832738461) (lf 14832738461)) (node (lf 1121531563521933496) (lf 135256305746036) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 7181017131) (lf 918834390481076278) (lf 7181017131) (lf 7181017131)) (node (lf 1925323) (lf 7822284264148849655836) (lf 1925323) (lf 1925323)) (node (lf 66528037642313) (lf 1130538762775740532) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412501) (lf 1135039058432458864) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 1008905281033994292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291503) (lf 8560027918612425900046) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 963849490866397200) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 1134986279391297552) (lf 499763) (lf 499763)) (node (lf 1117015867454570708) (lf 1080981566769725526) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 69827109511271) (lf 134151425392676) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 15100797073) (lf 954870333855924252) (lf 15100797073) (lf 15100797073)) (node (lf 12953559225) (lf 138550545711156) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 16845668388) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 9003056051943247773766) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 1080971125838446656) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 9150359766565317345310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 972852292208853000) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25840603750411) (lf 3309923) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 98965710602256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 9298059838636526469184) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584161873) (lf 747678906567671828) (lf 7584161873) (lf 7584161873))) (node (node (lf 10256777044239291965446) (lf 11543273516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466523) (lf 94568603549726) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 10402988040) (lf 1810635) (lf 1810635)) (node (lf 1117028513516142806) (lf 135251071254566) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1400995) (lf 900806791725080606) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 136352327729216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 12349300792) (lf 1925351) (lf 1925351)) (lf 8389599329))) (node (node (node (lf 1188989884648439812) (lf 3506497) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11142328850567594852366) (lf 109964250038344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 122059348295822) (lf 7896125292435443646508) (lf 122059348295822) (lf 122059348295822)) (node (lf 68727060930637) (lf 81373255860236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3195253) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 9150287701274697891856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 1008911878103760960) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 1044916484390387732) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 100067101294636) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 85221546950668) (lf 8389402717) (lf 8389402717)) (node (lf 8121032793) (lf 129755660517446) (lf 8121032793) (lf 8121032793))) (node (node (lf 56628540203047) (lf 86869874860062) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 138552156323916) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 16846323828) (lf 7852564549) (lf 7852564549)) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3260681) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 900827139401121836) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 136353669906516) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 138001057972280) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731907717) (lf 3227973) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971407) (lf 1080976073842098252) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 1080958477025542188) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 6125057699778824273932) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361898509) (lf 3449251) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617327796375) (lf 7379481334988652527632) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1116998269160849472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867061) (lf 91269531746326) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 117659287601196) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1130533258238197772) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 15972810832) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 1116988376039227438) (lf 15637717129) (lf 15637717129)) (node (lf 127557845983430) (lf 16644030584) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577798375) (lf 138001997496390) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3178833) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 117660831432790) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 8265006135112823734324) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 1044912086343778316) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 9664225296) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 8855355968876922372112) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 8855446073854818779212) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641074869) (lf 8560036937906308562980) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399822) (lf 1597566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 138550143057966) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 1130537656821645332) (lf 8523620447) (lf 8523620447)) (node (lf 1040507) (lf 118753162035268) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 1135007172595253302) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 7822338307344378200092) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860028488) (lf 666607517010395144) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 1135043453861691459) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 900819989488533558) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194343) (lf 9530114062) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136348821) (lf 1116971880478695440) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 100066027552796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 1080987064327864416) (lf 761939) (lf 761939)) (node (lf 69826975162455) (lf 1044925280483311652) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15101075601) (lf 1116978477548462108) (lf 15101075601) (lf 15101075601)) (node (lf 680003) (lf 123157516910646) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 1130538757407031332) (lf 123709958095064) (lf 123709958095064)) (node (lf 8523849849) (lf 1108013059601662032) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 1135014321366990912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 8265060166213724373022) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1925227) (lf 8560181037701221892104) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3260777) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 116557896908816) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 9298077853035035983936) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175186156) (lf 129752305074196) (lf 16175186156) (lf 16175186156))) (node (node (lf 118209782210711) (lf 12215148598) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 109961766567966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 137997836746760) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 130854232637496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348923200854310916) (lf 954849988058832926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430052551) (lf 117661166649416) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 16845946950) (lf 1925315) (lf 1925315)) (lf 8121098337)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 1080958479508570156) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 131955757547606) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611172) (lf 1130537659237564472) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 1135019267223158860) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395921) (lf 7084369475098456277038) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639757) (lf 8560027917512914272268) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023080250851340) (lf 3416479) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651925158) (lf 7379562399781945344016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 918844283602698312) (lf 1777753) (lf 1777753)) (node (lf 112434528969722038816768052) (lf 134150485868566) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312397) (lf 16107462768) (lf 10537312397) (lf 10537312397)) (node (lf 16980091053) (lf 138550008840236) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 16845488142) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456441) (lf 130856380121176) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 2483101701) (lf 2483101701)) (node (lf 127554490237064) (lf 918833290969448500) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044953874296258696) (lf 8264916049926136627228) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911047) (lf 1130538759688732742) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 3375445) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 1117015865977405536) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 7822338320538517733428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368015970476) (lf 6051207674188580175886) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 711647910458277904) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 9150593946049359642640) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 1135019264740130892) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298276040563618513108) (lf 11006410788) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14966579351) (lf 783715955829489692) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 109963242962996) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 16845553686) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 135247849717828) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 900827140743299136) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 7896161312436369653788) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 747672309497905160) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 138549404876924) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 9298167919530025418806) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911023) (lf 6051207677487115059220) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 107212048416784) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 116558702215196) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 9298276037806919712880) (lf 778315) (lf 778315)) (node (lf 113039213253971785714155574) (lf 8560181053094384680996) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1008911880251736208) (lf 85770363232284) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 46734412161093) (lf 12214845494) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 137999849914406) (lf 942183) (lf 942183)) (lf 8523817073))) (node (node (node (lf 11208417415) (lf 3473723) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 963880277192015939) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1008893186406088734) (lf 13624729743) (lf 13624729743)) (node (lf 16040943819) (lf 1107960283043332104) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671497359) (lf 3162479) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508503) (lf 136349106503696) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 9298113881832055013440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852679219) (lf 891794094777991188) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870385950048390) (lf 12885450816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 1130484879725854732) (lf 1728667) (lf 1728667)) (node (lf 8121147449) (lf 14496235588) (lf 8121147449) (lf 8121147449))) (node (node (lf 15369347237) (lf 1080950779504255006) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044231) (lf 138551887888456) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 16846094424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 14167666970339222224960)))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 1135014320024813612) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852041) (lf 131956428636256) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 10402529348) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 112163273293900) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843385361) (lf 7896107279136445759534) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823949) (lf 108861046964236) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 9150449830861283524624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 9298276015816687157320) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576213) (lf 1044917583901917206) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832607389) (lf 16643981379) (lf 14832607389) (lf 14832607389)) (node (lf 4362592311) (lf 105564793733166) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 747682760227078164) (lf 16980353237) (lf 16980353237)) (node (lf 136905641107641) (lf 130857722298476) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1116991674574110772) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 7896017197248293535772) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 1130537661385048152) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3539285) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 123158389571680) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 8855446060660679245876) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826572574823) (lf 90169483231246) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004465157) (lf 900827137522073616) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 1080943083862753296) (lf 16711622837) (lf 16711622837)) (node (lf 136903762026697) (lf 1117009264277127252) (lf 136903762026697) (lf 136903762026697)) (node (lf 9298262528114529304756) (lf 127554355527716) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12953313437) (lf 918820090991370268) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 747687708499165220) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 1044943972181082182) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 1008911880586788928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827885064449117683724) (lf 9150593952646429409308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145189) (lf 127552476479496) (lf 16175145189) (lf 16175145189))) (node (node (lf 25839664226315) (lf 3473761) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025301) (lf 86871082516496) (lf 134702591025301) (lf 134702591025301)) (node (lf 990910679573217428) (lf 7822320312737077985344) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584211025) (lf 6125057704176870785044) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 136349911810076) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1269883) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440055) (lf 11140726822) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 319523) (lf 810737553727979550) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 117660629778496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 137999850012710) (lf 1990885) (lf 1990885)) (lf 8523751489))) (node (node (node (lf 40133315338247) (lf 3375425) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026049777679) (lf 1135017065582231619) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 8264961094718503436332) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3482023) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 7526974222785304559632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 8855446067257749012544) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 1098959680724041748) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 13423370312) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 10604232734) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 10403020812) (lf 1810525) (lf 1810525)) (node (lf 8121131065) (lf 16375513156) (lf 8121131065) (lf 8121131065))) (node (node (lf 8412526040113556504708) (lf 1134996726899245086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 123158993305676) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 16846258284) (lf 7047258149) (lf 7047258149)) (lf 3326211)))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 1335435) (lf 1335435)) (node (lf 15637880999) (lf 900827139535339566) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906183) (lf 136355548954736) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 138004279394372) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626571) (lf 3440973) (lf 42332338626571) (lf 42332338626571)) (node (lf 3691421747) (lf 116559172321364) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8855446057362144362542) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 130851279847436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 8855337954478412857360) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 9298113888429124780108) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028053) (lf 9076770944255903072278) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882882575) (lf 16912449603) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 117659421818926) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 828747553519894548) (lf 16980353181) (lf 16980353181)) (node (lf 1121531563521802424) (lf 972878680488017976) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 7181033515) (lf 954863187500105782) (lf 7181033515) (lf 7181033515)) (node (lf 1663115) (lf 8855301932278463594524) (lf 1663115) (lf 1663115)) (node (lf 13282196226605860044900) (lf 76974940848136) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 1135039060579942512) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 8855301946572114755638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541573166) (lf 8781388847497343172622) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 117108525670547) (lf 1008895936393117712) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 86871887822876) (lf 499755) (lf 499755)) (node (lf 1117012018962530504) (lf 9298276023513268551766) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 69827109511255) (lf 135250937036836) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15101075615) (lf 1008895937198424092) (lf 15101075615) (lf 15101075615)) (node (lf 106115624304824) (lf 12080627764) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 828752501791981604) (lf 6510288977) (lf 6510288977)) (node (lf 1139548160517701820) (lf 9076843028238220197958) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 1116998271643877440) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 8264925058224903012382) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712081641) (lf 1044909887320522760) (lf 16712081641) (lf 16712081641))) (node (node (lf 25840603750407) (lf 3342691) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 100065222246416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854716052) (lf 900825487046672448) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13577312605488510992464) (lf 9002758786880050085908) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 95668115193886) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 16845438984) (lf 2056413) (lf 2056413)) (node (lf 1117028513516142774) (lf 12348588088) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1466531) (lf 900827138461597726) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 16845832248) (lf 1990887) (lf 1990887)) (lf 8389599297))) (node (node (node (lf 1188989885118226438) (lf 3522881) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11142328850567594819598) (lf 954875282128011340) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855441318030) (lf 8265060173910305767468) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727060930605) (lf 6789068428839538032652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745353871) (lf 3277173) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 9297861653864642740240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 9150666030031676768320) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 6125057705276382412822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 105564659515436) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 137998105083916) (lf 6510321693) (lf 6510321693)) (node (lf 8121032761) (lf 134153707094086) (lf 8121032761) (lf 8121032761))) (node (node (lf 10847144912193109418018) (lf 107212987940894) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874311) (lf 13691240524) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 16509747227) (lf 7852564517) (lf 7852564517)) (lf 3514795))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 918828892922937388) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 138552693194836) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 972878684984377400) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004101) (lf 3260741) (lf 13490004101) (lf 13490004101)) (node (lf 105015105872015) (lf 1117004868713644108) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 9298276000423524368428) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 90169349013516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898505) (lf 3187075) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 7527082309176361648144) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 1135012667670364224) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528305913909) (lf 101165136543766) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020038606868) (lf 15033172035) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 698140415144149006) (lf 6241755165) (lf 6241755165)) (node (lf 136905775554777) (lf 16375513168) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 15637880969) (lf 1135002774548742190) (lf 15637880969) (lf 15637880969)) (node (lf 118760746303624) (lf 16912466044) (lf 118760746303624) (lf 118760746303624)) (node (lf 15638257863) (lf 1044943975603830854) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 1080987066810892384) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9150449850652492824628) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167116) (lf 1062926485121794060) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 13087408144) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 9150503874056812068880) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764553) (lf 9150593979034708475980) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461525) (lf 9002758795676143108132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 734173611149213724) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 11677974574) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 1130538756333289492) (lf 6510338079) (lf 6510338079)) (node (lf 1007731) (lf 127550328799300) (lf 1007731) (lf 1007731)))) (node (node (node (lf 738671712145571973) (lf 3326247) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15772016811) (lf 100066497904694) (lf 15772016811) (lf 15772016811)) (node (lf 51132727140421) (lf 7896125283639350624284) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803303) (lf 675614715459846152) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7526974222789667537028) (lf 3440987) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93089501971846011145191444) (lf 1135043458626453624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 8265060179407863906358) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192058031) (lf 118756785979406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733704834072708) (lf 1116999919636250640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 9298276029010826690656) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 1098968476817063972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 105563720745104) (lf 1134992876326379548) (lf 105563720745104) (lf 105563720745104)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 11141341222) (lf 843877) (lf 843877)) (lf 8523849841))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 105564056043584) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 8265105202209998159902) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960235) (lf 972852292208951304) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 3309929) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772796967) (lf 117657408552976) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 918839885556187200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175186152) (lf 130851816718356) (lf 16175186152) (lf 16175186152))) (node (node (lf 819742003734659206) (lf 12214362166) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 112160789856286) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 1130531058946473992) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 135252279214136) (lf 2039929) (lf 2039929))) (node (node (lf 10773348927598900822020) (lf 963857187447791646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 123158724870216) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 1269840) (lf 1925283) (lf 1925283)) (lf 8121098305)))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 1080971124496269356) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 136353804124246) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 1107986673805738040) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3211591) (lf 2885804043) (lf 2885804043)) (node (lf 855780147877691534) (lf 1135019264605519939) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418129) (lf 8264961095818015064110) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127639725) (lf 8781388846397831544844) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851336) (lf 3441021) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925142) (lf 7822284257551779889168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 9298167929425630068808) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028083) (lf 135249997512726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12684861589) (lf 16107044931) (lf 12684861589) (lf 12684861589)) (node (lf 16980091037) (lf 11543756844) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 137998239399950) (lf 16980386013) (lf 16980386013)) (node (lf 136905775325369) (lf 134154915053656) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279761125512) (lf 954862087988478004) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127557845983368) (lf 9150359765465805717532) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040911015) (lf 138003205521488) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 3391829) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 1135030262339436640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7896125296833490157620) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 82472901722126) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004465171) (lf 878296495001272336) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 1008885489824694288) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 9150593983432754987092) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040563618513076) (lf 108862657576996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095695) (lf 819744752848519196) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 112162266251316) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 828747553654112278) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 1044953867785797700) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 918839888039215168) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9150548916650155622428) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016103) (lf 747672310303211528) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046286980976582788) (lf 3318163) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025331) (lf 138546921832515) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 1008906380545622070) (lf 134704738771093) (lf 134704738771093)) (node (lf 1080995317913796782) (lf 6124994653782087483412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957683957892) (lf 10940022812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 117658213859356) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 1117024657439916144) (lf 1007711) (lf 1007711)) (node (lf 136905775538391) (lf 8560262117887677497380) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 123158188507280) (lf 107212853723164) (lf 123158188507280) (lf 123158188507280)) (node (lf 55531042086981) (lf 109964048269376) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 891803996086911014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8523817057))) (node (node (node (lf 13355901063) (lf 3506491) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 1080973874818842696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040681615) (lf 9298275992726942973982) (lf 16040681615) (lf 16040681615)) (node (lf 16040943787) (lf 8560262102494514708488) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3285391) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 138548129792016) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 954868682575216704) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395719213236274) (lf 81369229721620) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 963870386419851398) (lf 13087801408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389140541) (lf 131951999451166) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1130493675819008012) (lf 2056395) (lf 2056395)) (node (lf 66528440295513) (lf 15570108484) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12148056197) (lf 1080971123556745246) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 13422805064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 15570526312) (lf 1876069) (lf 1876069)) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 94568939765804) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 136354475212896) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 16844980292) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3457353) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 1008922875703066708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 918829989951537198) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823917) (lf 9395896332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956873) (lf 3359103) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 9298023783451228373008) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1117002667207360584) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664576181) (lf 891795194960723990) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414155484147122316) (lf 16644595832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 109962840309806) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 1130494775867523092) (lf 14832803997) (lf 14832803997)) (node (lf 136904835801273) (lf 134156257230956) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 1135006073083625524) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 8264952078723155656732) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1130533264412213352) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 3359063) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 1117024659922944112) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 9150593965840568942644) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 738668408778031118) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 918841536031588368) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 9298275985030361579536) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 1135023662786642004) (lf 136904298930377) (lf 136904298930377)) (node (lf 9298276040562678857908) (lf 129753378816036) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15100797085) (lf 918841536836894748) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702584) (lf 131953475846196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 1130494776941264932) (lf 14967038111) (lf 14967038111)) (node (lf 1139548161054703836) (lf 1098987168514834502) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 1008913531800387648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 1008892086894460956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 891787497708224520) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 17043571204103) (lf 3514795) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702859460757) (lf 94567664025616) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 8855337980866691924032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695761) (lf 90169885884436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044239291965458) (lf 10603749406) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056383) (lf 138548935098396) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 698140414741495816) (lf 1827037) (lf 1827037)) (node (lf 136905775308983) (lf 118758396592166) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351843) (lf 819744752982736926) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 123158187999296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1044926383417786406) (lf 1876163) (lf 1876163)) (lf 8523620417))) (node (node (node (lf 1188959098322862084) (lf 3408193) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11142112669538808283150) (lf 1135017070347386952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040845455) (lf 8855301941074556616748) (lf 16040845455) (lf 16040845455)) (node (lf 59930564993069) (lf 78074720927756) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 96217938911367) (lf 3391859) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 7822122127965194256400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 9150593972437638709312) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 891794095449096212) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 13690830915) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 95669054717996) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 9396248588) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077785) (lf 13288210502) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1368103) (lf 1134993975838007326) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 131955086458956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 15973179502) (lf 7852630117) (lf 7852630117)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 1597579) (lf 1597579)) (node (lf 15637733513) (lf 918829992434565166) (lf 15637733513) (lf 15637733513)) (node (lf 119310502125705) (lf 138554572243056) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 138005084799044) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 3557187603) (lf 1117010366271782998) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 9150593962542034059310) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 134149814779916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 9150485859658302554128) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865737) (lf 954875279644983372) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104933028021) (lf 91270471270436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551816850382935736334) (lf 16913031292) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 123156980039726) (lf 4228309023) (lf 4228309023)) (node (lf 9298167940976408625308) (lf 1130504671472320532) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1121531562716496056) (lf 108857020432452) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 963870386754863158) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 9150449837458353291292) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 78074452492296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3539287) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 131952335110256) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 9150449851752004452406) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13503584177088541540398) (lf 91268994875406) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 117110136283283) (lf 1080953530431176720) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 94568469331996) (lf 516147) (lf 516147)) (node (lf 1117015867454570696) (lf 1117010363788755030) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511223) (lf 7969822192339821985828) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12953297041) (lf 1080953531236483100) (lf 12953297041) (lf 12953297041)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1130504672546062372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 1044953867785797712) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 1116998268757762112) (lf 130303739125901) (lf 130303739125901)) (node (lf 129757137707210) (lf 783713205037154334) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175145161) (lf 1098953083654275080) (lf 16175145161) (lf 16175145161))) (node (node (lf 9961376916589078724614) (lf 3178857) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9002857885867424759956) (lf 105562780467216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 9076545763175022510100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532435) (lf 12080930868) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 98966650126366) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 85221278515208) (lf 1810587) (lf 1810587)) (node (lf 1117028513516011702) (lf 12348686392) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1351717) (lf 918823944785068062) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 12885934144) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 1269828) (lf 1892547) (lf 1892547)) (lf 8389533793))) (node (node (node (lf 1188989885118226436) (lf 3547567) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 91277957943849737030778894) (lf 1008918477656555596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130856783528078) (lf 8855446056262632734764) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722466349) (lf 666609716033650700) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730988573316399126) (lf 702640715162943504) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 9298239982621621616704) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 90170020102166) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 109962706092076) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 85221547048972) (lf 6241820749) (lf 6241820749)) (node (lf 8120901689) (lf 14496235600) (lf 8120901689) (lf 8120901689))) (node (node (lf 10847144907794593103878) (lf 810742501865848876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 117661971955796) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 16510050422) (lf 6778560549) (lf 6778560549)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p30082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24644338344900b20644778804a1ef13dc3af50f58b621712879c0c30291206e439881aa1e3180433386df0d5543be2e383dea1db00f404550eb8de21d6a874c77f17d51376267854089b313642ac84dc89c3017427050bda17a01fa873c37f04c941862b485630a0124261ac828e9107220c484805d20c143961a5828ea1c700ec08c808aa1c30ba410050df85aa133c39944e189c2224c03fc1d500fd43760c680c6a127189c1e3841d212542d62ef85e10049428e1e082f32146431c449d0b51125436e2da8572a17b42f44235033878e189420e9032a1b318641ef50d7831a010406350d58dbe421a869c6f506c9236648488d90b9d4186447905c80ff187c830407d80fa000403f50d1877e00bc1ec50cf8de21d72866c62120c5432e40a882aa0ab091c1b2474da0aa220a3a4c74d0b9a1d22864c1d50c3e0bcc10050c783aa188410050c58c3a418a861c8d30b7d43061e081d50c4208041f082e509be1d8285fc893216a07fa85ec873112a417285dc18d0082033a270c3c10c3a13841f050b98ef6190285bd003111d42d64678844a167158c22f50b18bc61b3a857c641215b0f7c82788de8a130efc2fd84b307b1141e28385610a1142ae2508504a15312d41ec50a78a820f9429d506b80820634835508d85e64232852c4e317c9428e30e84e507c142860d69080a13f422c02888e7213b01ec403c8cf100d0c4e318806507dd0c4618883510625426e01d811320ed42360ea908ca13305b40b5800d01da022a84bc843101b23fc40650958bd21774849c4f907dd4246006800902cd423e0048168a11b185c02c820085c71bc43c4876085c30b8c1a482e082df16d41f2850082d705bc00a816a8e6f10d423d47318242051a358c7370baa1cc2356c6b10ba61ab2488c911109b23d4426485190fe2142845c6150c81422611b827aa10f199c367409181220312109c3b10766084a842c3af0615420e2f58024a10304840b4507f8ba2174c3674c498fa62dd2483c0a518912236483888d07bd41f6090814ca0f7051416f5079812203fa83bc09101911d8e37887328ebf1d7c2ee8762a0eb0764839c633042541c648f8871868a21fc4384863920a218a837c7410e7a2f32836c26704de0904063506b8122031a834c17f02f2031a833c4a30df923ee48488faa08b4114367506583b60904012506380a24142830c2eb0401417e00b85eca0bb18841efc3c107bd20e641c88fd91de23f282dc1d90c5e17b282cc83f100113c609384f10959415e2d8847aa0ab24244015053907e237a455c8cf115541461e083df00f2223448388009b4b383415e8da4921f12e448788b1920a22c2481c5ed0f561bdc2b947f98ff2240a1ebc3bf07ad413e483888ca09b157c2b8846083cb074c0f2504b80c2022a824cae715ba055456a50438f56410a823c3bf0be610241eb5045847e0d92821c6f30ae541062f9840d0c8140fe11f809501fd40f639587ba819f04840a440cb8196002c067503b891a043281cc65b0dd1116e39387150bd9115622a854708b513ae2758ffd105940de81b8d430f8a351281bc7d9182d40d660a8c190f8e306a3f8cc1518321f845eb47bd8b321ef20a8c7a90f761ef437886070bd9052e0a5800d02a11fbe00387f10fdd0a1e2fa81e480eb01d40848286a06713dc1f740758212014403a8f768e970e040e445c98e96172432040758212013c03a8f54a05b073c2c881c6800b0014000902ca0630aac1b24f8585460c320cac1a901fe006c0b440758212012c76281a900ea04040248195202603fc184847500363e247c2816907ca1f045f7419584060652817c41d0dcd40ae0bc902aa04704840b6486591de2192143c04d1e110a062c98572832b042403a804b009204046f48ec51bce06a4140828702de408c812846d08e613f41b2902f0ae606541bf81c6a05f026c27e83e516fe02840528b4917c205e42cd902a91db241c4764ff58352059c00d80fe907b1dc47fa4837921220da091c12306c91fde3fb883c813305fc04c502d8be619047f983d8918323bc460502b8ae60d3c0cb501b8c5a18d41484829a03620a2814c1d90425409e1be83bca04b04940b350238242059a807c435201d40865b181b7168d407e21a847ea03b03f414a501b9232234209ec143027a009280cc1bd16e9405e21a8460a02b06f40e18b3ca027076431a8212a0233fec5ba500f8b1a1182806c37f0779402e19b8c2491d723fc47550098de21cb2803c389200b1ea43de50039212220a45bc919116d400640a88d29fff234c425c90d109522f646b88bc9ffb1fe445d4ffb836a2d62444c889119e20ea7fcc85d120a20827fbc3370cc21e7a7fac005000217cc1eb86411fe7220c48488e09fe3199c3544fef847e0a42264c4c90ae53fb67e6891291e718ac3ae47fb8ff623ca7f5c1db03ba0d927f4c7fb1026043240fc877102b243440f47fd8ffa20527f3c1e9070a099242dc90d10b53f961e483cb0ae53f8e289849f09793f861668fdc9fbf19f412b4fdd847e0e141b24fdb82ea16240c34fd9853a0be243ec835107f241c41f47ff8ffe21f242bc8f510ad214e48c88529faf07bc117490b921a242a7eac8751fa724644144fd1923a20c646b8830922f246448b4fcf870a099a7e6c7fd10493f2e0ba80a103123f26086881f121a20427e3c43b08f1) (ReplayFast.packedGroup 6 0x11f275ecf3121823cc40328fdf1e453aee17488929d1f18943c290ea8c8b00cc30a8e91216e0f82321c6450b8e190a745c5bd0a453a260328fde9d0b10e404c4e7585d20bac7814891800e2112421c44b07ad1cc687783d681bf037c10f8731010a0184006816d05ca05a44218fdf00763cc479788931d6620347428b1b0b721cda421c06121be037e75a8e751e620184398803b001a05a40cc816d05ca210c0428e8901be20360828e8681bf0184172884300ae3cd430a83df1122203406f808d1d0d3a16742844b1e413a26745810515c139d679880610e6200ec0068169033205b41728843010a009c1f78ff51e8e183c7448ebb1cea3af475b86d31d223a367f98f489d13018417288431e4a04147468e851d1e3a2402a90ff0da6414c7a44f2580c20b9457088439e8640f4082808d1e8a0fbc7fa860f1e4a015487f8843101a037a81ece8d08123a22398d03d0e62089c795503d8e6201840458119207a4264850821b1e5542867978f1f2142224c76b82e52045428e28b8be4a14344341e08eb51e3e3a1c0ea905d11260234018889505ca1fd408e816ca13304041f78ff51e8e183c84bceb51e3e3ce47438055212d420609090a1004a10f423f503d9e463cc27a8c61703fd22ae45588e69e9317cc31f4f478c5a0fba7a2cf451e5d3d0e75d84091d6d3c9679284091e413c8e79a84091e59224e82e8893218d3a46225904691531e84378879e8e630c5c0308f431152087c04581190e6244040808fdf08fa188c8528fcb1e623cbc85f910d0b7617040dd847b02d605a41e4843b05ca0aa401086590a7a40f43688655093617b445284db107e413c37890c707be187479447319fbe42947e58e9102424204850817b035606cc23d80cf0e620f242b7843d004a3fac16b84d29d233f7c8528fcb1e5e3b5c7488f231e662f945f5851309aa2f8a791c3170f0a0b8426b8f33175a2f8c16084b51e8d3a468868e9121d23c8c85e8f509d2344347ef847d0c460c5c798865d214642647488f4908962f8284cc61d07be223c44a9003108e01fc7918e851e4200c425a844b07a9238e84c905c915301847988f430116040488b90e31e5e3cd43be86db0c2a190c46f88e3209e22a41ef849900ae39d42258eb6a2331d9437887a0a22f0c5c0308ff504554406090908102da06ec0d581b30a7e1cc43c58f849e8701847a190df9fbe3cc4860cf2f07e63cb232cc6590f161e4437e85eca17f3f7c8528fcb0a7214fc3c884daa14b15842b4847aa1473f2c23e84350e6e11942dc866702d605a436782a9213f0ebc1864f439e623d0c7a2c3fd07e63d127a1c0611e620c5c1158ff51e9a10247a15097811a09d4070c0e1212e07fa84cc895108e07fa7e5c5571f9540f6331853d0a7e180c2c584daa04316c439b4ff58c6a0fba7efc62707dd3f2e2ad847a92330174860490d9fca4402482c067213123fe202909e91f30ddc7e548f78082445a47ac619217d100e20190a491bb019c7fa419580ce065246dc3791fbd235e3ca90de919f0174851428783a60a1a466c7a92079228680a9020830f05d40c3419f82ee067a0d2c17703491ece3d187b283cf074c0f3418982ea06220c5c1750315060e0ba8182830b05d40c243d3877e0f4a1eac3bf07a90f6e1df83da834f05dc0d341a382ee068a0d0c17703410f861e083e083ff07540ff41fd83aa07f23e1c7a50f850f8e1e083e290ff103488c483390fe20ca413c87f104d205e43f881690e7235c45047f590e61fd2404c8731011001e4678006913f23d444f489791ea225a409c8f510251bbe48286ee90bb241442e48c9921a2322436c90d10d91fce48687f29137243444d486f923221ba42fc91910bd22a647f88a88ddf23e437748c991ee1bba2e7c8dd0b9d231e46d85ce8aab23342aa48c5918e1552461c8c90aa921be461855490db23142aa434590de0d12435c86b068921a643683448fe721a41a240078fe6001a3fac7f5000d42560379094a18f0174863421383b2084a833c7ab20cd13c61e584f0a0bb017482e47bd8f521ef2095c17d02551bf63d586fc8493076c124419782f2065a0fac1d703e919ce3d686728f771ea43dd47b98f521ee23dbc7a90f6d0fbe1e383ee855f077415744ad879612b20d8c17b03611efe3d487be89ff18c427f501380e2404a886c05700ba3aca885c35906a60c32268c19109a2033a137c40d2219080630b81d522160802134c269069609ba889c55b08fd232e2aa83452226232a854c40d2151446601b90a8a22f06340a3911580360312846c61322164232189c41f078e13dc1894825904a0d14889c8d710dd211e4398846a22310d4232510f8cce17b2886c03720823fcc854510ba0a61902884c43508f1441e46988af921a22ba854c3bf0be642a2882c02f00f5440e40f83b689c70f042715101a08615cc09384aca1fb0f1c87e45c98c2617221ecc3bf07b143fe0ea8200a1c3075430b90e0a1b30e241b250bf83aa436413a90bea0e7040c03c48e980da076418490728b9323a448085c8a1fb18d421783eea11700ac03d40f581ea0092271c4e307c122ee27385551176241446347738be21dcc84550fb84be0d9287cc7d317b1424e0379092898f131c2b9447388e615ca27fc3c700de13fc1f748ef8a363012240c3b5038d11f623e85630901219e0d481689033)) (q (ReplayFast.packedGroup 6 0x142c2508540a29b0b64898514b848a0a528a4c3c908bd451e34986870bd9451638b87290bd9450e2d185a519e545062ee85d10e6544fe2be913c84b715a42b1850484ab096c19e8254a27b0ddc0508188a2773e9c73483f91f6944e62cb871d226944de279847aa26b0e3c3dd4f958d6e3e52877c59d21dd44ce1b59116a1430d2c1a38205214144c630581f4852f154422084ba85270a5c1a98292a25f03bc3648294a25b1a6422f512b84060c42894c58f2009449e38582c8a24b0fac39b5123870640120d3c5ad074e1d1c0d3512189fe3fd4186511f887a026288ec09b04a142c61bb8f430e16209c48a910c9fa3177485841a782aa1f0c7e881a684f7446c13d4d198f4a1e8c68c486b90c621aa88dc83110b1446630586090f7d445e11b8256a21b1a0c880c5850f6543be1c79004a1d71b24077847ea1d3197411950e1825a12ea86fc71f0f75437604d8291052e08d484d825921b3077c11640e5887a039404c50c1800e231a854c6970d1617b2059c38d215102a605980a9004942fe0f48228a17b158c232420984120c2a85dc38d216f163c3dd50af90c620b2854c58f21154286073828e916b209c45a509983d20b7284bc4a10a0542361f485eca1171a6c802503d8f4a1d1c14e903ca103410c3995073813619d4135507186a6099a82cc54d08ad414645884b89e97029c7a5503da0e21f0a81dc4c50ae50ae615c8818a0470a7440c4f4f857209627a5c3cd1e863cfe79f84549e8b3cfc2294f4386e215fc0538f41826e062a79fc89f104522f645e891c9e7b099412186a69e6b080c1474f33814a03640d2903b1e5b204c4174e8988423a2235fc0390d7e22242844f1f8e661cb415190d888e301a4238407580ea01ea441c48f11051d36015908b0e9a42a277fc4b71e893b5e30b878120813af660e8c230f8e309275cc8191d6b212412b488391060f5a759c3651d5b1bd41574e8d9172139a337c66f0491174e2f185d30e6501f6014804b20e501d603a807c89e713cc277857291f7166c22f488d8bfe0f5c0f2843f049641da41ac88d1069230e44f88c288e711b423946bf857e23ea35ec6bd0b961afa745c5ff07ad23ee2fe81e6908717fc42148e5886e19ca453c2a3061d229630d804f020e09d403c905903fd21a630c80510052042482848658b760742406c43f07be42dc1eb477d806e0af40f3477b8aae1412398c4a121b5148e01c85ff0a460af444587f703cd148e25a83d889c706340e444d18716099a266c03b0115132601f808a898f17fc0f2888907b1126e1a9826a88d316d480f446388c6156c23443d5806e0f5224cd017086a155c23c447185160c8e317902886433a347484121899a131a06fc05b09c5015e38785ec80a73ad4029821f00a6086c06f83f10242015c79a428987520ef2109c0330896084a141c84d10d1084e24c88a7114a400c827873080af015c3be8eb91e59048606f8121083e3cba090c0530436048479741238ac215a423f412181be04843bd8e8a8243037c044808700a6018c1f88f330c6a3cc4090821308e2203479a8f2d1e5636ec6dc85231dae06340e481c70b620ed424d847f09920c8419182e5056240a447b814705120a0c1bf8122899321944728f42893710d421e90dc88e33cc424d8f348427084c75b4121878e076479884d1101a3cd47968dbb1b7217cc759846b08e23ab479e861304de410476b88e1024213240c690bb11f63cec0a384af0dd60ac43864eb3a1023ce476b861104dd13467568eb289931344264890c9d5b18d418491190ebd3a2e7458eac8efb3cd43be8f2a9d77159c2b8847a9d7318542f990ae9d6f16e40d84eb38f3e2bb2049c09304913ab67568f4d08463d2a756c41f08423d3a3bfc5bb03951dee3bd877f1e813aae22490469d171df479f43d5896a0f52743c43508bd23062dd81c89157163c3db48939f9643d23b0c18103a1138602c90e085c70b54269405381be0fc404180530cc2108c2108651044e0b8c799877f1e550b8e78f8f2f1e663cb479584e11d76224c79e8eff05ca05b43b081210de23b5c26c84b51809014e79a8f3101be08ac75580531d5a3c7c74380de80a70fc445583f1083e3ad478f80530c2e3ccc79685f32082423410088e51e7a0b94460863105c63cec2598e8a9d573cc406f8eab1d5a3c7c743cf3107e2185c797905d209e3a1c7964ead883e1dec7994eab84560fc475588ab9e3e22ac7974eab8106021c1f8841f1d7a3ab47598eb91d6e185c2f9826f1d56048481182e5064e08040a684af00093af678f8f331e5a185c02a85f304de08041728eff20463b5a743c8df0db63d22455d05d209e22aa47ac58d08bd148e43f84b5110e400c46088e10a46125c32148ab91be3d0a24dc6db0b7a126c455864281bf3ad447a821f01be3af447a80631fea3cc477f8f2f00a63a1a09fc13f02553a1e79a861521c60f7c743888f20063a447964f258be21de43204e9180663a4247ac8f51d7a037c7924f458bf60f62792c2271e4a3bfc78f8ebb1e553c967448f2e91eb3ad47928ebd01be3cc477f805304563cd47978f1f0c2a23d4449905d119e3ce4172904f1e7a237c31582e31e7617c436d863e9e871b6c3214f2580ca0fbc3078f471d7a3cc4792810121c6425a792c065011600ec4068ae09e4716e41d881b09e430d1c18a4f038d92) (ReplayFast.packedGroup 6 0x674465487f807221f6745888b0fee0792421c35f069a05e40bf80c70196010c133483d82fa05fc0ec80710049087e10f81e4901315c40bc855f08be032a070c2750c3603823c4c5ad03491dbe1ff91648ec71d8c5888b2d0fa22cba3b1c76316321fa459c47638fae1f3c58a45f990ee0eda2fac84d10f107360bc817b039917260bc817b038d12d6032847a82b3180400b801906b615b4311815888cf05e40bd81c8889b011c6ba844d1b1604146f3444d80be119c6ad4403878e11e2200c35f06aa05fc0bd80ff08ea0a42181c3dd00ed046e077811a86031c3c3dd42e3805200bc6bd421f90fa07fa100c0452299037e06f8d630812357a06fc411140d01de2b8856708f101d6333905a808f11346ba80471bde087c06f8ddb0f0201dc6ad8029083201d440188072006239c10083c71bbe378c30a904084031e046ef85f30a123b5c82084011bf2371c30786111bfe181c37881d9221e37da03bc04701be01dc0fec1d703b208aa03bc0471bde087c06f8ddb0ec607f40be817f00ee00920fec03f007a377c6dc85231b31037e10f80471bde05f40bd80df02d2059c17283010606371c6ff81fd0ec620143b782010802013c4708d5b200617e20fec56d0a1a159c28083c71bfe1dbc30b84df02fa05fc0bd8763004a075c6dc85f5040217240278055108e356c6c581fd04e2045c07f40df843e037c286817d0abe15b40bf8ddf05c6366426a84b512fe25ec01242e382fa05e42af856d02920b8c0a340df843e011c6f78d75089a037c6e384030ec710346ef44038c2e20146ba90b9004e23844739003100e17e403a8d5a81bf086c06f8de31bde2014013850d0ace15b46ad84191bbe100c28290fc8807085403a8db91006400c41b850907b2079c6fc84af0562181c3c487628803184c3b7864081bf36ac2868def0ace15b41ee86150802037c281888f200617e46ad842b080517e601e8ddf10fe366210fc0471bde087c6ef84091bcd0c260be817b09f205a210fc21f1aea15c42af83091bbe379c230844b010e2f82184c0471bde087c0138deb1aea356c18485f908ce01e2402c5f31bbd17e640190031bbe3a446f3430982fa05ec028804f009a378c6e38dab09f205c41848ddf1bce0c046ff844b1bb6184c41e44678212379a190c17d02fe17a4841421f808e37bc226835f02fa0d340bf8077004a075c0ec85d90bce09946e386171bce35d42b8855f1bbe118420483210da21aaa03bcde7008e37bc6ba83c71bbe378c36d8e912006238430a84091e91011e6ba844d0ae205f42af817f008e087c01283c71bbe378c6f3846108960fcc53584671bd6108c6ad810900a217e436f80771bed17e66f58d751bbe112c2f2860106be0d341aa855f0d561a9c54282650f761e4454582230fce0ef452844678a1a379c2b3855f0b8a16f454043db8d52459c3dd421f843e37ac1a6835f03ae09942f3844d0c0235d42b885670abe379c6ef846108961aac36f8df715261f046ff903308f1087e22681d7069a0d7c13285e70c0235d410f904d0d550f5638e87ba843f379c28681790ace157c32e85c50b7a26f45058ab31556029c3e28a7f0d322aba109c2e5218d02160be817f216901de36a8212808f377c013844d0c020d7c1a680771bd6021436f8667008e356c01f803d04ca36e46cc86ab0bfe12d421f83db11161fdc113877d1bb5011e042844d0c02199c36f807700e637ac6ef8d751bce413410f8046810b01dc6f58ddf004e35d40428d5b081e379c225821f1b3245ac1ea421f881e009c0228db922d6210a042cddf007a00fc10f40779bbe009c6ba835f06aa01dc30786230c52189c1488de308ce356c01f803d0109119e233915e80ef377c013844d1aea0d7c1a68077007a01146ad82651b7217e46fb8de70212102c43488431bc6222c84988091b56013403c465987e210746f188691bcd17e630085710abe1b7c33384610d5501de226860100ee1b7c33385f908464134023c04703d61aaa03bcd991bbe009c6ba8df70cb200fc6ad8de70212102c4348de3083a01dc10c8dc68cb3011c6ef821f9aea02166f3904d089636e46cc835f069a0d541ad817f02f6021410f82270522376c16d80ff057a362c0828b068bf3003c008860106b615b40acc6df0cce19643314077809e424c7ef90331b56137c6ff811f00ee0bcc402815888cf05fc0bd8101020603fc6c5444f82fa05ec0b4444d9bbe35d46f9844d0bf2113c233824f22d236e28b5c88b101201d28b4c03f1ab6009c8ae83d71116202401f8d5b004e01d28aec40b1bcd119e2af857108ce35d46f9834d06be09ac8ae4077809a01da8b3c6030f22198a8b2c41708ea389a8aec44f1701281e20b8e14889b0d341af826b0ae2157c6f98d7522ba11946dc824f089a281a8aecd751be60d341af826b0ae205f40bc855f02fe075c01284671bbe0f1c22785f90066378c50489b7014224dc8b28a6b07ae02244458d5b101245728b2c3f707f237bc1128d5aa2c7022421451618112197c2144a0782fa05fc5038a090049457e1fc9062a2bb014403c515b889a35ec2248d7e889b113c2268e14919b16541c488cca2b3029c0c446898d121a542f651578b6e1d5c0b28504a2ab0e3c2ce9135200a1c3c8a34f0387ca03f4781466d8f5a19b42b9515383b60764147515182be058c012514f8a0e))) (q (q (ReplayFast.packedGroup 6 0x1b1c2f6480187463cca2a3c49511050c262d8830881c3015407042978a8e0a5a322c3fd0c8901362f8804c8fef0e1484c47a780ce219a263c039098d1e3629090a28ddf1e9c377477d8f4e23223b7c37709d51da62d8901e8e9b16c41ef42fb87120bea173c37b05cd1b4e2c691108cb300dc77f461b86f24432220c5b9088105fe304817e8c330e0c89446118b3a44d2038c0711fe913ae2c39158896b161c88191588287050c0cb44b184064212227c7510eaa1a22225c36b076d111e2c1913c83cb161c0f24441876603f40d84401840e1b1c7f743e182ca3c8a1efc58d0b890c8627581a2821f0694796810e861311fc2ad85c4860703440d242fd875e3cd217dc71f0f710b9e2c4818885c7123c08642c380d241d20cec19d08fd0a1e35287bc83ff16ec0e741e5814606220ced07900d611e20cdc395046e0edc1a282e704ed05fe021826303e90566303807481070454835408185fa0cfc17d407d809e3d4203dc593086a1cc2015c17d02fe00aa026c6130ed21902013c0271ab6013404088ca809b020c023807d1be601ec0ac83f10099020e041815980fa067404540df8bfe21fa042c0bb0d4d01f6004803b008d01ee0bc817f04c60312026cdb91bbe00e40ac40498d3a031a014c01920bd009e0148df30092378c0268de700f601f406f8df7004e011c042819a804f01f401380491bc601342b885671bbe05640b9c11508f505666f9817902fe031c062843f0496098c6dc85ff10f9037e6f9807d1bce009c0248de3009a01440bc817f0c3221a483183df1aea0404083888f018a362c80188371bbe098c4468db8810b189400b80191bce18041a6856706aa157c33386df02b2198c6f581510b8a1e342de83bd0fe101ee6f380270092378c02680291bbe00bc03d86250336021203dc0df0052377c01780491bc601342b8856703ca01ec23c8017003237cc300834d0abe199c36f85ed02a21bc435386a91bf210fc12582630bf621f46dc407b805201ec0f2878b01be377c01780270092378c02680510ae2159c190817300f2200441f904f1232371c23d80491bc601340b981ff1bee186417141ff82fe05ec145811501fd05ce6f38de300a215c42b3817b0202041c6c5907908f209c414581731b8d079602485710ace11e40248de300a201346f38ddf005e066c0f28dff0c3a037c831817b0202041c6c5828b20f107966ff861d02fa05ec6e388cf1b56113c26f83e102ce22541728847218d066e6ff819b020e362c03480671b8e233c6d5419ba18a37fa06fc02900f6377c0178de71be601246f1804d00a218042b8835f069a157c023844d1aea118400c801700f219642258803100237dc801883f0cce188c87883d70bda09942fd8223043237e46ed8dc70de201fc6ff407b809201cc213404d87fe379a024c04922ba377a024c04906aa0f1c013883d06be01ac1478dc7009e00a43138df300fa01ec400883f03fe43546fb4049878e009c41e8dc7009e05f40bc817f008e009403e81d71bbe36e42ff915d00f6200c80188371d16079421f861a804f377c8ae8009008e01046cc80431b72377c01380290336378c06f821d1bb6148c0248deb009a424c6d540df8336378c0048047004e00a46f98dc71bce0a1c6fb88a501be362a143c62706be0d5486a8475051d066e0048047008236640218db91bbe009c6f9802900a201246ed821d1b8e0c0c31190d504e205ca024c049213a20ea0b9c62111c5037e08a8400811f1b7c36740778d4e030435440498bfe1df2016cadb026e2b4a014c0730052037c0148e1b081638c2014c0291bdd00ae0eb8043004900a66f3802900ee00ac0168009050e010c020817302f205ec6aa8db91bbe20146cc81d3077e01246c5804b00f21d344018deb200620dc82383d903ce0c24220844709620b0c15b8137026636ac59e87ef011e066a024c11502f20122143c1790202041c6ef8d8b009311d46fb86110da63d244709003106e20343fb80ca805b00ac03b83c7005220f40168287096a012403c880320062032024c17d02fe0124027802503ae36d225ac077078e20f403990d8850f05e40bf8101018a1fdc444880c805b01dc1e3883d005600a40bc817f019a41a41258101005a0a1c41d880700f2013c02581151b1100b66f9817f02f203341318db8805701dc1e3802900e637cc013802f005a00ac41e8dc11b42182413181f505a208c203bc0291be601dc3338df31bc6014430a876f00fa01e44018807200620dc47387f7101a201431f86d10969203621f8de7208e377a3fbcdf30496098c1438db88edf014403e81011be605e40bf876f018e031421f8de70496098c6ef90471b72222c3fb82868edf040430a8179008636e43b78ddf100a1854406476f8196092c41a82868c37092c06642e39bc6418c03ec02f1bbd00a602389bd00fa01a4014861b05c635c46e78dd910d2374a171c9bd0c3637bc1718617089a418c6f14029808e01f403489bd089a1dbc53f8e271b06375c01490cc94ff26f403e876f089a29fc30a82e320c529fe4de8de28edf1dbc71884051c45281e2f983d68c37186c20283ff1c61186e71384171c4507fe30d81ff04ea362a4dec04700d601f66c58def1aea379c20b807d1006400c7488dde9197046402344b5869a157c35686ab0c0e1eea0cec5710ace017c25a419b8336) (ReplayFast.packedGroup 6 0x1f2c8665063983246a48ae81b520c62f5a8aecc19021604048ae81cea353042c080833103a145ce25084da917b22f4273508d895215ca835c6610115409e23f847d0876423271fc3b120d5360e3928d82994345cc650410b9836409c71f810b0c221c7c3e88c16a23b0ec41864e3f9836042c67dc7cb1831042e0858bd6911b223467d4b11886a38fa104c3b10411225615188948c3720f44de410b8216186c81386110e3e463a085d027070e06d45cf861b21de138c77f8b6d036a2e1c8cf867501b208dc60d8bf5137a0294415882f1096204c42b8255021609dc0ef807303ee08a213dc0d904f626f241ec8310689186e81381b516da2c4433a91a9204e186c0da8177204e0e1c60c8b9f18361e8c1bc8237233e26f4415884b10792c468d490270c3606d4813838718322e7c60d8b6d0f460de411b919f137a05dc415884b0fe6219c14d8bf505ba166c0ef911d2221186e30d8675204e2e7c0da91a9233e1bfc60c8c1b16da46d41bc89bd0e4a20ac5888c00a36708ac11980632051186e2719027173e1bfc30d86ff2365186e2cd8c19170e2fd411b861aa36b456460c51b389c630645c382370c363a1c5fa455384ae3ae4427855310e6115a8d8c63108f146be1de83ad039146b66d58256a18307dc18641fb8c123fc20f8c1f105b907e60fd81f92181019e0338166a35716dc0d85027a04e4132048d07900120242488c59308bd186e1bc861b1222219a813d16d075a409a8d4c4e3170d469e1ce83a5199d314e62b8c530f9a31522a7cfd30a9e26f466751a58cba1ba28d1cdab04a144d64139134a33f0e8c1d28c6ca1f705d44124e3f88fe1b14344845e9a8b08dc4124cf79046213412a4cf5903a0e947e989bc89c738fc8cf86111c7e138c38f91a319ea350c6a24cf59a863522271c4e3234633d471f871f21f633da8d1ce3f1e6a467a8d0c67521dd467e271904ca33b1d048cdc49f064316ac19051998e3e465e30881d0a32b019423e50fb8f9a33ea271c385066204041de81e906620e141a88353075a138a838c69b05ab41c41de42cd8f520e1416682670abe0b4c3df42cf8f520e142ce861121de0b5416790fb032d464e1d583bca32300440118148a31f306c8c6cc1523171f3460b51898e3e18440e45187875a0ef28c2c62f0d9d46068c08ccea3070e1439486a10f71460666487cd1995327e3e68c9ea2ff1f34635517d8d361b8a8bdc0a3030945e61d9909ca2ef0dec0f24fdb86f63f6a8bac65b0f4145be1f3847c9c7f431471f83b922dd45ce65187c5193d45be71f83ad06a60d441c2810122dd45c6314823297c3129c3a7871317c119ce85486730bd945be0f484e2a2db04040e4516b80da1102731c3f71cc545a6151830a9c7f41ec71f8bd6a2cb0f347d24e3f9c7e457e60c915d8666456660b914d8f8a306a89ac9150f65012602482649c7f41ec71f8bd6a25335c475b4e3f870a0ef2084ce3f1cee0424762510f8aae156c2414e3d9c7e38f40828e50a21b01840b350fda07e41e413550f38b6a11e286cc00b01fd43563e38ab4a19b1f1467b50c5a0f62f5a85ec06102d942e639c87c284fb03644de86b704fa20ba74cd0af05fd138e16d84e31fcd394e74c8e5302063b1a85ac2330456018c83a50a3846608ac191c063064508260b082088a8f17fc01c8546a13b04040e75099847e4072842c1cf203b0ecc80e5083817a099283dd063183141ae3ab8165061d418e3e58c1aa0bf030c2cd9110a09b04040e8504790721c32820d13320672134417427b8d6e09ea80ec6c920393fd61c48efe9fd3213c6efc4891bbd3f8634d82fa9a871f443ea8d429fbb18ac3b24fd58e721acc3e14f518fa2351a216c65b08593d2638f86108beb112c2fa91329e6b1a6c8774b2d87ca109a2a7cfd301b22cb42a781a49e673f940a84d458fce3512796c0a31f913bfe34c87bc9d231a741334e8b86da0792713c6610f41388e1f2847c9c3712241e684549bef16e43648df69bff19743714df781fa407a597c1dd165d37be2ab90bc9bcf0d4416d4de38f5a090c1b24b2d82ee3f4c4298b2d1031377e1e6887308a926f62d689bc84fb215c13e4d759aea32726edcfe9105d36866d08c749ae303e46b84dd98cba07a41154dd78746069207ac0fb01e9374e0be82a51fb9373e13b834305fd355607b8d549b8f03641d188a49b83028443e8db9a26636ae42688229b4321f461c4d99a0f2002483b4d8b90a620726c4c13b028200926c1c38720f535ee33382669aeb03646344d7181e60092402c52f1009010602090f29abf026c1734d5b981605545b64d5581e200925f0c2a70df92aa65538aa90bd919ce21d8672965f0a940124b2d84ee0bbc0cf4b118b02242c3d944399fa6069221bc437087209222b8c55f0ae22024232408182a607dc0404b078cb61b9a540c2a706c929fe1e38424937b03640d2491982aa067a201c3c908050b361c282cc91c73f541db48cf8dee17b2465c23f070a009c7f082649193025412442cd84ce0b341b248678d06219a452c5ab034922561d88364911b1f746a4488b82aa22262d581a2910715a422f487f83e208ca43ec589227921a63a887550bd9219e0528256908f095c22b8873109d20f612987f303be0a6c16e483b8d821b142f6483783d208ca41ac5b508fd203611f8266900b0f9428346c38d86)) (q (ReplayFast.packedGroup 6 0x56e2d491a8810302048b641578cea1bfc3d9400382b6000c0ab4c53879a3daa143c38d050d207e40f888a810302048264c39a3822aba435c32d07790f562ca83d4810346f45a8808106fe30e41d6886b23be332c60d837f18a6368419b918d0d36448c3dc85950dfe0dcc5e28bf518020a740f28a57826e295a6d0c37f050d315e0f580c104d1314e1d6900c987302041bf91d8986f00ec0634c2d8ba21b3a435c08106fe0eb41de8337236919be34c87b6810302045c342858b32476a141c65f0dd107de1158da104610206826828307560a141c1810b020207dc61b91e123b207241b883bd062e314c77f866f019630e462b83a10f4a30b461b829d1ae64074040823510d507de08081c9050a0a0c0fb838323261b243f88cbb843a1b9a040c44101021fc242fc5950f7507de14282830706042c0fb8cb523c232ea0fbc101050a0a0c8f180cb070602846bb91d923c20ddc8c081f70742306a0fbc175075647848ec83bd062e460422080fd053a054c0fb881d03ca2fd20fbc85f10320bd411a81f7051d478e1c187bd0d3e1a342cc87bb07561ea40bd8feb02f616e407e84351fca410c2f68f51237147861d591df866e0ef28eec3830f75476e34f871b0f6d015e2cc87bd0f761a3434f8056a3b30ea47ea427b874609ea141c28322d9475e31385eca3a3166434c9110a263166483bc6991d0d241e24f84ba856b1c743db4283920e4132128c2bd056a0a0c128434386e20d0a619c137180113ae88b8dab09d5241e5c3828507060eb4085810122623bfc48380cb20ee30dc6198c5706e208dc3d283a5077a35cc19b832b187230b414e8ea11d7219d489187b90b2a469e37891410eb941de0808285070644c477f80cb20ee2e7c0858bb5120e08dc6bb837702ea0cac81b8bc517ea461e14e882509d541de83b8284a2630a1483b8337231d442e65a8cbb99761f3465b50778706461a81bd1a7191e0e846514fd586560ef2650c2b704a131f61d385ad0756080c1958c7d106224741de834906960c34645cfd5052131f619583a70b5a1e240d180d102a6236e17e835909610a168b688db20990256142809491b7236c60c4343903a208c40c884d0685236e8da88db18fa322c6508b509b4300fc8984c8b875a322a650cb8710fa208c42680a106f240d432e8ca1173d0d0e1a182b304a1328611b91d304ad3156101910b18aa44aa645c3bd06920d2c2588c5583520bf246dcb8723a2042c1bc8c55191630dc11b80a110fa208c42688db04ae32d433a91a5206d315662a91d118fa32841bc8c8f1872368411b80a11046213446d825704a2332433a81df0cba428c3714ca196a20a748e89077173d31565e2829d23a232848d3823718aa0de43d18175104a21f28eac85f103208d422080fd02a60a3c0fb82f4a3a719d437451d198fa0eb41de834b203a40d2665cc1706362f1263ec10b066e40dc63e833706562e1c65091a7046e31541bc87a302ea21f440e8819053a306c3e28cca98fb0cdc1958b87021631f481bccbb0f8a32da63ecc55183640dc43e881d02ea0de43d187c5199631f414e8819046a4072182c305051d472e155871120cd449e3028268a15f04dc893488b86e6160c09b818690bb0e7c44542c79042217416342f982aa16ac17c90af034546f60858bb4a0ef08dc1bc887d073a1e8c87d4aad846e2e1a52bcff905911c8639085ec89c716241bd913505cd094e00e800f018d0846865876e83df1f5460d413b86d6094a085c4e3021604ec8de91d10202073c0f7817907121ea41d98feb0c2243bc2ce88cd0e2e1ca407e85b91fca3d448e586ab0cd211fa0f7c6110e521c5c38f838921de040477f81ef155a295a0f7c17907121ea41d98feb0b3a451c36182070c9608441498197213641dc0f7822c956b0dac12b4aad956a1f4455651d1a37a41328e7c0090291473616f804505b9472e22085b9086a120c2b984fd1219472600f80110189471e2d683a7034547161c4872b0b2a1efa8e1c0d122dd1e261d38788a37b042c1d5813b071246de19883bca2f319241f384288a3f305c600851f17cd45ae848904aa2bf1b2480f514b846a1acc14a5085872a0eda6aac0c9032d050604d8d548277050409d81088fe303f43f8413b866a04ea6aac12d032d35260fb86b301a20a4a3f8c6c9052505068af813b827635243f8413b82760d646a4810b0202421209dcc191a9204248bc8d49236e042c84e91bd0d92470c1c382dd03ae0b7c09d8141021635548a5829322d600928decd4902161c8c38991bd2382470c36151c194aa1f2c55951bda36e3524085838722f205e482a91c0842346f40a08210a38347048e1ca570f962ad28e0d1bd0e261c8c2f691bf8c8e1b9a108c13b1aaa452c1498211004945e66a49179021546f60ed81d9052146ee21d87309e573d8c795824f1d2546e61038292a36f04046a481d0a3531d1c3e150558f5a41527a8c6cb0d9a17b271ec5db0d5105860b0815d004935260858cf986fa464a63ecd490742332a62acc550f8a315a540c7ab150130b662a8c390e7e315a446c38921bd19be4838c2d014631f204ac0950cdd04264468cf8820738f40848103020e3a5a085cf51021645765eb8c1720c71f4460d4f51a0c63d248d4410b8662042a483c0a1120d352e0da8bd699f3352c7a88cf8a19b197c373488d911a) (ReplayFast.packedGroup 6 0x10447d2489582f6225286ec57d11f1436649b84851269433e1b68188a157076c1334cdf8af215dc66f4b239652121459150a38cea009a58fc06904610a961528b1ea13b2f4c2878bd4a107301c2878c10988b15f42bc857718893f562ab8fd4965f166422f4387870e2cbc16f82dd03ae3622474c8e90a0141d61bb837b1719417e0eb905e854b121459340b5816a009209fc2a5027d40ee2ec85e70d5d312e2bd857d0af2312a38cc71920cd002e005800901fd132e265903aa0bf07641144df3a2b637ca81bc82903453fde7fb85170a3a2ffa7fbcc0f0a1e30127c6c2751f193fc634e905e9fab156c23c4cd599aa33ac28d8cd899ab148428e8cd49a3b15ec2bc85771a393d065c5851717093ae62b484828f1b1e34607851517d53ad64458dfda1962172390c7110e41368623f857309463d4215ac595056933de053867f19ee1dba275c0a70cfe13aa6bac6070d5535ce2ca845b0f750b1e09b82c71115356e3838a569867306c6198c15066e462a619cd731ab640d45da8c1b037206fc1c183bd075630545b68d75050e2e7c3e68bc50b5a0e0c1de83930d6e2d4460b8bf506e60f542c3814b1866061c40e8fd3122e068c3e182ed1dc135d65e28b9f170e215635b85ad02ee0a741d087a5193a08dc48d882b10a935ce8ec8383206927ae10180ef051d215642a87c313d609e26adc08115d1352e14e8c9c9a931804303879a9a630e047ea4d299ab62f12692c3f7098d333e3008ff09973182c3974c81990234c465c4c818e0a3202195c32b06620aba014d1bd005217b2666c05f21b2022a665c60903e93326327879e998f07d4304845e80cf32d4033430783d6420a092c307024932d600d801501fd233e7f288cf0ae500a6014801f01fd32ce350871b0f7104960928c298df20aba17cc39f05f10d0e1b985831e8109460ba81771851062e0ba834304a2062a0a1c597071602f40a14ca38d66056e1d0815a821f036408749bd874a26f2619cc3316a1323e2db90aa99031c0c6594c758eae05a2636c38310d531ae14e8a5698cb0e0c1ea4c5d81fa073a040c081183531661d991d493d70bcc0d142a982f201ea13ec2a904f902064f58080955b05fc11949eb8faa305219ec74f067927a6253857292071d3c25385008deb1d3c3a990a88a9f165c398433d8ea61a22165c4a902560d742b941418c62240a040c14117ae042c5da80810702476416581b5155a3bfc30890ef0c0e19d434d833d23260c5c3d4817907563fac34386ff0b3a2db40bb8c9f178a0a7460d8989182e2e1c3d2873f06e2153c425885b0fe60b2411a812d06ca065c37a85ed0d86192c10390dc8a9f16b448d882b10c21f0c3c48d4905ed0cf60858bb513d227ac2a7829d0f4a05dc81b833d173e2e1c64e882a8a9f40dc6408ca30a9e34a24f5d03718ea323c663854f846e0dc4052854f1d6927a681b810113d227ac6368c5d18c631ac6328c590f4a0a7439f80a5046e0dc475c8dfd1ae61d7c86786f11b3216d43159026993f0e7c1d38cce955b2ab40404c9d846e0dc43f94aada36a0b2e1c091d90216478419b865d0596167430890ef0d3632740cb82011559327632e817f155b08cc171c22b06461b9a165cc1b070247648f0865d066e0b2c3cd8739036a40dc5b685ad067a20c448e87c30d661b9a165caad066e19741c081b523b2478408586ff0dd219d434e8b6d067a20ac42d890b05c617748d9817f0596065c2ba8bb5183214d61ba87b28597077c37f82ca85c70404085838123b2478419b865d23be0d4c37f86750d3a0b8c39a85970a6a077c0bf8197059704b45da8c9d05960dd460c4c9d86760a746669101198d14d61328233045642d405e80630a6a1e7a556cc1b066e0e040da91d923c240dc32e810b16da16b419e8831123a2ab43cd87390f861acc3718c69216a07d4004803f20ea08c2634c5d10c1246ca556c38123b2478419b81b50cba40dc5b6833d106224742d6810b05c6469455686af0bc6176c39a91b30b2e31a2556c38123b2478419b865d05c6166c55687350bba46cc634c17f0402065a556c59b0cba0cdc1c091e123b21b9c35987c30e721e7c267819702fe428a19ed037137a2e7a171c5d10c1646ca0a0d0351a96050484e427d865e12c20a0c08121de184437f838f0b3a1ea43d7810b155a0a1c34791d904fa05043038179075608fc7f58da106ca1bd42f682071ea23fba0a0c10b2216306c6659181053a40dc60a8c9f22fe349406c827b137a0cf4415882f10b6204c164814105c509f6040838f155a476414391e1182a306c81b8b6d0b5a2e7c35b89bd04fa31a4418891d0f860bac5e24c69866e2fd42478f5e955b463c1c791e1193a306c6348b9f155a2db2634c10b196a332414e8c68993b0e3c435c3a910d531fe2978ff6955b2ab413d4c698f4a042c63f8c9d1aea32d46348371046e467c3c481771079352e6a5808086030e3418048e38632238a6d0cab11b4247961c68364a3c70cbc18651db83da08aa52bc37314ae222a8e0d0cb1b8d46f600e801701fd42be18c83b69a631c1c6985023873a408a7fcc37311163fe485746fb8df612a415751a985560c32889c5572225463625586fca2a70ecc07e9152a0d741ac114516d8e0a138a29ac535011540363d582ad06c936862f48023055d349e00d800d018d349669387cd1a49)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa041c821116212ea03fc0ed08f501f63c9872e80f317442ed86aa80a317f401c88390bf5013e3338c2d0d4d01362c791dc806f1d4c28040338cb629fa017c7c717d900163cb8540800300040028219005e00dc0198411042500de6b082171c3900be6f48005009a075c017860b00a100be27080050432075c01b807900fa013c2f78df10dae18fc4709003005e378203ec04d1bc900be0178eaa80f301e43048df480f3013400281d700a33794027c7ad0f560f1c8da403789c201340028215043200043d687ab03ae183c01b804f1c5238dc1e386090bd9013e0028219042a0134270800103ae00dc309804d0f5a15bc1b185650aba075c6f28e011bea0f1c3048140806f00dc36b8df0806f15bc2ae867508be183c3d687ab1bc2112401b887f0bda0f1c2148a6a806f15bc2ae867508be171c2e5802f08920f5c4428887200623ac47e88e10d0a37c430986430ece013c7158e0d1c7600dc3c084f71c69013e38187050b9a171c2ae856b0e1a32c46568cab0ece1cec2698527006e38e43bc8e10809b00046ae8005043237c40268de11bf617cc01780510f561ea4305807f11fe200c3b390030e5a12bc03e404d880a185402890ad0ee500de3d586330eb500166e484e1009a20fc46f8845100e21048018037000a01e40419201009e027403f8e1f0eee386204ed1fb0832104470c40838f561ea4169860b0e6a12bc6f0807d8be610448684079800a01f4026883f11be21144038841200600dc90082d91bc2185c31f804f005e281c03c848f1bd1013601b82d9009901f63d587a905a61e5465c404d806e001430b804f21fe0b9403e81d51bc200bc2f983131bf6020c320804d0ece1ddc7008ded21ee1dcc6f240838be600bc1df88e111ce400c4038a0721a2196403c843f095e366c02282d1029a04743f780d5013a36340418d78862717cc3d587a905a6182c39a8cb9095e1d9c1ec8ff323f500de00282231be100ce1898d66800b00041188ddd00020d5c1ae84fb0c9e192c3128651061a00141a78357077a00cc01b8cc50f9a330a01bc7a9063a335c3ec8cda80671ea468a8d170f8e3442002c1d70c0a12cc1ae8357061a0d3c0028033077a00da27dc1d70c0a12cc27087ad0f5617b46f28de107f21ea427d865d0cc214265378a770f8e29ea27dc7a9132e26943e2899e89c300046ae44b38f5a1eac1e391d687a70f1c0a04313881638ca16cc4170822385a10bc4171c2d084e2048d6480ff1044882403785d61ea43b68cbf19a21f2c66940339ad238b41fc8e20800b35646e883f91b99000601b800100fe001401b80010442085c03283c707e200fc1b0856f03ae438c04581170132009408e8de1077e10246d98dd51c0a36046c7805909c20754019808d1121001600083f10442085c1ab835d00c2084c27f830d05b213e40028f4723d50b66000803705b238642048e2e85b310342098e16842700dc000807f80fe384c2048e2480ff0fdc1fe8e16806f08946f84001844a37c401b8221042e000202ecdd500ba389202ac11711b9000641f835706ba37246ee861709c236b410988e120060c4c1868e0105d601fc86380551bca36340008005883e13e448240019bba38043b88ded1bc2000401f826f000a14246cd84af1bf60b6483e4313907e377410988e12006413c3d6856f06c615942ae81d7062637b482e8de5078e0504304860b1bc237a46fa83d31bf50c4e827831320ba3792109c4e11b5a185c2598f251c0237ec2fb8ded06261e1c27d8de504261d7a01bc221042e08943d4888111be37c46e48ddd0c2e3c946fd860b096638042fb8ded0f0e378480485f3095e0f6426780371b3517de76b8de08967185c3b886410be637821e9c5f7096611241e952018be617c470f51ff8666464a8fec6230c5e08b22fdc4b30bf61c328fdc6170c810c161ac8304a1bf0e242c790de850310d414048399072079a684c347069213fc038830a903f207c1db4b258b16134c2b0c5610b892c766848b1d090a2c92684c493091a34228fcc37d23020ef28fbcbf71712029c5a951f59806305428d8be89637124424b8b1aa39f00548e742d586fe0b528f9c3530779463680085bea167163485985c495fb0e0c3dc4afb9fb62be686581a295ef1a6415a4af587063bfa579c57d15ea2bf457b8afb15e61a643f28af895e72bf42be918d15e60e0c3de8af4a31b15f457b87e915f52bde2be857715ee2bf4632917b95e61f5c57f418786e6061a306c60d08f944de2c3917a9bb30cd46ec4d438fae350a659c38d196524661cf8918855b0ab48c6485986be009c33a834d04d5066e42c819aa24316d489b503d874240f225ac3770969403603791209f1b2f3c28d8bd2991b0e846464f5782fa4032737c4f923cd32461cd8397072a324272dce5b081239ba763cec71f1a3d5a8f8c377031139467b58e5107f23dda8f7c5a50b4e2c0a8f6c07108f9375e06c8dd6a3d715942b7847ea3d316d42814eb98ac23ae28f3c06f07dd47560098009018946d631a85eca33f30942908bee8c1b20d41f741f38e4607cc30646738bda090c339518b87121efa8c0c351068e0b728bfd01307c201c2855c1d72155456e2ce87bea21715942b7847895fb15ec2be8afc894b404c118413f894a04fa57ac57d0af22bd238cc2a70e3144061f38636854b0a943e78b229f4b) (ReplayFast.packedGroup 6 0x11dc4a685670fba13dc5684567952a00cc4c482130ace14dc5654567891229ea27bc033131213dc0e3447788ee249c0198989042625e424489750a6e1f444cb4477803e00440638033131200e43e5845f08ee24dc4958949014e02cc49744778066262401c8477136e2a4405080b3141111de01989890072028c05285f688bf084c6bf8d810b8617047f2409d8046004400f838f0b3a3d2479a83d5029a3552019c3d70072117c4d285a5013a1f5c4b784770f9e265c1c185bb09ba31948c880330ace0ccc36b8351077900ce28683f5006625d22b3c5bf11a620544bf89531116258a23bc5bb1102211426e8886813b269422f80390b761f5c3e787c9013a11dc2b384dd070617a4545848d128d17fe86c848d092629aa2f4c337235d159e4a4848d152111de23b848d14a1027622f8979090a25d404e80388acb167438e8547829a065a144c37d051114262848a690f9e2982284c7d70fd22b2a270ca4d0fae29ea23bc9330fae253222fc0390b9a0f5a1fdc3fb15a21f8c53443fb8fae0fea1ebc3d7133d0f661ec87cf0fb62b421eccacb0f922b1a1e5c115008d0a2e2f285d713761aaa10fc565157a285433f8a9080bb02ec8074039878e0f2401c805d08f616c4201405d8796177c2f286cf0bae0f2423b80ef140e23ec32186a88073177c2f286cf143a00e44f78ac10796296c4e0805d01a203bc3c4899110560a1c80788151abe2af202eca5b078e0f247e5847b08c216c405d899080730f2c2ef85e50d9e09c42eb83c707920f6422f85b10b1a0b6423d86750516009c7f287a90d52092c01c8001078e37946dd8de10a8e372201cc001078e375402e8e171c4a3cc431080390bfe087a22fc9890fa626921ecc3cb0bbe17943678a1d0bae0f1c1e483d9124e03bc7e5847b08c2117c2da85b1013602e405d89890d5213843e989fd154a28644e78377031220747e9885d039631b452444e1931223f463281ca87b30f1c1e483d901de11ec2d889890fca1f4c56543d9929a1f344a343cb8bbe179436783d9078e0f241e585670b6211ec14580ef0bd2138400c80110a6e022c49a850911c2122424a8a84926b24d44a08937090e23822f4c5fb0bbe175c00c801114ca0fc43318797011608a400085e894cb138429b85088d0b000413345e98b863f922b3c3cb06c51246248848515090f2e2f285df079616c44c485670aae1b3c1ae87a90bca175c01185e907560e0c89186ab047e0d9419583bc8797177c2f286cf07920f1c23d80ef0f5217ec7f2858f0c8628740e4412187920f2c09084cb0d0913ae1bb84ea94b70f242cd80c308c128761e383c90b7203f423d4a0f9bb606921ecc9a504260f644c44a078bca175c1e491c908c2118c4ddc5990d5126461e483630b320a1c8e48460920f0cbc895487f86fa21fa482d18d111523fe0aa919a91fb15f42bb89ba91d723ac4a0849314dd23ae24b84911269239e58e848b163523861e388e122760fdc202c4051cb123861e38f9f05a23ed246fc89f11a922461f8854107e9221e2bd857914ca173452848858cbe022a440c57b0af22a42414c8290b7d21fe19983bc908b15f42bc89b6821f0e8c08748419fa6375a41fc6cf08f920e61dc83648e5b379c1de45a189ba100e201898889bb1844877869b071e16740df872d032e08040da8af50bbe20e48c983bd0752137432f91b289bb190c2d089890046004441f83f5099e13747a4814c907f24d45028a6b13ba200450e48398c220e3c2ce81bf0e5a065c2eb85e911ae0fd41e3814112e9201e1e6890690071a6487747818b061c1c7f14779871a1a6c3dc4777871a422a2e6c5990b991dce44588b509791dc61e68eee8edb165439dc69b22451cd634d880c89b3051c26c472d8022007c57a8f3501910c961c7819685130c94144464186fa1902386c59911191b5e38f838905bd1a162ca84da8cb3459c1174651853a0c6c3a082f88c871ea40bc859d1fc91906151832505bd171e19a81e905c115be535848b14dd068606881a0842715bc10985c68c7f0e6425a46158c2a2b2c3ee8ad08c2b1f2c3e88ac68bef272405989aa8b9b0f2489645c7a1ea15bc1fa83c700320f2400f85570b1e29dc23d82d30d9229ec3e58a4d038a06f407f456f8bee171c33085b10bee17142c785c70ade2af42e68ad08bef0fd430a893514de1d34535848f0b6217942eb8011003e17142c7859114ee1a9c4d980c70bed18562d885e50bbe0f1c1e4847b05a603bc36744f78b1e1ea41e483cb09ed17ee00c801120d2011a2fbc67b01463a9a2e6c7c70f9a198456345c7878e10941fa897489ef05ec27b456f8ade171a2e5c7350f41171e55c87c7159515be3ec87c5158115962b28a850d06283a2b2c67b0cfa2822270c99713221f644cf44279ef63cbc1278e9487f71f2453243f5884e0f1c1fd83f5080e3dda1fdc427078e3da41fd8f6a884f109c27044fb8b5e171227bc5b30ae513861e38f78884f3dfc1f98f6c880726941ecc7d313210d761ae8a5b0fae2b021aec7eb06b90f5e3e489a486c717942ef85d70bd20d8c55490d515610d8e1b187d30f922af21b1cac10fbe2b421aec7d314d10c4e2cc87ba85b316348a442d38b62100a168c4111cc5086606a9176842f0df48ff4213878e050632f8424823b045c21340d581463d1204ec3c722c101fe1e383c90b72)) (q (ReplayFast.packedGroup 6 0x26263d4898905d9185e3d482ed0042003c0a38617131328e451b81bd0f9228c230bc1d91b2e0bac6d3894d07e90bb64af831912d50afe4bc861712be0084007814703b2075c1768ecf1d9a0bac15f8ed3129a3b42176c1d903ae0ba41768ed51dbe0afc4a68edc92ff07640ed81dd03ae0c6415e896b1b6e0eb41b2461792f207640eb861705d20bb44af82c1057a3c9c4a68f288c2f25e40ec81d70c2e3bf415e895e8c2f075c30b82c1057a3c0473a894d8f0a07f230bc97912bd09be007802102f225e40a3897f12be008400b817b129a059c3b381d903ae26246e58dbd1b5e367417982c51c1e382c3c287871c12381c30b826f1c0526260ec81d713120af46d482e91b6926266ca82e91b2125fe4b2894d86aa05ec0ec8017004207744a64979801e00840ee81d705ba0b6c392814892eb05e43d4838f1fd525be50889ff0e0a284a4b1c99312be1c144cd49538fae1f2c557494d861631d41864949931a19f44cd4947868e0c2a4a0c9c30142284249bc93514c61f6c52e49358fc61fa45614933863231aa497c2031f0924ae14a8075051d249e0098009018d1d060aa831b0e820e7c7ec48fd8a26467247dc7a30b0221b2475c3cd0afe130a470d0bd001a412a448c5a71bad221e05091ad227d22061f291e890d3143c24f85bf220e12f2422c59d21de18443398d749077163c87a477387121eea396c3e508f51c862c181370ee5098612e826106c91bd66038bd30f963022361c2ed05d23d6a344cf0f05d63c12342d0a502dd19ce1c683011966401434784388c8718ac802866702a11886333862d0871186e29b865b0f310e1e2d390370b7d004600883868c2b0044339460d802235ca2ffc0111b1117ee0088da08bef004439041618022058219ec011067917b600886f480af004402b45e580223d422efc0111621175e00890268b9b004441d45a1802244a207ac01101e915be0088d70889f00442274075802201d20acc01102b1159e00890a88a7f00443614509802221a227bc01122a11386008915489bb00448a3449980221a22248c011228904f6008813c8153004405444778022419222fc01120b5116e008845a82a300440a84439802217b2012c0110049100e1be872c87f707240d4850a87930f2470843f580020fd46df8dc30582364a1facda5057e0b146cf43d7800236ec6bc824f1be90f260008dc5057a369a1e3c03d032d0d8664e887686bb0b146b6411d8ba21d6a05ac4a10a4a134a055c4610d59027600880ab016901fe84e8bd68057004401580468073003484740338066339c3f48d2a80671f3c3eb8ce28047034421c401991622272008c0110072262400c83fb0a120d740e8838f00223bfc04e4011803200e44c4801107ea04742704011807226241eb807f0032072c0088597071e00cc1e3847d022a0d840cb4011803200e44c483fb002200e400c807f039500460118011071e16742018f49029a065c08a83c8880700e423b8988823b00cc1e3811d08f90f6e3ab890686c3133c308401980320d821ecc3ab1fdd0f2601983c708f902de05b826480330064019821e86c70dfc8f04019807226241ec801900661a6c37243618072100a16cc33721d10b4e32d879e85170e0c8ef412182ee1e941d3861a803f03bc1494019824200cc1e3849900660f1c23e81150242006401c8989003e2bd40198b0707b1007e008801f018a00cc1e38fd502423a1c2f285d70d5200e42d0401985a60064537803913121f4c53d401982420b4c1458033078e006408a847c803300641fa82d3024200e44c485e50bbe175c1e48a0711d6166c1c088fb07b6238200cc12105a60a2c00c90e285170f24230828b08c50b4e0908039131200cc57a83d9043f197437341218072262401985e50bbe175c1e3801907920d8409085ff08f23f54306807f0b6a034410f82d905a61abc1c184dd0f760d8c1fa8a0514d629ec4ee89b304221e221b1c7910a7d0b4e01c898906c2048410f80330dc9087e248856e8243087c7c18039131217942eb86ab0d5e0d8c32e836108be0fd410f802705a6224429f85b50241117e53d87cf0cba29ca1b1c5e50bae0d8c16c86aa86c73e0c10fc67500661b9433a8033078e117c10f43618bca175c1b086ab007200cc1e3845f06c511de4cb87cf1349117e7ea912286c3197c16cc0330dcd0b4e01983c72215084e1b0868482e70ff420b8e5680730b4c019c033131200e40e1896f02e61f2c4d24173807200cc4c48213133e1704321403985b200e40b985cd133e26943e5896e85b300cc4c481730b1a00e416c869d079211840e291c882e705cc0198989038a13dc0b9845f152200e40198989042617942eb8011003e031c2fd85c30b8217dc7f286af06ae0d3c54a86e9077a1f143cb8a8a88bf11dc27b81730066262410985e50bae004400f85c30b82071406385f70d5e37cc7f2845f014e028c497445f88be36142248d7c88ef13dc0b980331312084c008801f0b8617040e280c7125617dc4e485e50bae1abc4d58df30d0602946c28fe482e725bc019898908ee084c1e383c90b86170427b856702e617de00c80471fca0d3c1b0800104c9159e30a80390bca175c35791a489ef00cc4c482130b82170c01c80190022007c3d480b31fca0334023447780662624008801f018e11dc27b845f152a273c051894c89ef) (ReplayFast.packedGroup 6 0x22c32f8421107d05c603e83a912c903360b887af00fa0eac1d485e70bc217640668a01148e286c1dd83f50d9e29043ba86a91f290eee03e83a9019a291c0b887c5148503360b887af019a01f41d483ad077615841fa859315661f7c55f45938ac2179c2f085d90bd61f243e38aa8877717842ec85eb0eba1cbc1dd8f9a87eb0cdc1fa43bb83b23d6400b802105e6059c786417180fa0eb44aa89a100fa0eec0b885930e830cdc4c44593804201f41d48017075a059c1d5801d01fe17842f5875d12ca076449180d91d7e3b241798eae82e301f40b883bb875625720b8c07d075225940b8807d0726257c4cd895918ca25ec0df83ba82e307140b842b99e723b9c15e8f6482e3264c3e78984819b03344cd89a10f9205c42b08984829f20947a140cd8dfe05c4308800f003a01f41a387bb0b3203340108c65029e0eac1d483ad0726256415c8a39148e27e45148a9313962a741b8829d02ee08dc7a180a7026e20746b5881885730084007814f12be1e941b882b913be278c4eb89d3134e3d0c14e823721f50ae61b887a502ee0ae44dc8a21147a29f411b9186857305dc1b887a503ae164c50d8a3b135e08dc7a180a7026e207415c8e788b270eec4d68a1f026e029c73d43bb853a05dc1b887a5046e206440e888b129d05c637f8171009a0eec50b8a110f9e282a1ddc17100fa0ea41d583ad07260eec51a8ac913e2290c51283710f4a05dc14e8237193a2064415881d137a250c0df89c30ede21545438af5156d0eee37f804d068e0eec3dd85950f9e28e43838a9c87771bfc518870710be2a5a0b8c6ff00fa0eac1d483ad072625bc4a083bb207605c45668ac3146e27d45228a270f4a0a740bb8c9d10c21f3c3a089c10b262a820b8c3a9075a05c438289fc82e3258c4ba89410bd617843ae86ff002e008456489ef1382164c0b88a9f02aa1d1c78745938b2602d21ddc5eb075217843ae83bb1392275433e8f9913fe1f1c56449d5959a1f3456143bb875a0ea41d58a0507263a1c1dd497594861c14515496393e21c144ea43bb940a250437f83bb138202d44ba85eb0bc21d744b186831f3227fc5648a430e8e2a7a502c9410b1627041ddc9ef077527fe3828a390e7e28aa4b1c9631459277629890f492eb2b345618a3713ea291451387a506e205dc2d6829d0e7e08dc438891f0f860d7635986e480fb0d744ba89ff00f9267e3e28ab280fb01f44ba835d0f5222165668ac30f9e2aba1ddcacd0f9e2b0a1aec3bb110a01f44ba800f003a267c0e281c3018a0f5c33a89dd06ba252c3e2894286bb0d7451a89fd8f8a28e21aec1d713fa0284271835d1add27f64e187c5139527763d4899a877701f43d483bb12eb0cdc03e834f0779221603e834f236d1ec619881fc8777284c50887c5142d093e5098a0b0fbe283203ec00f03b6005c0ee801d00fa0e0c4ba8365004e011c33a87bd019901f6127807d03b6005c0ee83bb0f61093e4ac807d049e22124b1c705150d25264a48abb0cfe2a324a4c6830cfa2a0a442c1db002e07743d8c36502f2258c023424f87020df403e888512c6093c0fe865d12911dd6522867d1481093e2ec85eb03ae1cbc127867503ae3cac3d887751585093e74f824f1e75258e007801d0232031203ec9dd0bb207640ed85eb03ba075c1b283bd066e08b4198807d12c637e24a0c941158628dc3838a9a928327f45178703146922160138feb110a25024fec7050e162a624a0c37d077625044cd89fd13ff27bc4c249fd838a248a4f7c7db0f922b224a0c99b03fa19742b089850fbe2632442c0271fd6250444289dd8776417a442c3bb0bce1764354800f0202005c44281fc92830e04007801d020203141be85d90bd63a6c1dd8f6313121cbc4a087751f2d273e0ed81dd06fe42ac8518364939328cc55b8705157527065558a310e0a2aba4ddc6a5071a42aa4dbc3ad07063faa4d9c95f026e253a4d5c5e70bb2076c0eb82530d4e09b2024c37f001e076c0eb801d009242aa0b6c1d9002e00840ee8169223a05b24d2c6a72155251e0ec81dd213d19662c890f48ac3158432c89468ac315844cd4947928e0cdc4b5499f801e00840e18146928f251c4c449978e8e0be24c8c199038d26260ec800f002e075c83581fc93030a747fc4947838a251a4bfc58b09f525c62c585330b89251e2b0881f933625ac32cc7cb134115860ec8017004207742c7883b0a1a14b440f856112be260424f81c10376253c0b489550e423ad437f89650f760cbc4a34561907614dc00780170116207c2f0852d07de14cc010814d12be25c44a68137129e14dc00780170116163c2f081d903ae0e3c30881970ac21e5432c494d929a25fc77b840b1dd925fe1fc83ff1ddd25367218e4107e6391240fc83b0a6625ea2b0c00f003a02cc77f80c889af158426b4617801e0074062828704a50fd632e81fc87930c5c515826f07060bb2137c97904de257a175c7f30bf10afe4d087cb133509be4d082bf12d60e544a7837304de1f2c4cd83d5103e25ea15fc94f06e60a741378021001e25e40a38017077a0e4c1d683ab02ce268415f82eb133631944bd81371dc10bae3e481c513090afe4aa85ad12ba076449191bd0242375c06c88311d823ac448e827305e61f0a137c021001e25e40a3826f002e0afc0b382ed075a3fac30b898907ea25fc175894d0791))) (q (q (ReplayFast.packedGroup 6 0x12203ec1db03ae439c03e430b926a0c2c531452386d2148a16bc5e70bc217642f582d714aa2acc3ea8aa892df293c54187e7150d24fe0538db90edd20fe2f385e1107d24de2d7852d07bd0a3e1478a5914c61f6452e40ff81fe30e22afc55d0abe3faa1fac3f513de267a49ac30b14ba1f1453343d78b1624d2127c93f01920f5a0c7c937049e295207fc18f01fe299a4b2c1ed1019258e25085290b6a0fa401b495f8b1643d24aec20501f60a4a13ec38300ad03de37386670dd103c607b80f1004a058413e49598cba00fe118803f04550aae3a882ab061d12f62c18137097925562ca871d056a1a4c34387bb0f320d24323906708710a06251828092a715641f28f031f962374281494fa05a43d24a4c5b3038d251e1c7915a926b14c42e2475d82fa02a442c45638fae1f245ee42618ac61d72000c00104c10bce1cf82f28f0304dc3c042d188120b42182c351060924be068810292470ebc4f548fd8b1627721a7c6df199d084e1bf9192816b162c05a41f9869e084a0c5c377031507560ea81f890f71ea4799419b90f6066a47bc39d1b9d175e2da85d691c716a481e46158b9a1852440c60118d10b3e0bc82ce90cf0de4433485f875234c242ac4a10a4e2202154c7a9055120062da915e84db0e3413647b18f52479205bc38b016d02162f385d903b6075c132808521551dd63ba87b114c61f643ef8a5d0e6a29523d8c28f0fc21fac19a8561155d1dd62f385e10bb217ac55d8a590fc60a3c5548735866a158236cd1211e8e1cda0fec5e10bb207f482f80890cc515964e7807c8a470e64471885c884f1bfc49943d78fd61f9c49e8593128509b634d90aa839b0e3439a40cda2060622064c0cd02021ea4064838d04da3fac4e781cc84db03241c680cd03ae09b429183b920e215944dd8081084e026c36c898d0fa60f5c4fc46d9875628a43e98a2284db03241c680cd0202076c0eb86d90d3609b487786168ebb15a423585008db30b5c04046c38fca1f3c55f42d785ae299c3e98a588d7f169c40046a986e60792066c0cd0d511a161f286848d531aa40e1896a8d53033408086170aca25aa066c59301991a262478f2d1d1519be4df87e71385164e86f85608acb076c0eb838304ca01f2291c17b0f5226da213c48d092e2a0a1ebc891079303646ed42db83ba075c1c282da8777470443e4391893e1c82192c327125d09360ba887510ee206440a824d23e10c2e1858acd0fba2b22185c7d10f962b0a179c15511f90bb640e876e835b16643374011835a004406642e18a4a25fa0b8c2751ea9004603e896b00220cd42b089850fae2682064c07d019225aa07fc7c914c50326080801101fe01f419a856103a2003c00e817105c20e3c2ce819701923bfc04082d78fd61f5c55f418f8fc61f5c56641718202004407f807d066a15840e8818f11ee0b5c0b882e085af004407f83350ac20b5c170c95315661f8c56642d78202004407f807d066a15848cb42b98142060a147c28f15861f9c55d428f8fba1f8455b40178bc217640ec800f002e075c045826f8cc608b2127c93515561f7455741ad80fa25aa0b6c9b312f505262ce83248023004407fc07d01c325ac066c9930fa22682008c98903fa417c32e8661019a046408b81010bce17842ec81d903b600447a98e931ebe3b0c04680e11eca03fc35486ab0b321eec1a3828f0d9d03fe0eb8f631e561b64506401183fa417c32e8661019a045c03e85e70bb207640ee80110d521aac30885990f7622341a3856105da0c2c0e591e30eae34240d68736802307f482f865d0cc2033408c807d03b2003c00b802103ae007407f878b12b2093c176801105c20bec0a4852908c605b4744894905e63c2c2138f9909ca28fa127c1fd0f16417c08b865d0bce17840ec89470622424c41f40ff83fa417c32e8661019a045c08c807d12b21e740fe86610cba179c2f081db03ba075c23180ff12920bec41d87b90c220bb40e582fd1c7e342441f40ff9f2e3cdc7b88f831f16101c35f40cd8232179c2ec81d70f221e1406680ff12f21c7c16b86a908c6093c4ac89491dca3cdc7b88f831f16101c291424f83ae3d847958f5d1ebe101c50140ff802e011c03e85e70bc207640ee81d70ac2072c8a986cf01fe1ea412783470f6a0c3413782ed1e560ae45c742ed85da259215cc7c11ecd09be010800f028e075c7b282b90791093e2f385e122a61b3c010800f028e076c0ee81d706ca0ec41378a2b1436290452386b7057103fe2f3807d0bb21aa41c8824f002e011c0ed81dd03ae3cac1eb82ed06ca0ec44b240cd8232076400b802103ba07040d980cd068e0c340b382f312c9033607f8171019a093a0b8c00f00421592066c07d0bce17643548463019903fe03e85e70bb21c7c3548463049e03360668a5514c61f7c52c40cd9292033455d87e3154d03367b88f831f161fac3f084071a1d01f603e8347075203340b880ff06661d040df826e81ff2684066833101fd0bce1dd82f30d123c1a179c2f30d863d4a1ddcf670d863c3a07fc0cd001e005c3d8905f077603fc32f808b038a0fd43e787c5155d0fd656189ef155503fe03e80cd0bb2417c3d883ab075a179c2f08017003a1b3c3318089084203fc23e43bba0be03343d881d700fa0d1c0ee82db05ba17841d583ad0bce003c00b8021003a1cac0a481bf01fe) (ReplayFast.packedGroup 6 0x177c4e68219159d177e21f8565077e0f141e187a512a205d405184531132228c43788270b5a0b9c4fb4219877e0f0c10c45658aca271c2c38a8e8adf1d344bb44e98b5613a206ac0d512ee177c898856f1339179634c8b2e8bbf17944c745d78b62110407e87690e6e1b34737874c890325f4288898285db1c7459240d585da177c1da8531036e06ec06a8a790bda163c3e58a7481ab249406a895085db268c17685df0cb10bb6240810112ae16b42eb81750f4a179417687cb1339179e24489288bbf177c4d145e189c23a3206ac48901a9177e30687cb0fa217842f386150a5a185c2ef81bb0bf5185e3d283c5078605d42c3876f124a20740dd886f0b52279a30ac5e5133a24944c780b3037627422f3c60d0bce14c424489728bcf03542f345e18a6227cc53881bb128a122406a85e08c1b1e942d687d10f9618344be8533132918360bb850d0bca0efc1e283c30afe21bc40e88ad09721bfc4c7899d016618444ad876f12a117fe032808a8033114400c84b88bf707044d445e58faa268a298c5e5133a14c441d45f78b1e17122f6c9490b8914c62988537132a1f444d145eb8e0e1c822efc5df1259179e4ab81b712a117962b785308bc306dc4e245df836e24a2298c53112d915862c483bf078a12e438189948a6306f4298895681ab0efc1e18e8b0b0e0352298c5310b1e15822ecceff071e071a176c3c50786175c4c78587016621bc176895a8baf25440e089248b9b230c22945a182ee0f141e185551066068a2c9c7390dfe186a082c177078a0f0c2aa8833104e069408281888acb16242c289b48a6326744d1853121ea16b43d18177078a0f0c2ba858d0b2215544bb8951104e45dc49281c50ac915be3e589a28acb1f2c4b645618a6243d2274c15509d222fc419885c8a6305dc28685370a5614c44c1899512fa16ac2b0899d0b0215922b0c5ab02ee0f141e0856f09ce22e42b0857f0b0625dc4a8838f13461f3477f898e8adf1cf44d145678e06160425c4565877e0f141e187a30e064144462456187860f1447d899d0b1e22bc1df84b90dfe1c1c3b989608a8b16dc84b44bf897e1514261455f83da195411941098212157c3f187e90fae354a2afc1090abe340c3e78d068abf1f243ed8d0485d70e6c3d2823706d60baa29fc59700fa136a27dc52d09f50f2605183c91bad14260708dfe89ef0dfc8ef44e187860f1443644dd8d1a009226cc31d06362eaa268cbb906322f6a259c06b1fbd12666408cb71a5e1c2c6a344918b0e23e222dc33318ca052a227c5b1221110e608b847c858b2eb45a4813717c5079e162904703cd09f630386690049003e007827c81e3003c0784423801e2552210c00f0eb90fd6007862087e3003c32143d3801e19ca19ec00f10890276007809c8617003c25942db801e185216bc00f119d0afe007860c851f003c2ff426d801e17ea129c00f0bed093e00783d282c3003c0b041fd801e0cf20eec00f0bd9015e007805683b7003c2f241d9801e177a0ebc00f0bad063e00785cc82db003c2d040f5801e03d20a8c00f0add051e007887a827b003c22740ff801e159a070c00f0a7d037e0078508819b003c27b40c9801e138205bc00f09b902a60078498810b003c248407d801e04f2024c00f01510106007845a8053003c0a84025801e10e2010c00f0049007602c90c8802f434c3dd4011893e243a007c011001e0fd4070801183b600440108017003a075c132838d103d008600b801d001e07640eb8119045a197416b401d83b2075c03e8337023208a200bc017001e1d040e84017801e00440ed81d7016e005c3a0801d019224f44a587d712610076008800f03b6075c05b80170e8203fa00bc017001e00740da818e803b075c0ed8011016e003c1fa81ce802f075c0ed8011016e1b0c007c01103b6075c00780c904da0e341328017003a0704127401d8022003c4dd81d703b60e3413282530b2609b40fe90ab0cea009c0ee87b1002e0c5c1c9809b12d625bc337858706da033200bc1c3038a185a007c011001e005c0e18048802f005c2b0830a802f003c00881d903b6075c6ec8fcf0d3a005c198830a802f076c0088fe703b2075c00e822905b6046486b400f8082004412585e10bb2076400780210bd6075c1478421002e08a4116866307e200a4397814702da0dfc0e283b9135615942af843f01bd00a60ec81d7002e08a400882bf06620e140428774802f00441478421057e00a408c801706621dd2210c5e70bb20e2c06189a4802f17642f580410e5e0a3c08c801707e200a4008824b001e008400e80c7057e051c21f858d0eea0ee42b280df8ad6136c06f428f8022076c03e8fe702d900a602085e10bb207640eb822b0cc6108c210802900fa0a3a014c0410bc217640ec81d70456198c1f881fd0022179c0ed802909b2094c35384d089b317642f5872f0022092c0078021087e030c26c80de805301042f085d903fa179c2f582bf0eea06f467c8029107d010600885e70bb2076c01081dd03ae158439a87f71f9e0b6c7f3872500821a9a127c24f12610fd6008837f215619d4013807d03b2076c0ee81d7110a0fd408c87b1077208a2442c6c307eb0fd444246c3819209b449e86c312851dd649880c9051e1dd44c4416d8ac20a3a06fc5d90bd61cbc0078021028e075c0b689411db2037c77a4049838a)) (q (ReplayFast.packedGroup 6 0x2316607831f1765230e1c683d4917f30345ea87d51825142634d877919661c3c28448bb9172302a0ecc4352086076245ccbd50fae304a459c5790a360f342df88df08a922b64258369072e08dc6508c9c913302f4010467986da0da461a41e38cf2078c12a48978d421a3c01246178c2e1fac3eb8d3a818303042b0488586e6062243dc48f0c7518861cd862090db001c3f7486799ea45da422c845014a028c615484598f6028462340c5818a403a41fc6751d0d20ee364821e8bc317846084403866207a420147758d921dd437345e18bc21f2c609480f8cba1e6a0eac7ab2061006600c81d48feb00643fa47ef8032231a39ac01911b1173e00c85ce800f006400345fb80321fba2f0c5e1101e20ec2fd87bf0e6920ee4078bd50bc22b9c5f985fb182620ec3e28c0e9077070c5a78c13037a2dac8bb83a70b5a20747e981a50d92034423e8b07103f01c4149480f97aa17842fd8b9d15ce203c0de8b6b01b2070c5a78c130f1220ac40a887d0e562e12407cae7173a070c5a78bf3101e45dc40e8fd3137a304a2fdc5fb1825203e0de8b6a8fef028c31d47bf8d921d34817844e8f6344540b447358b621cd23bac213043a0f623aec53722e91d061bf886a8b03160438585348e6b1b248af872f8dce12cc227472b8b1a1a747434723891239fa361c23710cd1a9e3898723031d19ce7e482e68cdf376c3c446598a6e253a321c32f11b5190629b90f48c770364086880f10223f4c44d90591bad18861cb8c9a8c371f5c6a0461799e61f4c678461598221f2460945e18bc2304a306c6c907b117ee3e38c0c8bdb07a47f3818d0805178660587c9182117362ce873a859319d449f40d58dfe19d416480d52265168632e90df04060cbc11581f712b222ac34981f485bb0e0c17d871f0cea0b740ef82588ac3166435291108a3314cc1ef43c585a6196c37488a90dce18ac07f43c38a66257a00cc0190a32268c3e78994877f0e0c15f4019803214644d187c9133900661df88271346006428c857d02ea0f141e187a50b4a15521dfc56118ca25f44d185190fa6263c00c85190afa0f0c1e285a502ea1e944378899111615841df8af50b4216f44bb84510cea0bec4b045a195ea006428c857d07860f142d281750f4a21bc45683bf09721bfc3bc897700321dbc4ad456f84a61e6c32991cb0049108e15a852908461a4c34385658ea61d3c0124161848a0582298c6692009145e14e831b1ab5140e35087be89c30f9421a90f281ab026c09681488033006406a8986878316dc06681b08553196c3cf81fd207103564a880d507820aa44d1899d071e16742708957036a14c2270c97d0a3625cc2bb85650b4a1e942868177074e1684270815310561e242da83e501a2140c28b8eb88acb15944be425b84b620d22b3c65b0849145e1f88506883702bc05f802085530aa41e0913913390aa61e089a305521f3c56242a981aa145c4d185670b4a1e941df83c507860aa454485790fae16f48778a5f0cea06d422889f3083622622b3c7cf1345145e4ca851713051596287898281ab268c28c87c901a9086657a81ce81ab268c28c89510ac226740da856501aa279463287cf13e503561da85a5077e0f142bb86110dfe12e445788d30b7e086424680d48acb159457a87d3131d15964bb81770b4a1e941df83c5078615e443787cf115a234430885bf0dfe123425c81bf127231944a240b9817247422b0c9a30a3214c63eb896c828b12842cb872b028a136a292c7590081146600c898688e711cc28544818b3a45ca20dc17710dd0f063e489a2843327844ec81bf15ea24b424b89ec820b1e543dd40d5836a06fc49640198b9a070c00c810512a1006606a84af003214c42408972820b268c06a858302ea08642e68019077e0f141e187a50aaa21bc41388ad111612ec25c812d0dfe260c4b086410209086600c82190b5a16ac55142198b9a06f400c89e70b5227ea082c7a502ea04143a3896681ab03544d14105878a0f042f040d581aa25b430685cd043226544be8c650a6606040de81c5020a1d342b241058ade05d43d283c5078604142d48555104e26748bb89248433173410c89770f8a1f344ce8af5131d08660ba85870a4a086420d81750b0e06f429242198a62086428c89728a4b006406a85311496294c28c82188837071408242198f4a0f141e083c30b521cf445d41058f4a00642988a6d13ce086449d4019803224940e285cc8033106c4bb81050a4a25f42fd85cd020a14b428680190afe185445981c30ace15842f64567938e159c4e246158bf617341df83c3113e114c051860d8386254200cc57f0b9a041428683bf078a0f0c30c804d0cea1bfc00c45fb8a6225cc20d848912ed106e0828525083625f22f3c69d0da5106e082852d083626543e289a28837041429689950bce17b44ce88b3112e1734082850d0a622bd41df83c112e6263c24a841a8bdb160c2e681050a1a0efc1e284b90dfe01344ce45e78bce25422b3c3bf078a159a2f3c1c30b99106e31d841a8bbf438c87681488b9b03544b6410581aa04144b64219891216b42c385cc820b15bc2d78531038608642e281c50aea163c0de85df124a12244ed8a7514f234642d683a706f604122efc5e71361086610c81c5124908662b785af037a08622e6c3bf078a0f0c0ba80a30b99086621f85f70aca) (q (ReplayFast.packedGroup 6 0x16741e986110e1e1a448778cb31e92319479a81b506fe26343ca879104260ef41a9868f0b3a1ea40bc83070ad232d46668b1f12d915a62da912107d2075c2b49185133e142a4c6c14d00c616741e98691066e3322481c57b0af22fea031c14d1272157c031833310fe0d4c2f6455f8b6a14bc32d83e50dce1ba448186c501fd018e49c814d036a0dfc4d49193077a0d4c1ab806302f21284294859712c61cc421d84d384a6134a031cff11a3a1974183855f0116018c4c689aa8abf19742af89ab8b9614344d289a309262544414c5a7105222422e5c8a90b9526a619b814c934f2f2c3e48bcc934b2e9c3e48ba493472fbc3e48bec8c1714bc19b8c7f1c4e198485a860b0ac9268633686ce8ef716d40eb8261128e1dec23d46fb8ad61bec1b2499fa09608c24cec0bd0016040a4cdc6fb0a0214141f59024931b19548ed414d931a053434d90ef10c9152e66a899b0f9e31046778ca919ba1c842a589049337329c61f8ceb1a0a33642d28904931b26344cac5bb021126360a686e3131924162be851b120926364c6898e932733943e48ce6931f158c5ef440d8832103472c498d829a1b8c49ec7e311871f5c613414d829a230c58987d31631230e3f587d7166910b6461842c829b0534143842d029a0a1c461c7eb0c631f5c3f18d50829b18c41c58631029a230c21646318fd21fac3eb8d4f0fc61f5c3f5814d118635420a6c98d071605344c685bb233210b621687c90fa633fa216cd010fbe341a0a6c1ff131a1a8c432814d07170e2c3e787d319f90e2e68087e51a09053687c85b51a021f7c683859d0d220f4c1f4814d085a02f428585690952054423d414d9a021f7c683859d07a60fa4308838b032e23640a6852f0f2243b42028cdc829b34043ef8d070b3a0f4c677893d029a18c24c6c7d70fd63082067c71f019e1b5a4c4c6e70dca191c07f40cfa39a033a441c5591105261e2da82db130b063c1f49108930700ec836497f912e0bea298c96305b5051e298814692fb15f42bb8c3a92c30e342ac84a70f76258480246058c0a198a4bdc69b056925de29785668dc71a6c65987790e1e0b6c0c786470dc5159e1f2856682c7058c4bb497988d613ca4bbc1510161251e0be908c8a070e3438d85028c9b123424b8bf6816319340588020805b00b4572477b87d622622e9c68f0ba6251a268c77b09a22efa3bdc4d10ef525d60f48fce8ef72f2418f8ba88d47125c2468ce08d2316743a983d28a8f15643bd44d98a8e2b92268c4d909a1195e3518691004919364bb80208a8f14745764405a2760b442028f9e89070e94646409982c6033423b8098885b02b44ba442b979a0c645de43c78926123468641ab8ab212a42a3414d8352053405e81ab02be05942db838b02f20f941e38903055e378c216842b032e120c2ac855d006e4112215c03d085510b6326865700490f1e2db83e512a60f1c216463187d21d4c2834545991e151431882be92ef11dc742414d82c6057c23b814c890716dc1c58483221e10f40cb8975817a03320a6c15f071603340a680ad032e156c04c4973817a25be01e814887db0fb4106863692db053401080ad029125ae25386fc860f0e2c18349679d7247a249ecce7127a33720b7c4a702dd2266056889892c31a84399495f984a147460449558aee25520f9c0ff05b6194c0f9495b8f9e308a4abc23f04c925562bc8d1e92a32dd43e48b729297252459c87db167525263e487cf166d25164a28c710fb631ca4a2c7c90f9e31ba4a1cb2709162cc24a0c47706c924f628d9164927724ec59d87df166924ee3e487d3166524e649a8c210fbe309a49ac7c90fa6307a498c8df0bc218842dd8201118b23140e4492d831e45f2462c3ad051522fe19891ae8403188410081c31259080645f85e10c423d242ce9123040205240bf88c4840322fc2f086210c22167439d8201118b0e0c8f088c4925b302c46fc8df181d243e1dc83311d65237e3e78c1291b30054004814c918b0e0c8ec82e3866e197417182d8917f188457381c3010222ee60687d3182521164228d390fa634fa422c7e50f9e34ea310c5e11176163c45f907711b218840e34679826e1c8a310c8bb117e17842d8858f0b8a02cc46c8bd511be24c44968679200a0d1c1a5862101fa1b2449c890e8c4324b44628621170a12d462787d118a119e62f088bb117e2b9c05988d90b62163c2e28bd511be24c433a867911fa2314422893501fa1b2423e80710fe119e64628679108a14f449c8b85126a32bc68d8d21067e311a49cc0fd0d9240bc23e49358cf218845c283b7096a21dc618884b226524c645d88bf11b217845ea88df0b62163c2e28389119a1eec802853d0e521c5c05b818f0c931924373492d9a461f4469048df8bc216c42c785c50166437c1e1853711be22ac494c71b0e1e1e440c786e091bf2b9c5f988450196178433a869315ce2e140a585e111be1c3c3c88925831e1b9a46fc7bb068e0d2c46f80fd0d92243e8f6829891bf237c4878489188624fc64a490f9d523a8c25b8e7e91bf313449f8c9891b32f5446c8c130fa2303a46cc5e1117e44e406488bb0c22163c57390f50c821b143c38c1317e62ffc5f288cf8912231e1e68fad0f823ea2147c717010a063c8bc916f07ce426c02f8479029210f414745f98d1a037a19fc31f088e356c40a833f0bf1) (ReplayFast.packedGroup 6 0x2b4131825f08fa0fac809802104520ee47ab400180c605341bf91d90b7600140e4844d13621ea48778611011e019c0058cb5199a16d475682c30772243c000825f00d1023e2dd803d000a072404c8973011d02662dd8063029a00f41bf91d9000a072408189b121de1a84131847d07d2404c137408fa32a022a030c0d3135500160a681b50b760dfc45f91d9011e06a44da83ad077a16dc01e8063219a018439d877922fa1db42ac8005234e1412047c9b5029a018c01e837f075a0ef42db81b10dce1b9423e865f0d3613e4249824080d3099423b806b00d2453c1168625135e198a036c7d30f9e307202ac6670c46023a027c2cf128900f6226803d08de11d42da80d10d66018c0a6837f0b764764036805f0132021c02786c50cbe1ba434d80ff0f56129c2b980bd196a059c02a88550a16088439c83bd128a0e4c2d38507034a1234418891d0f8634b43ed8d2a817b16d40da859f12a5015681f907904c9013e02f837f23b211bc23a85b51fa223cc02783bd235e01541a98357075a17b42a7850b20f206aa027c37f23b23f44479846f08ea16d41108331017a064c02786cf0e6245044b0861107f502f602f837f21fa06d44c14099807a01b402f814d06fe018c666808b075a00ec0f583bd04d2026434d8060813316ec03185b5007a11d40a6837f00da33340da8569229e18ac02f808b03d6064c367406d807a05341bf91d908e2113423780630b7602641de91af04620d4c1ab85ed0a9e188c036865f0d9e174c49c406d91ba11d40368541094e47a204cc03d029a0dfc23a80990852188c11181930cbe1b3a04cc03d029a0dfc8ec84750b6a018c2dd8099017a19540c788dd229e1bc43bc8060817b0264311814d06fe018c33186010c0602f204cc03d029a0dfc8ec8471089a11d42da80630b7608b40f680990dd2063c1dc88dd00021be48a740998b763f44036c4750b6a23cc46e914e80c3065c3ed87cf184d00f62dd814d06fe01848d785b5089a018c125806d007a197c36f8223044e07241dc849303623cc404c8fcb224608947bf8541095e3dac72884c6813311ac27c8f7f044a1cc403ac95f0f9e23bc5f5403d829a0dfc8ec8061007a01b449386e900ea02620c9c2431af501b601e814d00c216ec1bf91af00da188c11190870c46064c13340bd8f7226c2036c075124e0dfc8ec806d0133098c4d44075924e16d461b803b087a1cb4045406d9a4e249c1bf88bf23b246bc22681f900da07241dc8fd10d220abc0218de3230a08b2036c03b133d00f6030814d0b7601d403686df007901b61bf826b04d20d4c0f58098807b01d40a6837f0b7601848d785b500c6092c37481030d3607241dc8221017a06c42498f3104ba3f2c01e8f7f00da150201ec50d007a035a12ec4f904833dfc112c9a30a42065e61187c9201501d62dd814d06fe01848d780750c46088c132819384861b3a05ec37f0442021c1328353013302640e44075829a01842dd837f117e46bc031824b020607241dc8221013209a404388e71e6226c43508fd107ea3f2c3dd873300db12bc4db406180ea1b140a685cd089a018c030806d0cbe195436f82db0926129c0fc81b5128a16d40c9818d0ae611ac25380bd0de2136c28340bd860e1402036c07500c201b413186e880db05340da80750b9a018c030837f23b21b142da844d23660cc437480ff04be1eac253806d032e129c05e8225002a0ab404586b10a4e1a12112c5b5113244341f5850a80db46cc198822d202640a41dc801500da13520cbc6f9107101860a68075089a018c03086df020608941344061836a17344a2837f23b21b1437480ff048209743bd911f020616d42838597032e01f403083078a1a0b3e48183068483040c191837f04ca08ac1ac8331059e1bc4120877b891a14fe5fd8bfd0f8a2fe2120c2650482092c798853f0a0f347406b830790522692167c7ab12d61ac42cb854f032e133c13040d792be034e3e4895a80eb01d431186cf0cce26ca03acfd120fe0534031837f23b223cc069893906fe47640da85b50f521844877859d04c601d41fa822b045a0cc4399877b214a149c8b5850a81a716d40818fd106fe4764479907f036a0c8c069861121de05241fa80d703d21ccc267850681af0524308826504560d4c16788d70a0d034e83f837f009e0c1c135822123e5001e06b80d3000d14fe25784a10a7e0fac4dbcf811ed634947bb49b580c60f061e087e50f9e30824d9d0ef1271141e2838501212212840d549b193621f943ed8c1e9363308c3ef8c1c889b009c22688438cea210a398c7a90b2a1cc21e0cc250fa6307204cceb702be0f0421e8098935f1804893412b86b204ac23b459f8a4e167a4d5cc270fb63092161c9ab0586453a302cff1039113561b28c290a150b0e16182310c4a181201ec4a1007a0184045403d807a1352030c06100ca425a4d5d0131355129620e841f094926b61f28fca9357181431382308c0b08c43028228935308b48fe9028930708844c18268933f08848364493891a124c1e387cf1a15094e1bf85e880c705341bf89a900c500de25086e704a618b401b42538dd203dc0ee82530f31018e2dd8063235d26363d5865703f125b62ac8557006d25062b282530f391a461bf83ad1d6e057c15789408ad306a40e443079e7a09a2031c14d00c61a4463f814d00c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c476243fb8cf619fc5c643ed8e3e0ccc3ce43d181921d4c32382d907da177a1e7cbef0a3630221e3c5bb23e90ee62da88d3102a23447e98b7518122d642d383a30ede222c0d18b8f177a054c5f0888d12fe15641c9c3e90ea6142a19ec4850916344a192cbef079a3022177c2ef068900ce245848d15d5000e0198003060f1f5c5fe42e5878e2c8a165c17d059509962d18264800710fc00142cf8a52159a0a1cfd102850b0e0bc854e85031eac140400182020002157c00512610a0e1d7832484df04042264269866e0cc4358424d86ee09320cdc36b033509962bb886884c3032419e424b86ee221a124c57d0b7d03e638a872701f1000e001848500661f5c5f7824912ee00cc00187d709163082124c1ab0065018e71180630c561a12112c39707360e6462f4097812e09220cbc3970736325a019c0331326000c0cb8033090a336c3e48cdc832f065c2978567006610b20cbc033132901661d3824a8067065c02c82250efe064c0194225832e16ec0e78003090a0164130822519ba064c3e78cd8844b0984112820484c3065c3bf424b87ca16d47e98917034a068c06881531c46429435990b90a1508564d68214832f2f440018059090a12340cb424182ea0902121c389010a1eea0cbcb9517be2b7c5e787a5074a03b40d983e1135a2d1c5df81750eee2df411b876f06ee207440c87cf053a2f6c4468baa80b3016400181970d4616ec242848b19ae2c4c1c581cb044b14bc1f28611084a2cb43c281170d09075e17d888d12da421c7ea41978d4601642db84850916335c6808b1301da0f940318e2308f618ac130852f0f9e33f2001c1d70fae2e9c00181d70fae1f8c61387d716ea1f5c0d587eb1842108c4aa83971812034c286851b0ace2fba069c4231812169c2df88d111a63f4c40a81a501a2065c5de888b01a62d620ebc00303ad034e30880c90d8a034a10ac5b507ca388c85283f10a15075e4c7820517be1f4c5ec877f0327032436291be829b0f441e7886c81f3063c0eb40f39e6a072a001c003127a03ca028c0510b7d03ce4c7800381e6000c3eb8ba6800703cc0cc87d70fd203e40a6819305ca05943ab80028327064c578414d8fd61f5c07681b307c205346108197085607561cb8b5917fa12d45c7414d8dc6308207cc1ab01e5000e26f8f091f121d24480881b000503ce5ca87a90b6e05ec0a68215044a0e3c87786110c0e090c343824b076205941f080f301f2232413481d51e3e063c05b856507d2191c10586368497064c56f4243844a43bc3088607071e16740a687a90b6e05ec1c586ab2272223421d86670cd620d42b981a9035e1bec3ab88051f1a3f1c2778f7e844b219410ac14d01da06cc1f08205042a108c0cb8bd117be2df45a38bbf17a62eac3d283a5046e053a10ac0590496090c2758bd8840b08545ef414d829a0e3411280ed07c209bc371805904ca08145ef426f87161a6c3bc87770dca26b437f85950d8a1b04042854a84d316743d484a100fa01a423985250901099665e87d31981098e5bb876f1681097e12b825d9ffe16fa125cc3d0fa63102121cc770fa631e2120c373053a3512112c1b30299081607687a5073a1f4c2b18bd903660f543718b4717a62df411b814f1756065e17d8be1111a1a4c0c79112829f0ddc0ba829d029d064e0cb8193040a08563e78bda840b065c5ef41eb8af22044409889b11aa115c2a685be8327065c0f58bdf0f4a1f2424185bb17ba1d840c941eb800a2df20c9cbd1177e2e545a38579014a08dc7a490ef175619d40c94197832e06ae3f487d71849065e00287d70fc6309c2dd8bfd171e02946488ba703a23d24877842b0cea17d20c9c29d06e2154a02ccce10fa6339a01dc03b0bfd011602c8644808707d40228043029100ee01d896e82cf16d43989080828741fc1fa40d38e1e1c6c0eb409984561324118408b804e210c42c40678b6a404c04591e8800b034c0a6806701321db4002894a81a716ec04c80ff01a6072207fc9630a5212840bc859700d2134a069c14d00ce001404c876d12960dfc1d691de8133034c04c40d795e21f3c57640d3829a02f62dd800a813316ec04c81c9000a019c0a685cd015b2bbc3e48af0813300142dd814d00ce06d40a5809909b200b44a5869b050615047714099829a0dfc033886b075a0ef418b81b5000a1b8c04c87c915dd026659d8b0b16562c244c08afe809f250c3e7804e811f023c3f287d31671023e59a87cf1661022e80988e880d31eb48dd400b86fe002c45f4067800a00f2031c3e51d760f942da8e23135a42944d0404f966a122c594403d95d61f4c5784005829a0dfc0008213075616ec4da800503921834200823f042a08144ab880d11323d5c07f4005800242644da400180c600041438060800316ec00281c9029a0dfc000800b866247cc2f64001807a00048668001029a0dfc8ec85bb000a072422680630016019c2da885512721ea42ce861112c2469c239400b800200f47114001800a002c0a6837f23b2019c031803d0b76072400085cd09261b9c372864b01fe1eac253806908da47a4286804e80d311342a780d7009d002e002814d007a018c2dd81c9000217344a2837f23b2124c005916b00d20fac04581430a0d002e005800080d30c1c4b3400b829a00f42dd800503920dfc8ec86e70dca2674081864b01fe) (ReplayFast.packedGroup 6 0x1ba2024cdd3059a19d4350802711962a0402480e7125509fe07786c91c45075e1d5823f225d05c63d485b502ce410c2b98243031e0fa475c4003a0020922000c001173200040018097974e1f4c5d0400380022e9c001817103ae319400085bb0b4a025c002827f15b22ddc5cd80a5118a43bc06486750ea622cc63f8b9684ff121424689771609025e2d2800302e2075c0a28c65000225dc0df8b9716822e4404b8b9a83af00044d241a386660f120b8c00100a32e8c3e78ba6800300042bb8579000601440b88c6517e105c6000857902e21f3c5fe41718af22fe2028c903000300040288bfc80c732143f28c8880a3018c0288001000605c40d186bf202205c411b83830b7606041258675224616542f4876f102a234c411889f091a437406880a512be16fc2a68453135a0c920d1c00100a22bc20b8c005171d018e0008bfd00a20014000800300c625446138b8f0d060de411b82c31ff5018e028800500022e3c35f8af080a30bc4000800300a2018a069c88d0aae15641998be10e3e31941c1897f10fe1d4c1a8879b019e189c285406383722dd2028c00300a2068c069800100c63d240b88b591e92169c0cc8c6503ae0ee42df41d797c2143461083ed09d61d4c4bf8b8e82e30cf429783e503ad018e0d180d300a2000400181710746169c6328c2118122ef4245890511162fbc40e852f1fa60c0c03141a38782034e0018051037200040d1897716ea31941e783a301a612145f741a3800606e400081a316e90856177827e8347000c028838300020e8c0d1821505a62e3a10ac5cd078e2d620d1c5a7103a20547e988d3034a068c0688153042a2fbc8cf84850b7d0f1e2d383830eda1de434d895f0dfe0f1c5de83d1a3061c5c1c943c79812222c09b881d10423f4c45881a5034612fc0688153042a0c921c9c18f0dc9014602882f180022ff2028c05112710b0e3b780a7235907ce1bc86830f461dbc053881d1046138c40c884d1e9d0146001805103722542028c00300c21d9c00081770b4e0e8c61387a303e62e3c4bb82370d060de45f7848505862f3417881bf16b21dbc053881d104620542718819109a227c46986ed04b2014422a42f1846e0a741a28fcd05a71dbc0b842c387521d5c196886b037e0d245ac830f0ede054c57c41f38006000401b87410b4e06645de855f00462fbc6048485120a05c60df8b5882af14bc169406d86f62bec173812d01360b7c0ab826a80031f4c0008bf705860004001806d02e2051417881f3072606d45b3439380060004161806d02e205141788393046e0e943d28ae317822ebc5a5829d06e20b3a1c9c005170107ce0028b8102ee2b8c5e08baf03e626f2178c00300da31b40b842d98f922fea167c175104a44f2161c0010fa62fdc00083a50f4a000c03681b902e2319463681450dc62e045b38bf117822ebc11b817706e20a7440c881d111610920f9c069105505c600081258f9e2fe2036c7c917f600060018001126a04941d6828b00d904960008125000a1f4c5758b6f0d7e2e22092c0010b4a1f4c001812502e231940f9852f037206fc1f281d718062dbc5a98bb700b2207444541f3800604940b88c6500020e942d287d3078e16d40dc81bf18062fa45b78b53090a0e1c2df890502a6234c5db881517c222343b7855917120e4c4bf4171800224d2092c06d0003000c000812502e200140f990ef0c223d2406486870d26010c323833710be07dc30583d106460b62120c7c9171907ce0b88003024a06d43e48005171a2bbc35f895082e3000c0df812580060004092865d066e1ba437380f70d2615940c7870f0f35051638f8be105f60ccc05b865d0ea61e6a092c001074a16943e487a5000604940dc8005028a25dc0b88b57171a301c4d1876f0a3646320b8c485091a2c820a2c1b9000a0eb4250852922ae21fc5dd8b57171a2bbc5e582410d51049600085a50f92000c5ab8125180e05145c689770ede268c40a84850a36430a0a2c7c9180e169401b855f1776025c4d141258f9225441678125090a268a092c529094205d41d285a50f4a04940118bcb00ce2e3483a82370ede20747e9891710321e248e380d105e205c43e141258a521d5c196865d0f3d025e2428904806f2f844c486c503e5008e2da8529006d00060018001036a00043e7800309be008c2e681bf012e2bb45b8848d0d7e10044144097a1de19d42e687a9028a0b0c2188aed091a025c35f8b8a812f316c6308237014a0dc442340238f921f3c011843f037e2522034c3a50f4a352a011c1bf055d00063e785a50f92000c011848d000210f45aa8c23171608dc3b786bf0496437440a8b710cea03444698069224616fc4d6807480d30e0c3d483ad02f623342ca8731012e40143dd806908620d9433a804108ae0fa444d88d30b7e14342a2812520c110fe63786bf190d10f605280a3185d008e1d287cf0b4a1f2400185bb16aa2bb461181b916e2008c21f8b8b0ede207402c807517d6121421e443f980a1cec3bc869b0dca1ba436286c10c0602143998bb90de2222c21f881c80470e0c3b6859517161eec3b780f90046207204bc5950e6201a404b443f9fa601648e3854102a6151a21ec5a50b7616fc46880590a823dfa169c75705a510960df8b4a85a70cb41694037806e194c2988be10e9e1c444cd896a88032e2c28e8b8282e3)) (q (ReplayFast.packedGroup 6 0x16c432081db12ba026408285c48a631f4461045278a4230820d0c3fb071a163c802868f0f76181c37f81bb038213245ec8c2116a62dbc2d6852121be0f545db8c03111624cc40e8bc71fa6037c1d7832f034113262648bd10a4b1f545fe452197b214763e88c1c8a373e9c7df840f1cd113661c686a112c913261fd858f09aa19041c684d507aa136428083cd0b1e13241e9450796c61f545ba4505890e123c570450197a61f5460444db968e2f4c09b8baa89b32f3c3ea8bee88d72e542358ba289ab13545ed87cd17bd13563ea84d38fce3092264cf6b0daa1b6c7b986231edd131e2c387f6897f15fc31d43fb87f640d2241c87f186512060df8b5087f711141fd8483088a120435683fb097e07145c481c301962bac05286831d3512fe33d87c7038a070c065849315e2123c7534493892602940518b3e894313ac5aa449395a6029c56b448187f61204241448b837a2d9a241cbf70f8e2ff2240c1c30902120c0e2848115d60fec5a99177103a3f4c1bf8c210f8a26f460e91e11741120e0de8b6e89030fec0e287c70fb2070c80c867b0b0a120423b8af101462d62240c67b06fe2bc46128b5922ee085c43580a3103a2ef45e684e31fa61c2c42e86ff181202d46094477974e21ec57843fb838607145778c1f08ee2e345fd80a507f61ab40658e9a88ef07145778c27183e2fec23b8ba508e6123c2d683c903862d5a23bcc1f184e084c3e68337184511ce0de8b7288df14448cd446b863e2e4222dc1b716cd114e0dd8b72888b10cc5ef8c21087b1f84613443388661f1c3ea8bdc88672f643e58c1e83cf17f40f344238d4e1b82137c26f23110f6e07586c90fe22c1c8f643b986d60e5c1db435d8d060de416143078c961b9a166c0ed22250b1632e832f0dce1ba407b869301be1e6c387815903ed0a9638f82fb06521a4c34380df101d0a2e06f879a84df31b463282170e3e0ccc32e87a10a7212948b1425986ee0df48fc82df03be04b40c28823109a096210dc2070fe1075e33a853482df20c448e815a82cf2054485806c829b10cc0a6416182c22252078c09b088a0d72027c32f0406256407882fd02c2236a000c04f00020c1c5e8400180020eac0278bfd0f921f3c5fd828b17f1013e02783c5009e05bc246848502ce000410d81d704de1f5c152421b8002013c0b785bd090a059c41d83b301d646ac10d85b703660f843648f0321d644bc166911308fa10ec1a58245048613e415f84d102960b14775421b8b7620ec084404f82de12340b385b702f600040dc821b11ce03f41f289ad1c46013c49d90a508f61b342978383028e140210dc00102ce06e410d41d783ae05be0b783b9078b0f143f587d317bd0f1661087d717b10ee60b7800112720e0c8f083c0843b2e243e98b8e82df059c00085bb02de03f410e82d303a20b9412280c885cb081417282478fd2309210ec1670002086e78180fd000a0ecc2dd81b5203a1fc4065834b048e0ef42f48061078a08742a0807504350b963e787d717b5086e10d8e5285a7158c49e8bde843b2b5c5788ad30f9e029c576821708b600b473d416f82ce16dc00083b301d60f848d581b921321b2478190eb225e1fc42ad843b06961b9c41d816f08fa081c121821d09f20afc26880751f390a9678182e482cb05941ed426f92ee2c320ebc48d02ce000478182a4839f0d2471f416fa03a1b2412386e70dca1954357416782ce05bc0b8cb630fae2dd20b7c16700020eac4a88b7507061f3c8ef8b7082cf00040b7842303ae16ec0e781d7000216ec1d5829103ae05bc578826f000a2e3c052848d0b4e15e42dd806103921844877859d0c0e19d434381711812257c45985bf17de234c44d8457086216d4147816682e3018487786870c22181c1dc800082df00043eb87d305a6075c2dd81cf03ae00042dd83ab052200043e781d7000a169c2bc85bb00c22bb45c58383091a09bc05281c923261844877859d0c0e19d434381710b7e143421e807523b20cc48d3816f0e6510f603090ef0d0e184430383b9919a010c03e417191a2234c7e9889b0f12115c068843102e1075e00081d70772108e49c83c118421fac13f8bde8773169c00083b917be1fa43f18c25184e108c19e8b58884700042848b8f084610f42bc876f102a234c2df8977079d0ee6000843d0b4e15e41d581bf16b211ac5c7876f102a234c2df845300c2257c8cf85950772448c34383be88d70734109833700c1075e00087d70fa6075c169c93907822f6413fc38323c1075e3eb85a70002075c16982050ac62df4235848504fe2f3a235c00108d60cf45a3446b884615e43b7881511a616fc4bb8f8c85a7000416983ab08a70a2c000838b05a70b4c030444d97161dbc5aa41d78fae075c10285090ac510fe5c4876f16a510862da850b0a0a0fac23590a708421cc221ec48504fe2fba212cb030fae2c02148c74b23bd091636391b880c7018c3e787d3190501f61d58041078a1b1c325822d05260a4402f909b048a01f40a444018d924332182c74b10d50686101912b061a054c0d08304878f180435743c5840e0efa1dcc6c70c910e2e2da86c921d61b9c372843b0ca61aba1aed0e102910cf606486c7237d0c0e33a835c85e31b2458342ef8b760e2c6a187e90fd6353a169c38323260b3607782238d9232ec14941cd8706464c0e6869b0446) (ReplayFast.packedGroup 6 0xdac1cb8319053a034c1dc8b5110ee43bc308884b10b603520a6cbd70dc605320b2ccb30e1e0e4a0a6cc1b0f4a0e5c1528b87176a08dc0698b51019243bc89c81b30bba174432387550cea300457480a5156a213c0c788731c362f9c105910081a7161c053818b0969022e003915d17ae2fd45b6808b178a034c09ccb871fc23cd44bd8779176a2d44079c4271801034e0bb8c1b013202d65da8f4905f60b245a8409986320a74175408ba2ba001c07982a50589001e1fd800717ea022c04c80b5173e0eac24140b581022ba40dc8c1516da30cc7a48b5109d62e1c3a080d3178a302c60d885d0d6e05ba04cc007231d022e003804b982a07bc5eb400787f6001c025808b038602645fb8c2116a62e8405a8c1d21be31945db8c03111620747e981bd038a2dbc4de8aea82633ad45b740b598420e942c381750f4a262c30c868f009a1bfc33a858f037a07145b78aeb0b5a26f4051882b105a20c44198815113622bc7fe891d0d5244dc0f28bb7067623341218c030c1e04c470d8be921ea14ac2868c0d0e7a127c27387c3233612e43be855500b61ae40a640998386012c04581c50132437c63280b517322ff45a58ae3175e2fc4445881d1fa6043e4de848a816b026463281c321be0714025808b009a1bfc30c86750b1e06f405a848f0c8205940878b59098e2dd2087c58f0c3219d402686ff0096022c0e181c50132437c63281bd016a123c0b281a102860154087901516be2da409c8b64821f123c2d6810f079201cc2028b4883431adc63290df0296068480a8b5f16d22d9409b83cd1de5068635b848f0b5a0f245a68b49079a3dca0b2cb41172e2e445cd813981460f3479f86a8816b2b4c56d802d15ca161c32081870a0a2b844118821079a227c45884510aa2130204cc099038a070c025808b0c3219d40de80b516b22bc45ba8587014611da05ac04b0116070c0e281bd016a123c09c87cd16e104e62d687cd16aa0f245d140b58f9a2bb2045c04d0c32181c1c1858f0f5207141d5823f0116005c44b81db040e0f62025c6190cea02d45fb8b8900962e8411b81c316a6038e1bb82c2816b186402686070d56199c05a90df18ca038c0e1814b02722e645fe8b4b175e2fc435b81371dcd04e686f8c6502960714065849302722ddc5c78b3f16f22e0c35b81371d0104e62498c6521be186433a858f0c82141409c84eb17222e6c7a58b968273319430c867516822d3480a84bf15a5038e13f80b58132012c0e180b50f9a2e9c5ac84eb171d02d65c584a1174502665fe87cd17f1012e3d4858f0706186402686070d5619a433a85b10756178c01383bd20aa15cc094832a800f0fec04c800717122f645fb8c210f4a0e6c05a90df176e04e45a9843f23ee161c40e8823102a204c43b804b174208dc0c583b88097245c7e9858721be2edc1cd87a50b1e0684575844b062e062c18c8235047208ec5e3820303be2dbc0b28c0d0b522dbc1d782710736262c32080fd17d20a6424486b3092204443e1804b0e721d0c3a280e32352202c0ed85ef0e69077e10183af238e1e240a980d1120e12c414c834907e1068686f8bb707361e940dd8b6f0f1203442c384b503160c6411a82fd178d04e686f8bb717122fdc2c787a902f244e430890ef18061bfc387867500f209f409c81c115d504e62bf839b06d602942d886410ae62fa424e8489079a115444e88a311621ffc42884c103420eda05ac527000f001c05a8b7d17a22e542758b47046e2f7c0db8b6304f6070456f40b58a4a02d43ea8b8e82672d0c5a28b3d0a462d3a05ac0b5000e1f545d384eb16b102d626a80070b1e06dc89c81c10c8219fc28287d50a02141c5d38af10afe029431d40078b1e077c5e88b7d0cfe0af456f848f014a001c5a385870ede207441188b71026227c3fd811108aa115c2a6855117be135486f864117562f3c7a58411081e0fe45e986dd0e3a1f0405a84e70c41001e0ef8b7d057a2b7c5e880a5091e19fc4b4858f0f5205e40db8b6317be19bc2d884d521be44e43088641175643bc5e986ff0e361c3c5e780790afe0f34355827d08aa19942b9889d1146226c24e88b1102e214447884b90982044412a81e3027204cc15b8419000e1b7435a87c10dde1fba15ec1df17a22df433f858f09aa437c5d581c1168e16c43208bcf0b8a121c7a5853317a5077e29284d5057a0c043ea8b8f06d619fc3ea849321be163c5ac8af10ede33dc161848f0d12208c0ef823506820344409889f096a044422a8317085601cc1d782030c820a64117832521e20ad2180c2bd09aa1f545c781bb0a0e1f5486f839906020dac1db867f0faa2d6421582c3046a248a180c877102a1dbc5ac42bd89aa437c2c787a902f206dc89c861121de1bfc387867500f209f40e087d50a0e14045c78af1177a0e642bf848f014a16c43208573064a127422a889d114622c43ff88510982112c0d0c2bd04a9026604c83fb071a163c3d484c917ee2f645d083970a4e437c28190bb0e3a2edc80283d30dfe300c1b486750d1e193c2bf81a116a605e40e081b715d62dbc61089bd10563f4c44d8875076e0c5c18c85b10c822f1c5f480df041612241e6879f06221144296843112190686445893310422f1c45880df065e1e7c286852d097a127c606409983420fec2648bd90a6230742c783d30c9e081c1c6830109b2))) (q (q (ReplayFast.packedGroup 6 0x5345b990ef227219d45b491330c82213c6ef8b64829b03640528591072e43d4320852d0402371c2d5882b141e212c244913323422fb20a3c591028e43d4052814d1846309487789bd0cea41020a6c23b0cea43bc0a6423b81b2029489987d11092213c7e987fd1b8e043431084890a562fba11cc59115de2bc456a90ef0c2205dc34986870b6217143e88aed21be098432087950f0e1e4456d80430d8a026456e820b045e00ec31b41df8b1e090a011c02303be2f44112c7cb17f9077e00b81df0045078e341893f0f962d620efc1e303be0de43418237044a07041618b46844b1a0c49f87cb03df07045ac41e3972a1f2c5d341df96fa075e3e58b8e83432f6c0b3c7c517bd01663ee87cb1849008e00b81bb002e001c02c802317ba2e345d28bfb03822d5c49f80ff8cea4692011c58f21be070427d802317a22d9c5d78bf30a460b145e04023a1be008c5b18b5b16ea2cf45ae8b5f044a03fa011c58f09f6437c0118263173a20747e9885d058a2e4a011d0df0b1e008c5d58b79168624fc33a88ab125243d2011c58f09f6008c5be8b4717aa161c3b7882111620f0c32090f517a62f3c2868137100d008e2c784fb21be197416286e90cea04cc49f80230a462dea02cc017000e01640a7cbd117f21f445fe405980b2053c2c78167071240143dd8717016e1ca4325892482cf2eac5de87d11771053e5ee8c23029b1f446134059838201645b1814796e21f445ba40598562016423583a3028e2df45a38bdf014e08dc2c387a50315051e18f8b8b184a2d5407fc2370f4a034a02cc05902ee0e8c07f896916fa2d1c5ef8371046e1dbc161808b0f4a16b440e8fcd0cea1a0433b81e1068a3f4c48b88530dca0a8414f87890d66037406d82790f861fd430f85ce81ff0e8c1b481d5076e21dc40a87d1089901665ca8b770c7e2d02027cb8f0fa22e2a011cbd5170a24fc5ce4017800e013c00b8023039a30641bf8c1b0f8a478460b4023809e005c02c8c19004606e48a68c17036a094a011cbf500b230642c287a3173e013c003801706fe2db40bb83a300462ba408580d9176a0dd460d89bd105620bc41688151216204c431917716a21f1460b8305178a0a743f98235028e03fc4bb8c0117ce1c2c24485350cea09ac04d810c828f2f145b683a3181634a43a381a704e60bfa011cb9f16da0e8c5fa8059183216140278007002e0dfc0118bb50512453460b8333037e21fc5a88c1b06a20d4c2d68037178a2db46058d2910ba059c4154023973e2db41d1858506fe45643a081bf16a2306c0a3814d004630044458827122a075c8d2414d8e16008c600414796da16b45e2829d06ea05dc3d18c0b1a5221743a38afb10560be440a890b0fe60b044428535046a41ca02cc04f000e005c1bf85cd0eda2d443bc8c010dfe01641d681b9077a2ba418b810b176a295c14e91d9178901662e68b6d03921de434d805907a22ed202cc7790dfe1db4600873b0aea15642e68b510d360ac44458137103a20847e988b118361b8c37286e9238e305c8a0860302a63f8c16d8c0b0de2108200bc04f00b2005c5da807d86fa0cc48c94017800e013c02c8b8717ea005c60c807d03722ba40a38c17036a40741a585e8828f0294341870509c6051a03ecc19075601f48a68291182d01f65c38c190d0606fc5a880a709c61c1441d8c16802f2e1c1b8804f00b22fd41c19193062e005c0da8c1b16a21e940ba876f103a47645e2829d0742316200bc059009e0e0c1d591df16da05dc02c804f000e0e0c3d48b8706e20ac41d58bf5182e053c5748467039202942ce90ef0c2219d43498687008605345e2839f053a01f460d8c010e661e942d6873f002e08d4438891f11461f0c70d86b3219a2f9a0a7cc1702ee0dc41d581bf16a21dbc40e8fcd1fa6245c09c8bc5193e0a7460d87a50b5a1e2439f834501a2452c3e14059809e01645b6814f176a042c0d0414f80b22db45c38b9f046e013c5fa8371029e306434181b505862d420d0c1b915d1053e5c38b9f046e01645b6804f03722ba40a68bc5053a0e745fa80a506e206d45a880cb0b0e35dc167414d8272013a0a3c1b516a101665c38b9f046e013c5fa8059028e2ed4199810b15d206fc43f8b5106a2029c3b783771046213416e8c190d060b0a0a3c177074608dc0a38c1903e62d440df8c1b15d226f481986c2828f0dc41d1823718ca04e46008bc5053a306c3d28121029e12045744059970e305c02c914d1831016660b8b9f0746013c5fa8383029a2ed4466810b18022ba41448bc505e6302c60d873f0b5a16d40df8b510ede20747e9891700b2471c3c487c30a82147c0a980d10d66096c6f58ec7222611fc3198146829b2e7c1d1817702722f1418d829d18361cfc2d68069123620ac43087c30f1209d417b413987064762045c0a723461dba027c00717ae4574045804f0a1241ea027c08b22ba2f5c0038c1b0f9630640278bb50216223457480d58aae156c875404f809e2f5c5c3808b22ba2fd400380d5067a2d4206acbc506320e5425a404f81164574003804f000e45740458c1b17ae03542848cfa81ab306c5eb87cb18322e1c5b6808b22ba2fd40038c1b067a2d443b7881d1fa6471c3c4815301a2190a045cb9f0116431205ac39706320a741b083b8811745745eb8bf5000e022c0a68bc50272306c3d280b5046e) (ReplayFast.packedGroup 6 0x2f541c88baa80b302cc02c4029802e001c01180290191034e0db8b58819304ec09980c901a605341cd865d036e469410f80f70d2e1f2c0598b5701e20db47458bcb01f220545dd8877215d053605987cb16e504ee09980c9033202cc06987cb0786196460380d517d9034e05980d2826703240998af10166309c1b78b75036e00461e191a5043e00445ac8c090cea03e405184e30e162ef2099c0c915e206641e18659064a2fbc2448f6a802319748d280f70cea1a5c0084029802e001c01180c9038200a409987cb0166114a099c7cb234a1a2c34b821f0cba02cc5ab80f1179603e45dd8319029a304429681dd05c21e642138c0681e31974059832f01be1e7c3cd850d0a5a14cc37f8c11180e127c3908bbb1bb21c4c22f40298192469434586970cea087c32e802906de07bc00880f9085603c207cc65d066a3764191883681e302cc5e68bbd053a3fe41e186f48023161419780df0f361e7c37f850d0a5a14cc29b87b3182630241928010819303c405980c881e300a4027c7dd184900a60598c268047005c00380231076053c41d804f17be2f6c01480598f8a2f72014c04f00b22b7c07c90ef0d0e0e3c2c78bdf0d9243d486686e7179e03c4325848905c200a44638bd281f3071c2c786c901fa110487a90cd043639bc23e40d38f962bba027c83b009e026604c80c98fa21f2c6114099984a1f74613404f809e0164064809901a61f4436490cd05c22fac60280d58912314a069c7d115d90266064805915e2029406a8c25036e43bc3088b750cea1a1c1cc80a50132112c18e831f179a2ef4141875903bd026604c887710f2226c4098455021a034436490cd01f20c92064c04f00b218842c780c9026626443e88b7116aa113440e89170b52034c5dc83890f76401438b821b016d034e1cd84b5062e0ecc3d282b101a6134411a820319163152099c58f0d9243d437380f1a1de1a1c30890cd0c96010429e40c995e2029406480d58196026474b40c9814a06dc877861116ea1a1c1cc85ab0132283c068824500821b24866853d06110266244840117dd016602c8bd117fa03c402c814f03762d9c2c781c1169613ec5f9809903aa2fc204cd0df175e3ad42d08bc080b306ec02c8b7d17be2d8c04c8bdd0f8a2f6c0e08b470ede20747e9878901a20e2c3649113031502665ef81bb16c6163c04c81c1168e13ec0cb40998b1e06ec5b18bdf17b607045a3876f103a20847e9891711621e24068813b175602645ea85af05c217145e9850d0a5604dc38388eb179d02662d683a70e7a19443c087c3177e2f4c35983af0dca0a4c14a8687041e032202cc059171e02643e58b8c813301640e08b3f0b1e013c86f84fb16f22e1404c81d5170502662c38b8f03762d6c2d681770f4a127c445881d10de10c42d890ea80b3070404c80590f9606ec5ab8b730fa21dbc611881d1fa61e2406a80d109f6062a02cc1c1013206ec2c7805909f604cc59e8b6b0ede207448b85a1043e328c5b041338b1e04cc0cbc76f032e20720eac53305d904ce86f81bb0b4204ca0cbcfd30f1203440c5c6c90c82207c23e414d853a265a02cc58f01320e6c0dd87d116e22d54226881d1fa6471c3c4815301a204ec25a831700b1051e05b900481332d642c3876f014e208c44f86c901de444c04c413b87121eec80287290e2e038405b86e70c520a4a064c34b057d02662d886c901de43ac87a86e50dce11f414984310cea1074038845905c20c9202cc8db09a1008e00b8007004601645e88bfd01e201645c08ae317a22e645fe819701922d2c050817501961e9411b87d117f2437c1e18baf17e2052c04c8583026e2f040c5832f1cf9032606480f18f962fea064cae321de19d422d87a517020dac11b817701b226f4090882b1fa620c4425887503361f4409d83b917822fe415982a5175d016602c8b9516ee2e9c56c80a50f962e942c780c901961f445d190df17222d041e186411736052c33c8b96819318442c88ad9174e43d40788ba3227203243c3864117361b144678b9681e32e543e88ba680b301645be8bdf15be08dc0788bdd06f21a0c36182c310922d1c7e981b7137a2d8a078cadf16fa16c405283a50f4a08dc2c785c50a1a03c40658b470b0e1dbc1bb82c301160b3c4108675116240143db83890dfe2eac15b814707ae133c3918bce828f2d1c2c38bd30296130c2248e7e81e32df42d880a5046e06048778611114219d4349868701b226f4337882b0912212c5e7825706e20a3c5d5405981e201640f181d680b316440eb80590d061f2c57880a50d86213c1e1864110e6302470d8bee81e303c40658493028e2e3c5c68ad7167e163c3e88b8b21be0f0c3208b791706052c33c8b7e828f03c424980cb072e08dc0a3814d184e2d5c3d2893f096a034c3e88675062e2eec61183c303aa1d7432d842283ab301c5f68489079a3a8a0a6c58f092643d40a686410786075433a89290f6d075649f913316923fa45a6414d8b1e08dc1cb814d0f4a1f445aa893f01a619d48038bb8829b2d6461281d5127e0c7c33a90071779051e11b839715de2b4c578858f0b0e24fc25a87a50cea062c802838915b503c60db8591028e2e3c5c68b5b15ae26f4877882b0cea226c45790f50a1a1f445c591390c8214b45c18b7f040215fc2448e1b079a127c0788450828f164411c80a5028e)) (q (ReplayFast.packedGroup 6 0x2e602580b9000d012e0258c148273055474c885c826704cc012404b8096001c60d85990f9a223460b404b9866012a097c57309fa1cda087c81523e2060c2a488ac81f3446c84440f18aae06c206ac9090629010e1c7859d2232010a03ec359054e24aa010c0e9004101b61a188b50f0100661bd87a3053a04bc38082c10e121fcc17a823d0031019e6fe876e80b3127c28985ea806f1d1c5e440238f8e1f3461140178e7e2f0a008c4d50a41001e0038017004601643ba801101662e640de8b67038a2b8c5fe89bd0a7e1d045e0882b121620542d683a317f60dfc0e183c316962fc42c4888b175e21fc199803706a20d4c2f0815500d9004603e8741038a06f405981c3078600440338b3d15aa2dcc5b08b6902ea161c8bb881d01aa00dc4bb8b5f02962d9409b84890ee1035648b87a50b6217842d4849f02b621bc3598431160e1b9c23c80a7896611fa033c1c500fa1d040e1801101f202cc2d680a701aa019c8bb8867103a2e4c7e98789238e217406881530bc214b487a83090a8e1b042b2406781aa02cc0e181c5037a01f43a080110b5a029c1d383c315ba2b94078852d006e25dc87a814b15b600b45708559053a1c2c57d83cd00ce295c1748eda81e31d0456e83a70bc2412475a874708de466c56d8ae10a1a068a06ac0b30386071403e874100220f0c5a08ad3169a26f4418891d01e225dc06a8b4881e32d141d385e101e205540ad846f0d662c1c5a4401181662bc45ac8c2706f6004203ec1c5038601f2078cb450e8e2d3a05bcbcb0e8e304203ec0b300fa03c405985ad014e02dc3e28ba315da45dc071d0cb1bad02de3e28b54814f2bbc5ab8ba51bae20ac40a86a9226e2eec096840280fb02cc5d38af116b2309c2c39177103a209c7e68fd310a624545ac80b3184e0dec3d1817515e230941bf81bd16ea0e8c06c8dc7033e17841708c090e061ecc33a86e50d6647645e68517042a2ef411a897480b3008c00b800700fa20ec02c407d8046005c003807d0a7e2e0402c81c31696071457180a117fa2fe406583830b1e01340de91930dfe02dc5b3407d8046005c003805903860714065807d17162e3c05387c51719029e0e18ad7171e124c1c1858f009a06f48c986ff016e2d6a03ec023002e001c02c81c3038a124c065807d014e038c078c1bd16e61f145b840e3838a01640e180cb0926029c071876f103a3f4c3c480d10b621b2423f86e70dca10ec1e340e396aa1f145ab40a783860e0c2c7804d037a464c37f831701c62dc459e876f10421fe436490f50dce143431c80a681c70e0c8c980e30ede20747e9878901a2088a071c3832326013437f858f03862b4c5aa80b7862e1b2487a86e70a1a089c31c892f0f1220b43fc80a78f061f0474e407d8046005c00380590386071424980cb016e01f405340b784e20ed436887af0d921fb449088ed0d7a3a72053cc25184e2e3c5ac8bbd0d06029c8b64059838a01645c08b9915c608dc0874059838a03c40e18059016e038c0b38139046e0ed40de88a106ba2dca071c0b7037a2d6c0718b5c816f124c05b814d16ee2e941318b4115b21a0c41184e3113e1bfc1e18b9b2162386c5c88b9706661d720a6c3a70b5a1e94249814d167e2b5c4338b8c829b05dc11b814d15de2b4c2c2837b0d060b9c27181f3103a1bfc56d833710320a6c12c40b78c32013438780b70c8e1a1c34990df066e07dc22f821e81e303c45c08b99046e0714571810f83862d2c5fe814f1056043a0a7c37701422054425887d04ae2fec33a861881e3071402c81c3019603c40a78167837a2d6a0a7c0f1076a053c09c80e38c3219d41da823701c622820a7c8a1029e0ddc11b82c30d0611ca09cc1bd16b903c62d683a7027203c45bb8b8b167e2dec56b8dd70e7e20ac41887c5102a24745c686a90f8618645bc86b30d0e0c1c0ef40f18b5a03c409c83a70b5a124c3d483830c32013433a868702ce2e8c1318b4117262b6440e88230b0e1cfc7e98917113e1e2442e87c301a216c45ce86b308fe388c2188b970912115a0b3c3a70b5a06642498237004e059c06c8dd71cee20ac4178cb511ba232440a8857121e3a0c3b782771d260ba45a24167846e038c56941398b5a04e45bb8b3f15ae375c415881503ca0d9c8ec41398b5a04e4078c0f1029a053e5d287c5174505366eb882b102a212c3b786c316ad03c657787c515d901660e180f1171e2e9c5ac8c2706ee1a0c02c40f18c322e3c5d38b590cea0ddc02cc237058500a611b83a303e5008e00b8007004600a402c883b01e104ee0d08bdc82670ebc101832f01be46a207fc16f10b90166059883b013100a600b8007004600a402c40f98ca61a5c374405997a202cc1128bfa8053005c003802300522e5402c80f101f22d8c56f80b317ba0f0c0db8bd3168e028c8bb8823113e04cc5e780ff1c3504ce56f80b317ba03e45b181b7168e45dc40e891701462f7c1d2865b12ee18842d48b070dd21acc33a87c30b26138a07cc19915be02cc5ee8585078619644a78bdf17a62f3c286852d137a0f34310882b093e22bc25d84b9025a1bfc38585c7175503c65ed80b302ce2f72064c70b0e4101665ef80b317ba161402c8bdb234a1a5c33a865d01ee087c0598bdd03822d1c1bd83c3031e2f4c06480f91756222c385913481930cbc06f88a90f36143429686ff0e26) (q (ReplayFast.packedGroup 6 0x33a075c0eb127103c61d3839f179903ae1e082b100420f141c491fe81cf0ddc8d691f081cb039c1e5407d80fa233407280cf8562008410b82d28017002c124407d81ca0ac401083b301e203ac0dc818505a60e2417d869300fa0cd4067418583720f12078c0e5056200841d9887f01e23d2416940f181ca0ac401083b310fe2192067cf49019e03c444640e581ca233403040e58356081414481b901ca04fc01b84df0ebe3fdc2dd853b03463f0209fc3c11fea018201bd06f006e3092097c44d17f100ce019864d15c5039646f82b1004203946fb800081cb0394000884481cb21144d882b1004203f42cc87a90b6e0ac401083b302f646ac21a812e811f2d543e78b588043023c0f4800303160df40f9886b004101e660387c9181100862dd81f300f2051412b83a306660df411281bf10fe0d441a980210a1a14544d1865b160e1a9c3d04021934e08f40aa84df02d6168c1118725027e473416f812d00421f2457d8b58804321744168ffd105620540aa84df184e2d5c05b80ff030a13b4359809b07ba11f407280208447269c42e8fd311a208f42d185bf105620540aa817704461f246048b59093e23ec7ed82e7088604b45fe822b05bd08962dd814506660df426f887f235e0d446c1822521061f240ef422586660df42dd91af10fe0d446c18257028a269c0aa823b1fa623441d185a3044615ec3e485bf044a092a111c4df184e301c05b919a80f307cc49c8c6d03e624e4111807881b72f1c3e98bcc80f331947a4833310fe0d4436b91cf05f61c7c8c086090b76462444684df01b601e435590870bc63f543b283ef094a0fb212bc5bb12a22dd40a287d316dd07ce26f8061119a3fdc12283a3051209546028bc903e6309212ac7cf18120bcc5e641a384961f3c0d18aec84972ff42468af0848b2dc43e78b74847b15ec2be8b56847721744488adc84571c4c3538214844b166c21a833306fa19748ef86e706a21a9c16f818d08c1062e112822b0fd21f8c3eb8c250316309a115c225011e000c11d8bdb131e08467fa8fe11e920a945e88b7d168e0844115423b8f9e2f7a11cc79b0f3a196c29c4225844a10b211ac6610465089600185bb044a072a115cb6310ba2efa112c59d111a0bba047c22b044a023c00186150b76051446f422b917608960478001044a2bd4030822797c208540c786530d2a1ba2111c2231271089649c800104471c341e0421b91ca009210ac6e50dce191c054408f83d2023c111822517aa08541138b4f04360e2438f8fe10f720b245c242279e92086a10ac21504462f543eb8d22844b088c11287e9181d08965ea8223842a000210dc7e30c3508560478ff5127a08543e48bde842b3fd45ee408f85de023c60680010e1a18c45ec408f8c2e000438687eb011d083e2da912483e71d1c47f41ef890a22ca0f4cb91000616ec02881e903de2e844d28145828a09ba0f7c7d3174d07a60288b950fd61f5c3f18ba103162e920f0c1551e39002e800913e8007000c0058b91174e1f3c0f08ba2832f2bd44d2400b8006065c5ca4003800606e400581971755000e001800b03cb2ee43e78bbc8007002c00181e3977a1f4c5db4003832e002c5d583ad00060dfc1de81e319661de438787931259000e0cb800b1756078c6328af500022ebc0da8c4517662b6c5bc8b43176212342d1913d0a1e000a01fc22b007e332a0f1c00b03072eec3e48bbc81db14bc154408f8fbe2f72005c00b011e0eb41be81b516b21f3c8ef8b54811f065c0058b4717be158c7a4820480c716dc0c1400b832e16ec0058063119a06e4102888d0b3200041e2914317aa01fc5ef8bd3093e0a945df874701da0b347e586b307ba22f40ad40638372158c0dc8bde8017065c031808f0712002c5788adf0f9e0eb48ef8aec8017023c1c481e303ca16943e7800b1fc20bec33a81e903422df20f4c1810b7617a2005c8cd000215f40c085bb17b63fdc5fc848d0b7e234c40a800b0899079646680010afa16ec5fe8c1317be12342d181df0b7e234c40a876f00162e3a0f1c3c103c20f12047c06103c607845ef406380c61f3c3e981e50712166414387bd1dfe223464186750342023a0f2c06300c2078e0f0856280c7078c1c48599050e1ef477f888d0cea023c0d0806283c706042dd8bdf00c20df42f441e1875a21fa0efc50f1811077636284350502075e054891083ab0c5c1dc4197832e06aa0d1c48d17f1068611b824a833f1d448e541978fc60ed41e287d711862ef40c5cf491fc21c3417d8ba7171e2d641648bfc830705440c1901f0e6e1a541fa41838b3616dc21a8151222211ec1f5841a82df1a748d24169978a306c3a38c0a811716b43d283a3046e0dc43b7881d1fa6245c40c91c705360a8414f8153061e1ce43e186bb0d72022a0b3c32f0cba469409e879a81e70534079414f86923c820a6c14d081a146a0a6c4070826105472e40f39cb6399a06ec06f02d1036e1c681e906620ef48fc82d506a61c5c7f38897023245c485f40b9a3061a6c3bc871701c21b92025c04b000e02ec2b0404b809602e41c48166803f1b2400f408b846e0dc4161808b0f121a040f080dd01b621b204ec5b5128e027205cc04b029e2ed45eb80b9029a012c0038b51178a166434c9063182e2bdc07987b682cf3bfc003414d809605340a7caf5000d053602582c522b9) (ReplayFast.packedGroup 6 0x22c04180cf015a0144632800116822ddc5d38b9917362e742d2801e80a30144045c08301161db42e687790d361bfc0b2800f02ce0aba045c0830706476406780ad0562027c0da804305c60004045409f8706476400785bb019600048d78337011e04940ba837309261aa440e809f17161f3c5c7409f8ebe08dc6bb8ea1204600dc5e1408b824a091424685790d7e3d044144083934a033c056800f010606d442f808b000a06ac03081e712a2123419b865d105214343cf88a91fba2622045c1b50356254435f808a8107033c056800f013e0eb40d5808300c2123405184f701963a5a067c0cf07022bd48ec80610b360ac417180ed1d0d033e57a8083032e033c056800f0b76094c0984135a3aa1332098caf50cba022c8e981a080a709cc02940cf95ea0182056c0ad019e04c4097800f01ae31940008ae315e22b9457387a50b4a143c24f81b515ca0ac45798ad3005a05d40c98186826302b400785bb10062bd40e840cf819e04be0078adf0fae2bc2067c0cf015a003c1c1809f0b9a2b6456a800115e22b5c1d182010f4a0dc411b80bd23b22b7206bc00f01ad033e00791ef015a16ec4018af50d3206b43b18425056a1bfc38d870f019e04bc098807f1116188440e8fd3034a03440c784688263003c8bd412f801e2c3c3eb8b2a81e30cb471f834923b102b600780ac81d3224406c83a301f102f60bb80bc813f003c4604053853a0e7c09c401f8a1e1234005401986d24212007c019001e0f0200cc01f001e00640298af50002237a029c00f00c1008608b8052801f007c024809f00020cdc0108383001e16643de864f01d208cc076c17f202d03a604f801f00020084007828700920e0c3de83370c9e00fc31a862f087101e660187d31811008649c809f003e000457a80490306007c024809f000206fc32e80f7234a1a5419b816f007e1b9c31781a3029607f422f879f01da2bd401083a9055613d427c8737022e020c4d18079026e2532010c01f013e0004024816f004206ca04fc0191176007c00c85bb013e06e46328c6d028a2dac5ff8c1317662f0c0bb80f10f4a0a740df8b4f11160dcc40e88190dc62e1411b883b1739027e00c8614813b16643d491d1086a03a404e401f803e0f12010c0ef1001007e00f800122620b4a00fc8b9003300641e08021013e0eac43f801e80b3307402c8c02804300641e08021003f00640f1809f025e0e0c8ec801f013e04bc09887d316b2319400c80db181206e475a8b748263027c0978c6d013e04bc632801f00322d4c04f80db180606e4098412f803224e204fc019078901fe2878390805309d417f4019803e006403f802915ea04bc1c181b9039a47641228049013e1f3c5e68651177904be00c807f09be04bc1bf81b90052476409a416789be3fdc0b387cf03132d641c88c0882cf2d541c88c04826b1db40c2412f804201fc014838323b201fc01481b915ea006400f809f0f9e2ef43e782450ca22f3204fcbc916e237f4097402980c2006603f8019042e008200cc0190dc620ec03f801918da06ca00cc07f003e00a43a081b902de312c041883b0356060c1b989a712a2217441588150312027c0c38135105a218c4858155073e05d432e91a50dce19d435980ff184e2e9c00c87b2805320ec014408b84822e3a014c07f03ea0cb41d481df003e020c4a88183005219740b391a501ee1b9c37f81f7027a18bc2b7879f00f214341c8402982ea06ac01487c9174a26640458b8c805305d46138b8f00522e9a0fac07f03670cdc32e91a50dce00fc31781b283bf06e403f41b3a36600fc44081f5001240a20d5c2d917f9020e5ab87c916b101fe024807f0fae091c03f87d705a6007c0418af712f60ad41ea8675068e0d2c5fe8b59171e24fc8978ba6810701fc3eb82d3003e2d6437191310afa077c2d184df0b762ff46048bbd171e3d0c24f88150106234c2df8449127e2e9c1ed81ca80ff081400f82d300fe2bdc5a38bd112f62df45ef87a502ea2eac1ea834b06ce0d1c3b7881d225e2e541d2823710320a741628bbe80ff0b4c00f84df0b7601fc37181ab0b321a643db86ff168e2eac1c88bd28357137c2dd807f12fa168c5e88b4717be2eac5e984db03fe05d43d2849f03272074410881510de22c446982970b7d020e09b80831e85032624f80c8803f06fc00f417198922dba00fc3c5037e083c2ce8777003e05c401081930fae06ac5de8523058a2f320c9c20f17be1f3c0c98bda82e306cc0b8420f837e0b4a00fc4df041e007c07786c908fa1b9c32f8070841f06fc1e24125824a2ff20ffcbd3168e3d0c5be40038042000c5af41f386e60b1a019c033000d0536286814c80eb01d428f40cf8732033a0f4c383232503a6074820e83cf240c0034021856200820f0c36d067d068e2948940806b00d40f3418b846e0482075c12d15f5033e1d383a3192502f614e883d10b902e609181432149019e2cc8787050a17e43db404985620084033807d00920f1405c82d28093085c0248060802f303c00b8c12809333e41d58385047e1ea4024407d80ce01f405e81fe80cf03ac067800100fa0ac4010818b042e0b4c7a482a502e222e410887d717fa2e3c5e6806716b1062e067800100fa01840d588cd030a0a24102418591be16ec29d8ff7048a1d7c0b58255006e07845e4413f83be304a067c13f0e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec2b984a70152220a01ec00f03bd0056001818d0322405c003400b800e10d400181b503be003c2f281088007002c0f1800301e20512005c00703be003c00a807b0006058c0d1800b02961ebc079870b014604dc77491a50d61002e0ef81e3034601ec0958df7075a000c3d785b702f60534253800b08ba01141f29013007a3adc23484f900aa00fc1348337026201d201ed01307ca068c0f180030f5e11d401e81310d62150403ac0751f1d01160a686950202442439b847100aa15a425384df0a161d3c80481311d3e3d647c38f931efa3c340228f74825716dc3d5812b029b1a544c280a882571574743407b886a16dc0bd828103ba44241f481d6802b078c1d681a302f61a740fc8c5700f6057c0b6814b002a12a4095814c82c7068c06d414d86fe3d5c0a681ed130d057e0af81628007077c0d28007013e029457a800283c741340efc1cd013e023c0dc81cf81be1f2c05e41cd8096023a0d1c1b30372037c05e87cb034506ce030808e83571f3457541a78d3e13720d2c6d1001d068e025809e834316c429685f6832f34f41708d3283272f745d5870b17a505ce0c9840505a205ca0c9c4050326102c1f98e64832739741ff8fa080330c6414e81f30b06093400c41878b1e1dca0c2c937000d060e04f87c70179060629b85f682ff050c0bbc091201d050e21a85b12042050c23f41718ba238f20b4c58d1d0d03e61d180d901f2371a072c17d01ca03d4004802a808f1d34003402b808e00ac1af834d004e19d4133880882cf2bd40034165830241320a6c37f1d21052623a86e6828b02743e280bc827f1ea41c48895076216cc0bd90df0b1e0a8c2f185db0cd619c43ad918b238a2434193830e827303641d1913d1b164222000c00102d1012e000804a8263000424c412f800234a2092c00104a104860008b6c821700045c340ff80022e7a079c001180103b60008ce881d3000463340e18002318a06fc00117ad036e0008bb481af000465240cf8002302a065c001178902f60008c1a814b000460a40a380022d4204fc001183102760008c16812f00045f3408f80022ba2040c377057101fe07781c680fb020403f807c804b1eac3d68024800f00040034069868e126a029c46d09e501263a383a3017a014c07f402980d2012447188610051022e05d86d2810703cc0a680830a36102c7d74083882e3e92040c08101061f843e58d4e810733f43e38d04810335346a987d51a0501fe3ee87d90f8a340203ec07d0f9a1f4467f407d9a0e1f9c6a840798b6215ca030c001021501260bb83750f460a7441e8918803f03641d1817706ea1e8c0aa829d0e8e24640d3882b105e20b43f9885710c609cc47b400f80020202005c43521b500160828310800702740e84001809200043eb8005177900060028bab001e01f4000800503c50006024807900c22bd4002807f18ca007c5af8001175e000c5d8809f1766123428481b50a1e2de40058b4280ff00140f240798092018457a8005003e00045de8baf17661f3c1d3848d0af22ee46328bb10a1e0e1c0aa8c6d175101860248005030500f619b865d007e37fa00fc005001e2b6a002c01f000a0f12019c32f05150016030807f0116020c00f800f007a01e40528577000a0a1c0da88bb013e00cc0b8808f0a1e025c2df821311a20cb47e9885d01b5018601e807f01160e0c0418079036a478404b8061011f15dc00f800f000200cc0b880a31175018601e808301160e0c8f0809700fe06d419b80790aee43bc308860718ca007c3468061092e1f4c5ba80e910521acc1e784e1027d01866108b6f137a446c030407f8106022c1c191e10b76003c129803d003e023c03c80a5012e068433a8afd0f7a1bfc000807f1175025e00f8096814b007c10e40798106022c632801f00f1023e00f8b530fa62d6201ec01f001e00f2045c01f1271020e00f83c080c303641d28371046e048414d829d178e09dc1d480df2181007e00f8061011e020c17285090115020e0478061003e003c041880321de000433a8687025e0b9404f826122721b1c06587d717fa302409f848d014a07bc0f58bef23860432065c6c70b762f445e980a503de2f3c62e916e8107020c047c061003e07a419b8061011e06d487786870c22181c57a8001003e217c0c28715077e0384183408f80c22bd4092857901ae1234000809f003e023c354881511a616fc200878c813f168c2d28c1280c30b4c00f800f0b7601848f0834b0702027a056c32d10d6073c182409fa03a0722028cdf70391007e0078051055e007c3eb809f0ef21a6c3bb86ff21de16545ac807f1811007e0078051055e007c04f87790d361ddc37f90ef0b2a2d1c03f8bd28147143c414405181461f5c0288ba680330c6400c40a380a2007c5ca4051803e0144045cb7d0fae2e3a028c08b00a2007c056800f046e028c3eb809f2272200c877895500022ff433a8621027e123405285a304ba2ad2051c237015a0dc40458051003e027c89c880321de337c0008bd10cea450c84e848d014a097a04fc01f05a5022e00f8083801e2192028c2e5003f003c041808b003e1db42e68779055e1bfc5a0807f1735007e0458083019e02b4007801f0c2243bc37f86750d261a1c0288c6504c21c3c0008b77174e2e645cd8201014a169424681ef04ca2e5c09681b5029236640c7916e803f) (ReplayFast.packedGroup 6 0x13e0458ff1038d010e0348bdf0086309c02787e11841013e027804300d202641e180bc809f010c613806917be1f74612804f10762e9a027c069009e001c05e8043184e2f7c57887dd184a24dc31080f90d66087a027c043184e01a45ef804f181202f4003858d043e469432e81c10cce19d434a8b59004e03545de822b066a16c421a86c503221e6a07dc06917be001c0788ff5184a0c7c5de4043800e010c07ad1311841010e0348bdf017a010c0d084d2808703d45d380bd000e10d42d8804315e203bc23f86cb0d9a1634609813901f601040c1828109460d6c1a6835f0dfa0f54491875e83071b340d38e86827303d45d380bd000e10d42d8804315e203bc23f86cd00d22f7c1b58399103a20547e98877111221741db8153179a1f9c18b83af02d2309415581a681f7001c05e81c116b230242c1806917be1634867809b202d010e0348bdf017a0664080804309a503d60348bdf033202f4003827101ea44c4610818309a503d605e800701ea1a640b440f5800e02f4138858d02d2050c071c115202d036600380bd00d22f7c2c680858c82134a03cc0e3227901a605e800700d202fc6108079000e02f40b48007017a070c03480bf18421d3428680f50d9a1b2c06c852b0312304c042804c81b319d407a8027000e02f40e18069017e30845c785b1038a2bc45ac80a10e9a10d42c681e71d2e37a406c91d50db103d65c780bd000e10d42d8847f089e01a405f8c21038a2bc43a680d903ce1b5436d841d1f21036603480e501a2001c05e81c3038a2bc45ac80a10e9a23e43398de90b06309c0228c09098a013205fc5b10b1a457c36490f50f7e03ec07281690dce442434a830b02e501a605e800703862d645d380bf15e201a46109131037a309c5ba85890e562e3c11b80a102720c0c0734069974e02fc5788007017a01a45c7828701ea2dd406c81f9017a070c5ac8c270ce606240f34069817e2bc405e81c316b20ddc05081fd184e18640de867516ea445c6d5806883fb08dc2c4867d01cd02fe0e280bc810b1bfc0428041017d07e604d900e83ef1b3480d844e80f3001c14380792016084a0c4c007017a163403c8641184903d60de80bc817f06245de404382fe001c14282870b32068c07887a903061d340e381790c220e3c8778043008a1c3c3c88057202e048c10380bf01ea00ee30885370f2a00ea0d9c34721c9060e003817f050e03c42cc81a30e9a071c308838f21de1e543c88057007e050c80b820d20f105fe0038619070606f40e181c523c20a1c078817e827706d40d9814a8133026409d40f581ea01140c1844e806f08c40388096802f00dc00b41f5807247543d84093886e024c23241f38366036a0f7c52b07ca224a0f6c53707bd022e34e808a83d718b48f34165839e059406641e983a206b47d5402f882200ba0f3c495005d0796205802e83c7102401741d78a2200ba0e8c3fd005d06b61fb802e834b0fcc017416b882e00ba09fc13f02d5022619b808880c7018c1214187830e05aa0d1d0df02d5064601282d68113022411a40798f9a01e20c6c165014906160df81b2830712ac0ed40538b86014a0a4c149012d05ce313816d80a60fba041c083085e00ba091c0b903b6048a0b5c04b0365018e031858f03650596368800f011e012c0c141638d2a02a401289e882bf057c59d8b370fa22c5a0afc15f16721f2c58a415f8f8a1f7458c414f8cba2ab48d24097885205cc017c15f005e2f3a034c377014244f488b854310822122017c069175a2fbc0c68ae102ca2d240b1888b17c6001c04b802f17d22bd45f682e710fa026c5bf87c50d3a2fac6f78970805f00bc632814e80d306340b5816300d205945a4800717c62b84143844716fd01a60b58bed02da2fbc0b28b4902c60b9c04d800717c62b842238b7f0f8e2fa443f869d00d105ae0b28b4902c605ac0968fdb119a2fb20b5c0970b1623340b687250a66135a037c0450e6e01bc015416397de025c0b5858f02c622345f587cd000e2bd45f4416382c62eb20b5c16b02db05b45f6416b82c620747e98bad012e06f45b2818d15c22fbc4de8217172d058e0b1816b17d22fb43e38bee82d705ac40e8fd3012e06f45b28bef0f12034404b8383000e015c3b4862d204105ae0b18bef029e2fa20b1c18502d6025c5f787c502c506360e28096830b05ac04b818502ca2d240038be317ca1c2c06a83910cea14348594185812e06140b5816d97d61f145f7416b82ce2fb20b2c09703862f3c0afc15f17dd058e1e18bea82bf1f545f4815f01e21f445f5415f8f962fb20a7c7cd17d50476806902081e3001c0788699023a1b820a6caf50bb104c677f8006800b053c002412b8d32001a08ec6470ca603c40d68eff0e1e0d2c10d410f8146036c09b80f282130cbc0b540f181e206b400340f18e1e1c6c0c740afa1de2bf445580ae81ab222c7f68580819b0294066809f000e035440180a281ab001c57a8164819b073404f40af8096074201dc03b045d01f619b8015039101ee0ba83690142043a03cc7d9184d01d62ea811c80c7163c02540458b1a10d403c403d875e035200ac3812325002e3d4807c8007001c01e800b000616dc0bd84350b3600542b98045094e05346ff40158006166c21a803d002a16dc2b587ab205602bc05f80cd0596018a022c03d0d8a000c2cd84350b6e)) (q (ReplayFast.packedGroup 6 0x10d4807809101ca011482184cb095900ce003818d038606f40e28033050e07d48074033831a07140de81c3000e163421a803b032a00cc0b481f5015500ee0c680070b6207140de81c30b1a40843b480dd0c5a05f4093866d0d9e405c0fa8033800e0eac11f803303ee2632019c1c5000e16c40de8033008a049c06e87a70e6d00ce2d8856d02fa1e9c037402ba14615c200cc01915da010c0bf87c715dd00663e68042800b0294003858d00320014743802b071e18441f8803a8057001c0528019000a16343a68e8700660a1c5c480430f4a00ac5ec8b5302ea014c3e88ba1183a068c0338bb7016a2f1a019c69f0d1a10d42d8858d20421da4127834d07e10066021802b0865001600380a50b1a3a1c003828717121ea4052874d00861e942d8802b17b21634346869f000a184485b818716a60d345db81750032407c227805300d62e8405a87d1178e3074320817300650066002861116a605d40c38bb7014a42dc1a683470692001c346828717121d340158bd900860e6c3d286b3003203440298ba1230a02d48448bc710ae0c3443c81d480a703f403f4019800e1a7c34687a900562f64021839b0f4a029421a85b10b1a40840a1826d224218b46018c0d003201640998bc6800b001c34f8675014a10d42d8858d000a00ec029902107ea009c821405380761ed40038675050e1ea4052874d012a014c013804480a700ac5ec8043014a15b426286f306ca04a4256852d0a3900ee00387a9014a1d3421a85b10056163480f844f00d60204022904300a6069c1f386270c6a00ea040c17b02f20f2c0e3403b981a0294003844f0b62407c143874d086a163426284ad0a7a003480781a30102331c08a803b16a50016003869f050e2e243d480a50e9a143402184350b6216341aa80452086132c24e84f1034e048c06881af16de1e244178857010a113c1ee84ef07ce01c4606853d09d200145e3408581a200ac5ec804307361acc1469089174102060d18bb70dfe1c7460181d7072100ae05280070e9a02942e0808716de020460680a503862d4c003802b11fa07b46018059183a0bcc5db8289178d00ae0438b6f014a001c0e28aeb038601ec5c48043074e02046068b5302d219d40158c1f077621f40348ba1103a209c29983ab1fa6245460188a5238e21742c080d102a62f1c5db9021065a01c48b4402b814a070c0438007038a01ec04084350f5205fc026853d0996403c8ea802a8103010c05281c316a6001c0e28087010a2bac03d8b6f025a2e24040881d1fa626f43c48ba101a240843b4874d07d21b2c170852d0296018c0344085810a300c02180a503862d4c2c180070b1a0714575808716de01ec2d683a7171201e489e8ba1103a3f4c48b878901a240843b481ef0e9a0fa436586b30a5a1f0c60e80690ed61ea4026806312f2459c5db81371b45021e0de80a4810b0b84052407b8086001c143858d08660dfc03485b1086a1d34299852d00f60cdc1de835506ae0114807819d1fa212b47438cb5028501ee003828700d2010c1b1843280d3010c0118ebd0f8a307a021c07b010e0214068804f15e202f40218b750b66001c0348c27036e06041438b59065e024c5c788f90b063024299819f056a1c743ce8755034d01a60348bbd00f602f40218b750b66001c49b83df0a3206dc609850d181203245ac406980f6010c5ba80870762021405e806917be001c0d18329184e1f8461081a9114e04f40b4407b80d2309404c808500862dd403d80fd174d01ee0348bdf009e2bc40218b75017a06dc5ac80070fce0a1c6108b8f1fea03ec5de83b900f621da049c04f15e2001c0f380f4810f02140218b7501fa2f3404280d1009e2bc40348bdf174e021c0498c2103ce026c5ac80b1171e01a45ef80070fc20a1c61340b182ea028447c810d0a921ff40cd409b80862dd40db80bc8127010c5ba80bd01a6022c61387a3174e2f3404280d1009e2bc40348bdf000e05d404d831d184a05bc5c7887d1f9a066a045d131000d021e0348bdf009e2bc405e804316ea16cc003808703da309407c80b31fea200c5c783d7177a2d640f08c08810f0364610408580d22f7c08e8c21087a02f4003808b010a0c5c0218b750b6601a45ef87a90302309418e831f179a2ef41d883e105460e2410481b102ba021c04980c10161021e1518283040605848e680871d1e3f5a049c04316ea01a45ef80850116001c05e85b30302309418e8bcd07621ea418f8bbd054605ec1c4836507c204742c6813f0286024a045c11d017a010c5ba80070bae022a08ec085009e2bc405e804316ea16cc0348bdf000e163407d8c27023a06dc5ac813903620ecc5d3816f171e20fc6e04139817a010c5ba85b3000e04741ef8139010a0c5c0bd858d0306424c27f81d90f35060e00390210179047609c8085017a001c18b804316ea16cc0348bdf184a0c7418f8bcd177a0ec41f082a3023a06c209cc08501f602f4003804316ea16cc0f680f980d20262042c0bd00862dd40db8b59010a308404dc06917be0db40278af100862dd405e8007226237dc6138ba7072e0edc43b881510fa0b9c5c7809b0bcd021600380bd0b1a010c5ba80f900d22f7c04285d681f31b4405e8007011716340a18e86809f010c5ba81bb0179010e0038043171e0a1c6138007017a01a40cc8043171e013c61087e117bd) (ReplayFast.packedGroup 6 0xf6025803c8127024c05081e3034a3eea050cfa303a23ec204fcf6b1ede07447b4403f807e3bea04ec1d11e29026e7248e4703c6392a00cce710032397a04acf77035a3daa049cfc303d23eda048cfb91f8a06b47d6406b80d605b201fcef7035a3bba001c03f0005023e0b48002801b0034001408991ea000a022c0450005021e0cb800280bb017400140858286000a040c5f7000501fe2eb800280fb113c001407ba042000a03cc2e1000501d63b4800280e70f7c001406f8e9a000a036d0bb00050166299800280af14b4001404f8a56000a025c5b10005011e29b8002807b171400140238b86000a00dc58f0005005e2c680028017001400180070b1a002c07187688017000c0118003000e163480b81190006006c003804700b219d401386d1012e11d43168e6f038a01b4027800b0a5a01c40d980570865002e0018097000e10d42c6800b008a4484025807100a200f400b406d8006001c36881428037000c02380590a56000429b801b009d016608c8082808f000c0238059000e1b44033c003086a03bc3b490570c46107400791670a5a1e5c1f78e8900e2428408d8229062602ec0fd816880b3000c003858d00b201547434063808e000a030c1c50005016600380030ed2045480740538006163480b81132041014602880531cda078c7394053805e07947e240519f6639840b58fac809b000c2c686df1d0d012e00185b100ea1bdc0ed91b10eb501260dd80028077070400140399e2a3ecc2728fa080673c4c78b81ad1e3500a68078002802b070c001400f8052198a001c18d00060ed40b2400382ca012c01983350da20054066804d0cba000c04781bf06fa085c43f80a311021b9c07b83510d661a9c3cd82df0aca04b47ed8815123620ac007812f017a471c070815b01d100ce36880cd009a19d4025865d0006023c0b28337037e028c1bd858900661e6c3cf86ff0f66244c7e68fdb021e14a4000403380961974373804d0c5600cc05480068067012c3a78000802b012400a80df00960cbc026865d0e8200cc003401580920144025832f009a19d432e8003011e003c0e685d5033e014c1d48741002a0aac01d803919960222029c0a3000607345ee80ed01aa035a024c04b0092014c028800f06fa072a029c2a300960cbc32e86e7031e1a9c0f840518006023c0df80de809b4694025c6d1028a0332024c3290ea21c4c5f0819f047100b638c818e801f077c001c0490242000c016800e80930664003800f020202f4024809f028a1f2c06f8001015a032c02580ff044e036c1ba829d009a062c085404d801e0404302404b820201f2024c199000e003c0808218807f163c0a3403b8a72172a019c0a9041600fa001c003000100b636881cf019900ae0358096805319540c68601004705a4003401f9e36079478a40118022010a00dc7d50f9a2f6a00cc1e3005e39aa00ac65d10d60d243a080f10752055c05687570b6a4694187830d1a921e7c3cd86e701ee056484a86af0e6e045c0a44001800e0064000837f031a3bfc34e809f234a0512000c019002a06e4090801b00860e9c06785ab0096027c00381bf0146063400080db06fa21fc199828904560d4409780eb05bd000600c810b002a006c0c6883b01fe08dc0dc812100860e9c06785ab037e028c1bb804b013e049400f80cb025e000414e8028803f0ac40c6883b01fe010c00381bf014606e4090804b013e04941d4832d10d60d2400f8119029d007e11b83a70f4616241bb801f02a6471c57d882b08c6242c3f9867505761eca00fc30f027a118a00dc019002a012c0a2809e802b00640038015013a008c01940158032063400d8019000e00ac00a81210b720a040ee8214802b033c0cc81c903320c14065810b18ca027c1bc80430f4a061406d829d132e012418b801501fd006e00c808f0216033c079801b036a0e04090802d006621ac065812f00020184078809f00860e9c04780db0076007c07f403b893e0bc40eb8320806700640c6402d803202740c6800700472bd405e87c5013d006e00c80f3011e033c05180a10036027403681f28037006407980a30b06023c050800f00360bc481c80ff0cea08dc073401b8032023c00780cf008616a407980070a72075c00d805101fd006e04780f30146160c03c8121075a04ec43f810f1dc50066003858d0386006c32081c5004606f400c817720421da47a391d5201d006600380bf000a006c021817f000e16c40e285e10b52070c011858d0c8205a40de89710f8e00645b98b57171a301c0f383a70142111c507882301a2204c8108769022201c41a781fb00e608b200dc007038a008c00d88fd02d200cc003801b02d21d343d4802c806700ec03485b1006500ee2ee85d102e2063c3978768806702a40158280805b19d42d88435009a009c265401b8036008c0de81c50386010c00380330f9a1f14002814d0bc22bbc5b98b57174a2e340168c068067303c5b88b5515da2e8c6028b8b005b16a42c180788047001c0de81c50e5601ea00dc007037a071405f804300f6001400d87cd181e2dc40aa8c7d1791006e0028023000e1d342d881c30b1a10d4019804d0c321a3434f801b20421da40a1862d03b6010403190430a7a052c6c88db11b0e107c01681071aad006e00381c30076003600d800d018900ee02687a9000e1d342d881c30b1a))) (q (q (ReplayFast.packedGroup 5 0x23c34e8134804f1b9c01f84af0dd219d40138083012e026c0118979007100fe0418023095e00e40178435000d00be04b8083005e38cc71884f2805f00fc2798d63005e385201fcd65005e385a010c41f015500762ee801c801b003487b40158096005400380211006026201dccef0f8a33b201cc00d0a7900de00585c8806b009c0b1400b801602940958034803f003403e80450142007c0c7402b80be00aa01ac0610067006404c4011801a0042018c007006200cc04b40318062025a019c02900f61332018c053000d00860068072801f189c007401f801a129c251853c803b178c020906706920afa00cc00700de003601b8797001a1b9c02380370f2e1e5402b800d004200c401980190f1e014403886d10ece07ac00e801e803317cc2f8801902d63eaa00ec0350072184c31e9053003900e672781e31c9900d60b5802f1ed500ce02380370f1e1e5c02b800d004200c402880f10f2a00cc02a8fb08067011c01b878f0f2e015c0068021006201440788795006601547e1403383ca3952018c0650159008602380370f2e025c01d803f00ba1e54049878f0ece016401081a5096e3ef4375803500cd008601b8797008e025c01d803f009200cc08f805d001a03c43c780571f423ecc01c861d00b6178408b81191d963a94046803107c6223c2fd81d30041012601b8057009a0124084406780ba00dc3cb8097001a03c43c7804700ae00842f0804d007208840d28f4c804300dc3cb809700ae08840104059806e1e5c023800d0f2a024c078878f00aa024201dc037008e016419a803a80bb011c02e81d10129017601b8797008e027c0f18f7680ab00dc02b80590002010c19a832f013a064a006c0570152001c00b800b00ae000401b8795008e01643d4810500da02bc308834d038e0034022807f095a02142ee8fd100d601f2026c037008e015c19788e0806f001c058804700ae00dc3c8808f00ea013402e861100aa019c03f81c680bb00dc003808f0c02015c02380750c460094333804d0cea00a43c58791016201741a780770cae030c01382ad038e01140a8807f017101d621a804b014e01f202ec08f0052017408a8074813b1f2c05b4037808e015c01b8007013a019403dc05f00f5027602390e30052001a019c03301460274788403b8296236401d90ec8163015c00040a383c6069478c409d813a00ca01fc0a3007d026e04d8d6703c6358204dc16b03ca387200fc09b003e00bc0b58f12815b3d1c37340ab80ca25e47a340a980021112052c08f000d028e05181d103c63bb2051cef9034a3bc203ac34f00e9021e05187cb0fa2021a051cd350fba34da050c623001d) (ReplayFast.packedGroup 3 0x263258655004a000c0318037003e001a001c04b0016018c0118015038e00dc013800d0caa192c849830b00d606c41a380030072137c098801c8007002c0318023001a195418580370c9601ac00a81c7003201e47ef8e8900260024001815f006a031c081400d8016012c0318023002a071c01b80190dce1ba431684751cde06c41ab83b107660084006917f045a08c44bc8609067200b401c40358096077480f401d8032021c01d8cea8007012c04080390f52006c00c91e700d606c479183470ebe00740014027807e009c32580630046001c21a804b011219d401a403f895e00e403140278016009c00a80070052)) (q (ReplayFast.packedGroup 2 0x106c01591208007000c008400f8006003a00ec0030141005600180a8800b000c0024013800601a2005c00b026900260f38008801b012c4a340098086002c00c8aed001606ac001c08b0066000c000804f07ca0504001c00300f2002401380190086301c3e28c0480070004001400982ce000e00480030061) (q (ReplayFast.packedGroup 1 0xf2003c015000b018c0278019014a001c002800f003a01f2002c0130f521a9421a8017009e00a4006800b005e0024002400d805210d400b800d02f2) (ReplayFast.packedGroup 0 0xa0004003801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30082 : (runProg 6 (evenMask 217) (s30082,get4 s30082 0) p30082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h80 h84 h88 h98 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z960 u20 20),Z4322,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,(R (R Z5037 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3632,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1186,Z4604,Z1186,Z1186⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5502 u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2753,Z6913,Z2753,Z2753⟩⟩,⟨⟨Z353,Z3857,Z353,Z353⟩,⟨Z1394,Z4773,Z1394,Z1394⟩,⟨Z2236,(R Z5749 u127 127),Z2236,Z2236⟩,⟨Z2953,Z7317,Z2953,Z2953⟩⟩,⟨⟨Z671,(R (R Z4098 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),(R Z6072 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3072,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1029 84),Z4394,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1854,(R (R (R Z5053 u12 12) u76 76) u127 127),Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R Z6564 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3677,Z261,Z261⟩,⟨(R u29 Z1261 29),Z4686,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z5579,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,(R (R Z6980 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),Z3887,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1438 u12 12) u20 20),Z4866,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2259,Z5804,Z2259,Z2259⟩,⟨Z2986,(R Z7491 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4118 u12 12) u76 76) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,(R Z6194 u98 98),Z2382,Z2382⟩,⟨(R Z3104 u128 128),(R Z7735 u98 98),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4498,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1925,(R Z5147 u127 127),Z1925,Z1925⟩,⟨(R Z2652 u20 20),(R Z6754 u98 98),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z292,Z3729,Z292,Z292⟩,⟨Z1323,(R Z4720 u127 127),Z1323,Z1323⟩,⟨Z2161,(R Z5662 u127 127),Z2161,Z2161⟩,⟨(R u103 Z2816 103),Z7096,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z502,Z4036,Z502,Z502⟩,⟨(R u29 Z1474 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2294 u76 76),(R Z5862 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3009,Z7516,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z818 80),Z4176,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4993 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),(R Z6362 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3216 64),(R Z7801 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z4544,Z1139,Z1139⟩,⟨(R (R Z1972 u98 98) u104 104),Z5244,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u84 Z2674 84),(R Z6846 u98 98),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z323 u39 39),Z3794,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1357,(R (R Z4741 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2197,Z5721,Z2197,Z2197⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7227 u24 24) u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z555,(R (R Z4071 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1497 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R Z5992 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,(R (R Z7636 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨Z900,Z4219,Z900,Z900⟩,⟨Z1789,(R (R Z5012 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),Z4336,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,(R (R (R Z5041 u12 12) u76 76) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6510,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3639,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1192,Z4611,Z1192,Z1192⟩,⟨Z2043,(R Z5507 u127 127),Z2043,Z2043⟩,⟨Z2763,(R Z6949 u98 98),Z2763,Z2763⟩⟩,⟨⟨Z366,Z3868,Z366,Z366⟩,⟨Z1406,(R Z4837 u127 127),Z1406,Z1406⟩,⟨Z2240,Z5757,Z2240,Z2240⟩,⟨Z2964,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4104 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),Z6118,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3082,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4418 u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5068,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2605 113),Z6580,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3691,Z276,Z276⟩,⟨(R u93 Z1292 93),Z4696,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z5607 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2782,(R Z7013 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z452 65),Z3979,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1443,(R Z4875 u127 127),Z1443,Z1443⟩,⟨Z2271,(R Z5810 u127 127),Z2271,Z2271⟩,⟨Z2990,Z7499,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),Z4123,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z6238,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7744 u98 98) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z88,Z88⟩,⟨Z1091,(R Z4512 u127 127),Z1091,Z1091⟩,⟨Z1936,Z5160,Z1936,Z1936⟩,⟨Z2660,(R Z6771 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z296,Z3738,Z296,Z296⟩,⟨Z1330,(R Z4726 u127 127),Z1330,Z1330⟩,⟨Z2172,Z5698,Z2172,Z2172⟩,⟨(R u103 Z2823 103),(R (R Z7116 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z507 u76 76),Z4044,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),(R Z5867 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3022,(R Z7529 u98 98),Z3022,Z3022⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4184,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4999 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R Z4552 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5303,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6857 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3800,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1368,(R (R Z4746 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2211,Z5733,Z2211,Z2211⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7235 u24 24) u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4077 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,(R (R (R Z7643 u24 24) u88 88) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z920 84),Z4234,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u103 Z1808 103),(R (R Z5017 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2518 113),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,Z4358,Z981,Z981⟩,⟨Z1834,(R (R Z5045 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6528,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3645,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z4616,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R Z5531 u127 127),Z2047,Z2047⟩,⟨Z2770,Z6957,Z2770,Z2770⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3877,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1410,Z4854,Z1410,Z1410⟩,⟨Z2244,Z5783,Z2244,Z2244⟩,⟨Z2975,(R Z7353 u98 98),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4108 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1552,(R (R Z4966 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u109 Z2359 109),Z6170,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3092,(R (R Z7674 u24 24) u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4450,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1871,Z5109,Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R Z6606 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,Z3710,Z283,Z283⟩,⟨Z1307,Z4704,Z1307,Z1307⟩,⟨Z2145,(R Z5624 u127 127),Z2145,Z2145⟩,⟨Z2786,Z7057,Z2786,Z2786⟩⟩,⟨⟨Z466,Z4006,Z466,Z466⟩,⟨(R u84 Z1450 84),Z4898,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2279,Z5845,Z2279,Z2279⟩,⟨Z2995,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z776,Z4151,Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6262 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3169 64),(R Z7756 u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z4520,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1945,(R Z5182 u127 127),Z1945,Z1945⟩,⟨(R u84 Z2664 84),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1347,(R Z4732 u127 127),Z1347,Z1347⟩,⟨Z2181,Z5705,Z2181,Z2181⟩,⟨Z2840,Z7185,Z2840,Z2840⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4051 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R Z5871 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,Z7550,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4195,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1730,(R (R Z5003 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z4579,Z1148,Z1148⟩,⟨(R u103 Z2020 103),(R Z5311 u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2726 113),Z6871,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,Z3827,Z340,Z340⟩,⟨Z1376,(R (R (R Z4750 u12 12) u76 76) u127 127),Z1376,Z1376⟩,⟨Z2219,Z5739,Z2219,Z2219⟩,⟨(R u113 Z2921 113),(R Z7251 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,(R (R Z4082 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1505 29),(R (R Z4934 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,(R (R (R Z7647 u24 24) u88 88) u98 98),Z3061,Z3061⟩⟩,⟨⟨(R u84 Z924 84),Z4242,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,(R (R Z5022 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),(R Z4368 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1838,(R (R Z5049 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R Z6544 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1200,Z4662,Z1200,Z1200⟩,⟨(R Z2053 u39 39),Z5566,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2774,(R (R Z6975 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u80 Z390 80),Z3881,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1414,(R Z4858 u127 127),Z1414,Z1414⟩,⟨Z2250,(R Z5788 u127 127),Z2250,Z2250⟩,⟨Z2982,Z7364,Z2982,Z2982⟩⟩,⟨⟨Z724,(R (R Z4113 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3099 u128 128),(R (R Z7680 u24 24) u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1050 29),(R Z4466 u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1906 109),Z5133,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨Z288,Z3718,Z288,Z288⟩,⟨Z1316,Z4712,Z1316,Z1316⟩,⟨Z2157,Z5645,Z2157,Z2157⟩,⟨Z2802,Z7088,Z2802,Z2802⟩⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,⟨(R Z1462 u76 76),(R Z4902 u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2290 u76 76),Z5857,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2999,(R (R Z7508 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z811 80),Z4162,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1638 80),(R (R Z4988 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6354 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3206 u128 128),(R Z7774 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1120,Z4538,Z1120,Z1120⟩,⟨Z1949,Z5217,Z1949,Z1949⟩,⟨(R u84 Z2669 84),(R (R Z6840 u98 98) u104 104),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z308,Z3767,Z308,Z308⟩,⟨Z1353,(R (R Z4737 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2186 u98 98),Z5714,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 Z2854 64),Z7212,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4062 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,(R (R Z7575 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4211,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5008 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3617,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1170 u24 24),(R Z4587 u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5463 u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2747,Z6903,Z2747,Z2747⟩⟩,⟨⟨(R u103 Z344 103),Z3837,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1383,Z4764,Z1383,Z1383⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨(R u113 Z2934 113),Z7259,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4088 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R (R Z6056 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,(R (R Z7653 u24 24) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z953,(R Z4250 u127 127),Z953,Z953⟩,⟨Z1822,(R (R Z5026 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2528 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z967 84),Z4330,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1827,(R (R Z5038 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R Z6494 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3633,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1187,Z4606,Z1187,Z1187⟩,⟨(R u103 Z2029 103),Z5503,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2754,(R (R Z6920 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨Z1396,(R Z4783 u127 127),Z1396,Z1396⟩,⟨Z2237,Z5750,Z2237,Z2237⟩,⟨Z2958,Z7318,Z2958,Z2958⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4099 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),Z6078,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3076,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),Z4406,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1864,(R (R Z5054 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z6570 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3679,Z262,Z262⟩,⟨(R u93 Z1281 93),(R Z4691 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R Z5580 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2779,(R (R Z6993 u98 98) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3974 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z4867 u127 127),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2268 u12 12),(R Z5806 u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2987,Z7494,Z2987,Z2987⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4119 u12 12) u76 76) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6210,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7738 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4502,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1928,Z5151,Z1928,Z1928⟩,⟨(R Z2653 u20 20),Z6755,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z293,Z3733,Z293,Z293⟩,⟨Z1324,Z4722,Z1324,Z1324⟩,⟨Z2162,Z5668,Z2162,Z2162⟩,⟨Z2817,(R (R Z7107 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,⟨(R u29 Z1477 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5863,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3011,(R Z7522 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z819 80),Z4178,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4996 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),Z6392,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3237,(R Z7805 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨(R (R Z1973 u98 98) u104 104),Z5253,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2675,(R Z6848 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R Z326 u39 39),Z3795,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1359,(R (R Z4742 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2198,Z5722,Z2198,Z2198⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7231 u24 24) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z556,(R (R Z4072 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1498 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),(R Z5998 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3050 u127 127),(R (R Z7638 u24 24) u88 88),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z901,Z4226,Z901,Z901⟩,⟨(R Z1791 u39 39),(R (R Z5014 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),Z4350,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1831,(R (R Z5042 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z6522,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3641,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1193,Z4612,Z1193,Z1193⟩,⟨Z2044,Z5516,Z2044,Z2044⟩,⟨Z2764,Z6950,Z2764,Z2764⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3874,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1407,(R Z4848 u127 127),Z1407,Z1407⟩,⟨Z2241,Z5758,Z2241,Z2241⟩,⟨Z2965,(R (R Z7338 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z696,(R (R Z4105 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1534 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3086,(R (R Z7668 u24 24) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4422,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1868 u98 98),Z5096,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2612 113),Z6592,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z3694,Z277,Z277⟩,⟨(R u93 Z1293 93),Z4698,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5608,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2783,Z7039,Z2783,Z2783⟩⟩,⟨⟨Z455,Z3980,Z455,Z455⟩,⟨(R u84 Z1444 84),(R Z4888 u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2273,(R Z5815 u127 127),Z2273,Z2273⟩,⟨Z2991,(R (R Z7501 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z756 80),Z4132,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1581 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7745 u98 98) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z4515,Z1095,Z1095⟩,⟨Z1937,Z5163,Z1937,Z1937⟩,⟨(R u84 Z2661 84),Z6773,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z297,Z3739,Z297,Z297⟩,⟨Z1332,(R Z4728 u127 127),Z1332,Z1332⟩,⟨Z2174,Z5699,Z2174,Z2174⟩,⟨(R u103 Z2829 103),(R Z7131 u98 98),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4046 u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R Z5868 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3023,Z7532,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4186 u127 127),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5000 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),Z6406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z4556,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2015 103),Z5304,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2714 113),(R Z6860 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,⟨Z1369,(R (R Z4747 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2212,Z5735,Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z7241,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4078 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6035,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3057 64),(R (R (R (R Z7644 u24 24) u88 88) u98 98) u104 104),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4236,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1809 103),(R (R Z5018 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2519 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z4362,Z988,Z988⟩,⟨Z1835,(R (R (R Z5046 u12 12) u76 76) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2577 49),(R Z6536 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R Z4618 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,(R Z5541 u127 127),Z2048,Z2048⟩,⟨Z2771,(R (R Z6971 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨Z1411,Z4855,Z1411,Z1411⟩,⟨Z2245,(R Z5785 u127 127),Z2245,Z2245⟩,⟨Z2976,(R (R Z7354 u98 98) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4110 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1553,(R (R Z4967 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z6180,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3093,(R (R Z7675 u24 24) u88 88),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4454,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u45 Z1880 45),Z5110,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2616 113),(R Z6608 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3712,Z285,Z285⟩,⟨Z1309,(R Z4706 u127 127),Z1309,Z1309⟩,⟨Z2150,Z5633,Z2150,Z2150⟩,⟨Z2787,Z7082,Z2787,Z2787⟩⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,⟨Z1452,Z4899,Z1452,Z1452⟩,⟨Z2280,Z5850,Z2280,Z2280⟩,⟨Z2996,(R (R Z7505 u24 24) u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z805 80),Z4152,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1593 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R Z6264 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3183,(R Z7757 u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4531,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1946,Z5183,Z1946,Z1946⟩,⟨Z2665,(R (R Z6822 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z302,Z3759,Z302,Z302⟩,⟨Z1348,(R (R Z4733 u12 12) u76 76),Z1348,Z1348⟩,⟨(R Z2183 u98 98),(R Z5706 u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2846,Z7186,Z2846,Z2846⟩⟩,⟨⟨Z512,(R (R Z4052 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1490 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2310 45),(R Z5872 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3033,(R (R Z7567 u24 24) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4198,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,(R (R Z5005 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u113 Z2507 113),(R Z6418 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z1161,Z4580,Z1161,Z1161⟩,⟨(R u103 Z2021 103),(R Z5312 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2731,Z6872,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),Z3829,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,Z4757,Z1380,Z1380⟩,⟨Z2220,(R Z5742 u127 127),Z2220,Z2220⟩,⟨(R u113 Z2927 113),(R Z7253 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,(R (R Z4083 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1506 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),(R (R Z6053 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3063 64),(R (R (R Z7648 u24 24) u88 88) u98 98),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z927,Z4243,Z927,Z927⟩,⟨Z1819,(R (R Z5023 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R (R Z6474 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3430,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),Z4374,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1839,(R (R (R Z5050 u12 12) u76 76) u127 127),Z1839,Z1839⟩,⟨(R u49 Z2588 49),(R Z6546 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1254,Z4666,Z1254,Z1254⟩,⟨(R Z2055 u39 39),(R Z5576 u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2775,(R (R Z6977 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3882,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1417,Z4859,Z1417,Z1417⟩,⟨Z2253,Z5796,Z2253,Z2253⟩,⟨Z2983,(R Z7371 u104 104),Z2983,Z2983⟩⟩,⟨⟨Z741,(R (R Z4114 u12 12) u76 76),Z741,Z741⟩,⟨(R u29 Z1557 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3100 u128 128),(R (R Z7685 u24 24) u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1051 29),Z4478,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5141,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2645,Z6704,Z2645,Z2645⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1317,Z4714,Z1317,Z1317⟩,⟨Z2158,(R Z5646 u127 127),Z2158,Z2158⟩,⟨Z2805,Z7089,Z2805,Z2805⟩⟩,⟨⟨Z491,Z4027,Z491,Z491⟩,⟨(R u29 Z1469 29),(R Z4903 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2291 u76 76),(R Z5859 u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3004,(R (R Z7509 u24 24) u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u80 Z812 80),Z4164,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u80 Z1644 80),(R (R Z4989 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,(R (R Z6356 u24 24) u88 88),Z2435,Z2435⟩,⟨(R Z3207 u128 128),Z7784,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),Z4540,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1950,Z5219,Z1950,Z1950⟩,⟨Z2671,(R Z6841 u98 98),Z2671,Z2671⟩⟩,⟨⟨Z314,Z3773,Z314,Z314⟩,⟨Z1354,(R (R Z4738 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2187 u98 98),Z5715,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2857 64),(R Z7217 u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4063 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R (R Z5982 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3046 u127 127),(R (R Z7576 u24 24) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R (R Z5009 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R (R Z6450 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3618,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1172 u24 24),(R Z4588 u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5475,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2748,(R (R Z6905 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z345 103),Z3843,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1384,Z4765,Z1384,Z1384⟩,⟨Z2225,(R Z5746 u127 127),Z2225,Z2225⟩,⟨(R u113 Z2939 113),(R Z7266 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4094 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),(R Z6062 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3069 64),(R (R Z7655 u24 24) u88 88),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z954,(R Z4251 u127 127),Z954,Z954⟩,⟨Z1823,(R (R Z5027 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2530 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3355,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z968 84),Z4332,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,(R (R Z5039 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z6504 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3635,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1190,Z4608,Z1190,Z1190⟩,⟨Z2041,(R Z5505 u127 127),Z2041,Z2041⟩,⟨Z2755,Z6946,Z2755,Z2755⟩⟩,⟨⟨Z357,Z3861,Z357,Z357⟩,⟨Z1400,Z4816,Z1400,Z1400⟩,⟨Z2238,(R Z5751 u127 127),Z2238,Z2238⟩,⟨Z2959,(R (R Z7320 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4102 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6084,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),Z4410,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z5055 u12 12) u76 76) u127 127),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2603 113),(R Z6572 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3689,Z263,Z263⟩,⟨(R u93 Z1286 93),(R Z4692 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5603,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,(R Z6995 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3975 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z4872,Z1440,Z1440⟩,⟨Z2269,Z5807,Z2269,Z2269⟩,⟨Z2988,Z7495,Z2988,Z2988⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4120 u12 12) u76 76) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z6224,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7741 u98 98) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z4506,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,Z5158,Z1931,Z1931⟩,⟨(R Z2654 u20 20),(R Z6756 u104 104),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z294,Z3735,Z294,Z294⟩,⟨Z1327,Z4723,Z1327,Z1327⟩,⟨Z2165,(R Z5671 u127 127),Z2165,Z2165⟩,⟨(R u103 Z2819 103),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z504,Z4039,Z504,Z504⟩,⟨(R u29 Z1483 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),(R Z5865 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3016,(R Z7525 u98 98),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z823 80),Z4179,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4997 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6396,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 Z3265 64),(R Z7806 u104 104),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z4548,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1974 u104 104),Z5280,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2681,Z6850,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z330 103),Z3797,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1360,(R (R Z4744 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2209,Z5723,Z2209,Z2209⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7233 u24 24) u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z557,(R (R Z4074 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1499 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),(R Z6000 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3051 u127 127),(R (R Z7639 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z906 u20 20),Z4227,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z5015 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z972 84),Z4354,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1832,(R (R Z5043 u12 12) u76 76),Z1832,Z1832⟩,⟨(R Z2574 u98 98),Z6524,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,Z4614,Z1194,Z1194⟩,⟨Z2045,Z5521,Z2045,Z2045⟩,⟨Z2768,Z6953,Z2768,Z2768⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3875,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1408,Z4849,Z1408,Z1408⟩,⟨Z2242,(R Z5760 u127 127),Z2242,Z2242⟩,⟨Z2970,(R (R Z7340 u24 24) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4106 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3087,(R (R Z7669 u24 24) u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4434,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1869 u104 104),Z5097,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2613 113),Z6596,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z3707,Z281,Z281⟩,⟨(R u93 Z1299 93),Z4700,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5618,Z2133,Z2133⟩,⟨Z2784,Z7054,Z2784,Z2784⟩⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,⟨Z1446,Z4895,Z1446,Z1446⟩,⟨Z2274,(R Z5816 u127 127),Z2274,Z2274⟩,⟨Z2993,(R (R (R Z7502 u24 24) u88 88) u98 98),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z757 80),Z4134,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1582 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7746 u98 98) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,Z4516,Z1101,Z1101⟩,⟨Z1940,Z5172,Z1940,Z1940⟩,⟨Z2662,(R Z6808 u98 98),Z2662,Z2662⟩⟩,⟨⟨Z298,Z3741,Z298,Z298⟩,⟨Z1335,(R Z4730 u127 127),Z1335,Z1335⟩,⟨Z2175,Z5700,Z2175,Z2175⟩,⟨(R u103 Z2832 103),Z7174,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4048 u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z5869,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3024,Z7533,Z3024,Z3024⟩⟩,⟨⟨(R u80 Z827 80),(R Z4187 u127 127),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1723,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2496 49),(R Z6412 u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z4567,Z1146,Z1146⟩,⟨(R u103 Z2016 103),(R Z5306 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2719 113),(R Z6861 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3818,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1370,(R (R Z4748 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2214,Z5736,Z2214,Z2214⟩,⟨(R u49 Z2902 49),(R Z7248 u98 98),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4079 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6036,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3059 64),(R (R (R Z7645 u24 24) u88 88) u98 98),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4239,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1811,(R (R Z5019 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2521 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u64 Z3288 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),Z4364,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,(R (R Z5047 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2578 49),(R (R Z6538 u98 98) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z4620 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2049,Z5545,Z2049,Z2049⟩,⟨Z2772,(R (R Z6973 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u80 Z381 80),Z3879,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1412,Z4856,Z1412,Z1412⟩,⟨Z2247,Z5786,Z2247,Z2247⟩,⟨Z2978,(R Z7356 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4111 u12 12) u76 76),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1554 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z6182,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3094,(R (R Z7678 u24 24) u88 88),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z4458,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5121,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z6644,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3715,Z286,Z286⟩,⟨Z1310,(R Z4708 u127 127),Z1310,Z1310⟩,⟨Z2151,Z5643,Z2151,Z2151⟩,⟨Z2792,(R (R Z7083 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z476,Z4012,Z476,Z476⟩,⟨(R u84 Z1454 84),(R Z4900 u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2282,(R Z5851 u127 127),Z2282,Z2282⟩,⟨Z2997,(R (R Z7506 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z806 80),Z4155,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,(R (R Z4986 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6350,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3202,(R Z7770 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z4534,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1947,Z5184,Z1947,Z1947⟩,⟨(R u84 Z2667 84),(R (R Z6823 u24 24) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z303,Z3761,Z303,Z303⟩,⟨Z1349,(R (R Z4734 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2184 u98 98),Z5710,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2848 64),Z7202,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z531,(R (R Z4054 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1491 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),(R (R Z5907 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3034,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4202,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R (R Z5006 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2508 113),(R Z6420 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z148,Z3614,Z148,Z148⟩,⟨Z1167,Z4583,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z5449,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2734,Z6887,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),Z3830,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1381,Z4759,Z1381,Z1381⟩,⟨Z2222,Z5743,Z2222,Z2222⟩,⟨(R u113 Z2928 113),(R Z7254 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4084 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R (R Z6054 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u64 Z3065 64),(R (R (R Z7649 u24 24) u88 88) u98 98),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z934,Z4246,Z934,Z934⟩,⟨Z1820,(R (R Z5024 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),Z4384,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1852,(R (R Z5051 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2589 49),(R Z6548 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z251,Z3674,Z251,Z251⟩,⟨(R u29 Z1255 29),(R Z4670 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5577,Z2083,Z2083⟩,⟨Z2776,(R (R Z6978 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨Z1420,Z4864,Z1420,Z1420⟩,⟨Z2254,Z5800,Z2254,Z2254⟩,⟨Z2984,Z7381,Z2984,Z2984⟩⟩,⟨⟨Z742,(R (R Z4115 u12 12) u76 76),Z742,Z742⟩,⟨(R u29 Z1564 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z6190,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3101 u128 128),(R Z7705 u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z4486,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5144,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2650 u20 20),(R (R Z6719 u24 24) u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z290,Z3722,Z290,Z290⟩,⟨Z1321,Z4716,Z1321,Z1321⟩,⟨Z2159,Z5659,Z2159,Z2159⟩,⟨(R Z2811 u39 39),Z7091,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z492,Z4030,Z492,Z492⟩,⟨(R u29 Z1470 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2292 u76 76),Z5860,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3005,(R (R Z7510 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z813 80),Z4170,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z4990 u12 12) u76 76) u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 Z2452 64),Z6358,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3208 u128 128),Z7785,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,Z4542,Z1128,Z1128⟩,⟨Z1970,Z5230,Z1970,Z1970⟩,⟨(R u84 Z2672 84),(R Z6842 u98 98),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z317,Z3774,Z317,Z317⟩,⟨Z1355,(R (R Z4739 u12 12) u76 76),Z1355,Z1355⟩,⟨(R Z2188 u98 98),(R Z5716 u127 127),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2863 u24 24),Z7224,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z550,(R (R Z4066 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1495 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u127 127),(R (R (R Z7633 u24 24) u88 88) u98 98),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R (R Z5010 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3619,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1173 u24 24),Z4594,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5476,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2749,Z6906,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z346 103),Z3847,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1385,Z4766,Z1385,Z1385⟩,⟨Z2230,Z5747,Z2230,Z2230⟩,⟨Z2942,Z7307,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4095 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),(R Z6064 u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3070 64),(R (R Z7657 u24 24) u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4252 u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1824,(R (R (R Z5028 u12 12) u76 76) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2531 49),(R (R Z6485 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z969 84),Z4334,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1829,(R (R Z5040 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z6506,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3637,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1191,Z4610,Z1191,Z1191⟩,⟨Z2042,Z5506,Z2042,Z2042⟩,⟨Z2762,(R (R Z6947 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,⟨Z1402,Z4829,Z1402,Z1402⟩,⟨Z2239,(R Z5752 u127 127),Z2239,Z2239⟩,⟨Z2962,(R (R Z7332 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4103 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),Z6106,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3081,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨(R u84 Z1035 84),Z4414,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R Z5056 u12 12) u76 76) u127 127),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2604 113),Z6578,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3690,Z267,Z267⟩,⟨(R u93 Z1287 93),Z4694,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5605,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2781,(R Z7011 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3976 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),Z4873,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2270,Z5808,Z2270,Z2270⟩,⟨Z2989,Z7498,Z2989,Z2989⟩⟩,⟨⟨Z750,Z4122,Z750,Z750⟩,⟨(R u29 Z1569 29),(R (R (R Z4978 u12 12) u76 76) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z6228,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7742 u98 98) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3506,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1083 93),(R Z4510 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1935,Z5159,Z1935,Z1935⟩,⟨Z2659,(R Z6769 u98 98),Z2659,Z2659⟩⟩,⟨⟨Z295,Z3737,Z295,Z295⟩,⟨Z1328,Z4724,Z1328,Z1328⟩,⟨Z2166,Z5675,Z2166,Z2166⟩,⟨Z2820,(R (R Z7111 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z506 u76 76),Z4040,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5866,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,(R Z7528 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4183,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4998 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6402 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),(R Z4550 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1975 u98 98),Z5298,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2708 113),(R Z6856 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z3799,Z332,Z332⟩,⟨Z1362,(R (R Z4745 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2210,(R Z5724 u127 127),Z2210,Z2210⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z7234 u24 24) u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4075 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,(R (R Z4928 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6008,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,(R (R Z7641 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R Z907 u20 20),Z4231,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1797 103),(R (R Z5016 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2517 113),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z4356,Z980,Z980⟩,⟨Z1833,(R (R Z5044 u12 12) u76 76),Z1833,Z1833⟩,⟨Z2575,Z6526,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3644,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1195 u88 88),Z4615,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,Z5527,Z2046,Z2046⟩,⟨Z2769,Z6955,Z2769,Z2769⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3876,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1409,Z4852,Z1409,Z1409⟩,⟨Z2243,Z5781,Z2243,Z2243⟩,⟨Z2973,(R (R Z7341 u24 24) u88 88),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4107 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),(R Z6140 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3088,(R (R Z7670 u24 24) u88 88),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),Z4442,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5099,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2614 113),(R Z6604 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,Z3708,Z282,Z282⟩,⟨Z1304,Z4702,Z1304,Z1304⟩,⟨Z2136,Z5619,Z2136,Z2136⟩,⟨Z2785,(R (R Z7056 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z465,Z3992,Z465,Z465⟩,⟨(R u84 Z1448 84),(R Z4897 u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2276,Z5844,Z2276,Z2276⟩,⟨Z2994,(R (R Z7503 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z758 80),Z4142,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6250,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,(R Z7748 u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4518,Z1114,Z1114⟩,⟨Z1943,Z5180,Z1943,Z1943⟩,⟨(R u84 Z2663 84),(R Z6810 u104 104),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z299,Z3756,Z299,Z299⟩,⟨Z1337,(R Z4731 u127 127),Z1337,Z1337⟩,⟨Z2178,(R Z5701 u127 127),Z2178,Z2178⟩,⟨(R Z2835 u127 127),Z7175,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z510,(R (R Z4050 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1488 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),(R Z5870 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3028,Z7546,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4188 u127 127),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1729,(R (R Z5002 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u49 Z2505 49),Z6414,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z4576,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2019 103),Z5310,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2720 113),Z6863,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3823,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1374,(R (R Z4749 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2217,(R Z5737 u127 127),Z2217,Z2217⟩,⟨Z2916,(R (R Z7249 u98 98) u104 104),Z2916,Z2916⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4080 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6048,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3060,(R (R (R Z7646 u24 24) u88 88) u98 98),Z3060,Z3060⟩⟩,⟨⟨(R u84 Z923 84),Z4240,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1815,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1815,Z1815⟩,⟨Z2522,(R (R Z6470 u24 24) u88 88),Z2522,Z2522⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),(R Z4366 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,(R (R Z5048 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z6540 u98 98) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),Z4654,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,(R Z5558 u127 127),Z2050,Z2050⟩,⟨Z2773,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z384 80),Z3880,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1413,Z4857,Z1413,Z1413⟩,⟨Z2248,(R Z5787 u127 127),Z2248,Z2248⟩,⟨Z2979,(R Z7362 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z722,(R (R Z4112 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1555 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),Z6184,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3098,(R (R Z7679 u24 24) u88 88),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4462,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5122,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z6656,Z2626,Z2626⟩⟩,⟨⟨Z287,Z3716,Z287,Z287⟩,⟨Z1315,Z4710,Z1315,Z1315⟩,⟨Z2156,Z5644,Z2156,Z2156⟩,⟨Z2796,(R Z7085 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z478,Z4016,Z478,Z478⟩,⟨(R u84 Z1457 84),Z4901,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2285,(R Z5852 u127 127),Z2285,Z2285⟩,⟨Z2998,(R (R Z7507 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z807 80),Z4156,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4987 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),Z6352,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3205 u128 128),(R Z7773 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),Z4536,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,(R Z5186 u127 127),Z1948,Z1948⟩,⟨Z2668,(R Z6839 u98 98),Z2668,Z2668⟩⟩,⟨⟨Z305,Z3763,Z305,Z305⟩,⟨Z1352,(R (R Z4736 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2185,Z5713,Z2185,Z2185⟩,⟨Z2852,(R (R Z7203 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4055 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z5966,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3035,(R (R Z7571 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4206,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5007 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3615,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1169 u24 24),Z4584,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2023 103),Z5460,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2744,(R (R Z6889 u24 24) u88 88),Z2744,Z2744⟩⟩,⟨⟨Z343,Z3835,Z343,Z343⟩,⟨Z1382,Z4761,Z1382,Z1382⟩,⟨Z2223,Z5744,Z2223,Z2223⟩,⟨(R u113 Z2933 113),(R Z7257 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4087 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),(R (R Z6055 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3066,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3066,Z3066⟩⟩,⟨⟨Z936,Z4247,Z936,Z936⟩,⟨Z1821,(R (R Z5025 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2527 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1025 84),Z4386,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1853,(R (R Z5052 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R Z6560 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨(R u29 Z1260 29),Z4682,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),Z5578,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,(R (R Z6979 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),Z3886,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1426,Z4865,Z1426,Z1426⟩,⟨Z2256,(R Z5801 u127 127),Z2256,Z2256⟩,⟨Z2985,(R (R Z7489 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4116 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2381,Z6192,Z2381,Z2381⟩,⟨(R Z3103 u128 128),(R (R Z7733 u98 98) u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4490,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z5145,Z1924,Z1924⟩,⟨(R Z2651 u20 20),(R (R Z6736 u24 24) u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z291,Z3724,Z291,Z291⟩,⟨Z1322,(R Z4718 u127 127),Z1322,Z1322⟩,⟨Z2160,Z5660,Z2160,Z2160⟩,⟨(R Z2812 u39 39),(R (R Z7095 u24 24) u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z495,Z4034,Z495,Z495⟩,⟨(R u29 Z1473 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u76 76),(R Z5861 u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3006,Z7515,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z817 80),Z4174,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4991 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z6360,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R Z7797 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z4543,Z1131,Z1131⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5234 u127 127),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u84 Z2673 84),(R Z6845 u98 98),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z322 u39 39),Z3793,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1356,(R (R Z4740 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2189,Z5718,Z2189,Z2189⟩,⟨Z2867,Z7225,Z2867,Z2867⟩⟩,⟨⟨Z551,(R (R Z4070 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1496 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R Z5990 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3048 u127 127),(R (R (R Z7635 u24 24) u88 88) u104 104),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z883,Z4218,Z883,Z883⟩,⟨(R Z1788 u39 39),(R (R (R Z5011 u12 12) u76 76) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),(R (R (R Z6454 u24 24) u88 88) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3620,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1174,Z4602,Z1174,Z1174⟩,⟨(R (R u103 Z2027 103) u104 104),Z5499,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2750,(R Z6909 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z347,Z3854,Z347,Z347⟩,⟨Z1386,(R Z4767 u127 127),Z1386,Z1386⟩,⟨Z2235,Z5748,Z2235,Z2235⟩,⟨Z2946,(R (R Z7308 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4096 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),(R Z6070 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3071 64),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4318,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,(R (R Z5036 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u49 Z2532 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30082 ok30082)
