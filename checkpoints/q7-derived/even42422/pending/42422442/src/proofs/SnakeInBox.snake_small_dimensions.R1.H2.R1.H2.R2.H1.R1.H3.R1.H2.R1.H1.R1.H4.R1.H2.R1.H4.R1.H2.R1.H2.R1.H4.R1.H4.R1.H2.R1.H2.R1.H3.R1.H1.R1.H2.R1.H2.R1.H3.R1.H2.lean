import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s15861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135006070465789996) (lf 57349) (lf 57349)) (node (lf 4362575917) (lf 13154222148) (lf 4362575917) (lf 4362575917)) (lf 134155788124324) (lf 548928)) (node (node (lf 1188989885118226436) (lf 1144037459110920256) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 963880284776317062) (lf 66528440393833) (lf 918833285130903604)) (node (node (lf 819742003734659206) (lf 1130511269615927332) (lf 819742003734659206) (lf 819742003734659206)) (lf 134704470204565) (lf 3473693) (lf 100059182383120)) (node (node (lf 11068316684945203691532) (lf 118756383326216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8389369933) (lf 3440993) (lf 12080234548))) (node (node (node (lf 1597575) (lf 1144052852273938476) (lf 1597575) (lf 1597575)) (node (lf 8523358271) (lf 966764) (lf 8523358271) (lf 8523358271)) (lf 1621361843598311496) (lf 15033983072)) (node (node (lf 85771370446980) (lf 1144037459110920270) (lf 85771370446980) (lf 85771370446980)) (lf 110514274869385) (lf 1024123) (lf 139648916504640)) (node (node (lf 12684861581) (lf 137999850242086) (lf 12684861581) (lf 12684861581)) (lf 8191327264458147414166) (lf 3391789) (lf 1144030862041055248)) (node (node (lf 134702322458773) (lf 107761669537806) (lf 134702322458773) (lf 134702322458773)) (lf 8523604055) (lf 3162487) (lf 16643981376))) (node (node (node (lf 13221568645) (lf 1135019264605519918) (lf 13221568645) (lf 13221568645)) (lf 581699) (lf 68727329300565) (lf 1008895937198424092)) (node (node (lf 9346855575561) (lf 1130522262853320712) (lf 9346855575561) (lf 9346855575561)) (lf 12249124504285601153036) (lf 2089213) (lf 1117009263874179139)) (node (node (lf 1835166) (lf 16845946950) (lf 1835166) (lf 1835166)) (lf 119311441764553) (lf 3522881) (lf 117658348077086)) (node (node (lf 855785096552530086) (lf 107762206408726) (lf 855785096552530086) (lf 855785096552530086)) (lf 1843421) (lf 3359103) (lf 16912449614))) (node (node (node (lf 4765048839) (lf 1116992771199713334) (lf 4765048839) (lf 4765048839)) (lf 125908377247941) (lf 9298276040563618382004) (lf 98966985670700)) (node (node (lf 117108525670533) (lf 137998239711246) (lf 117108525670533) (lf 117108525670533)) (lf 14430134419) (lf 3514795) (lf 12080021520)) (node (node (lf 10847144912192639614982) (lf 16845291624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 2056413) (lf 3424597) (lf 17046683692)) (node (node (lf 499739) (lf 7969822193439333613606) (lf 499739) (lf 499739)) (lf 1990851) (lf 138551552344080) (lf 139654889193596)))) (node (node (node (node (lf 548871) (lf 5235015724) (lf 548871) (lf 548871)) (node (lf 4094074909) (lf 13288407110) (lf 4094074909) (lf 4094074909)) (lf 7047274567) (lf 13691543628)) (node (node (lf 9597722763) (lf 9298122893429356281928) (lf 9597722763) (lf 9597722763)) (lf 1646665) (lf 66528440295481) (lf 1116991674574110772)) (node (node (lf 237595) (lf 16845668388) (lf 237595) (lf 237595)) (lf 9003002017000365523092) (lf 3408159) (lf 100059853537296)) (node (node (lf 11142328850567594852366) (lf 9127772168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 15101305037) (lf 3539297) (lf 139650057355316))) (node (node (node (lf 7158066364012550996100) (lf 1008906378532012078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8523341871) (lf 68726792478765) (lf 16912769148)) (node (node (lf 112160656171140) (lf 138005084799003) (lf 112160656171140) (lf 112160656171140)) (lf 110514207752328) (lf 2056435) (lf 1144024264971190339)) (node (node (lf 10551960982613777399830) (lf 1130511270958104632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 999917328870719638) (lf 3506479) (lf 10469621788)) (node (node (lf 9002839869819446395028) (lf 9530343438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101321431) (lf 3309943) (lf 123158724870216))) (node (node (node (lf 13221666949) (lf 918833285130879028) (lf 13221666949) (lf 13221666949)) (lf 1630403) (lf 139104664576213) (lf 89620801241118)) (node (node (lf 1204243) (lf 137997837058056) (lf 1204243) (lf 1204243)) (lf 990904631520952460) (lf 2072801) (lf 1135024766928781398)) (node (node (lf 352291) (lf 1130537660177088582) (lf 352291) (lf 352291)) (lf 136904298930389) (lf 3293509) (lf 139648580960286)) (node (node (lf 1515577) (lf 10067214358) (lf 1515577) (lf 1515577)) (lf 843843) (lf 3506559) (lf 136353669906516))) (node (node (node (lf 13355786375) (lf 1144024264971190336) (lf 13355786375) (lf 13355786375)) (lf 8412634141899923931268) (lf 69827109511283) (lf 117658683621420)) (node (node (lf 954862087049461892) (lf 1130504671472320532) (lf 954862087049461892) (lf 954862087049461892)) (lf 64327403610133) (lf 3293449) (lf 13690830864)) (node (node (lf 1368229) (lf 138005084815476) (lf 1368229) (lf 1368229)) (lf 1728715) (lf 3490135) (lf 13422362670)) (node (node (lf 1007679) (lf 11140956198) (lf 1007679) (lf 1007679)) (lf 7315726437) (lf 13087506460) (lf 9298077833243826683932)))) (node (node (node (node (lf 1106053) (lf 1144024264971190316) (lf 1106053) (lf 1106053)) (node (lf 8389107741) (lf 14496366680) (lf 8389107741) (lf 8389107741)) (lf 7986798631) (lf 1597518)) (node (node (lf 13624500363) (lf 1135019264605536332) (lf 13624500363) (lf 13624500363)) (lf 57730333745223) (lf 66528305946681) (lf 1135007172595253302)) (node (node (lf 1269907) (lf 1130537657895387172) (lf 1269907) (lf 1269907)) (lf 65426915254295) (lf 3227941) (lf 5235015696)) (node (node (lf 16308936883) (lf 118756651761676) (lf 16308936883) (lf 16308936883)) (lf 14832803997) (lf 3178857) (lf 138550679928886))) (node (node (node (lf 2483101701) (lf 112155286831150) (lf 2483101701) (lf 2483101701)) (lf 17114325151) (lf 69826438324271) (lf 17046683715)) (node (node (lf 43433863553039) (lf 1130485978969063432) (lf 43433863553039) (lf 43433863553039)) (lf 5302231115) (lf 14020088513050138345532) (lf 117658683621454)) (node (node (lf 12819095695) (lf 138001058168888) (lf 12819095695) (lf 12819095695)) (lf 66526963769431) (lf 3309881) (lf 139648446742556)) (node (node (lf 31339772698647) (lf 82473304375316) (lf 31339772698647) (lf 31339772698647)) (lf 17114587295) (lf 3219847) (lf 13690847308))) (node (node (node (lf 1543577607) (lf 9150485879449511854132) (lf 1543577607) (lf 1543577607)) (lf 55531042086981) (lf 136905641205973) (lf 954870333990141982)) (node (node (lf 1220629) (lf 1130537656284774412) (lf 1220629) (lf 1220629)) (lf 61028197523471) (lf 3219847) (lf 1144037463741677664)) (node (node (lf 1400995) (lf 1269864) (lf 1400995) (lf 1400995)) (lf 1117015867454554312) (lf 3293511) (lf 13422362668)) (node (node (lf 66524816023605) (lf 107763145932836) (lf 66524816023605) (lf 66524816023605)) (lf 1925349) (lf 1597456) (lf 136353804124246))) (node (node (node (lf 13355901063) (lf 1135019264605519936) (lf 13355901063) (lf 13355901063)) (lf 47834058006599) (lf 66528440148023) (lf 139648916504620)) (node (node (lf 10256777044238822162438) (lf 137998642364436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 102762974726248130400518164) (lf 3522833) (lf 15033171984)) (node (node (lf 1515685) (lf 6124994647185017716744) (lf 1515685) (lf 1515685)) (lf 1810525) (lf 3342681) (lf 14362001454)) (node (node (lf 2056381) (lf 12348883000) (lf 2056381) (lf 2056381)) (lf 7852630117) (lf 376867) (lf 1116979577059917854)))) (node (node (node (node (lf 1597573) (lf 139646433083436) (lf 1597573) (lf 1597573)) (node (lf 1564735) (lf 16375513192) (lf 1564735) (lf 1564735)) (lf 13282196222757368004680) (lf 14362001475)) (node (node (lf 42334217707533) (lf 9372081008709192351820) (lf 42334217707533) (lf 42334217707533)) (lf 48933166948361) (lf 136905641107641) (lf 116559171977280)) (node (node (lf 10478164998020038606860) (lf 1130512369261789222) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 119311441649815) (lf 3211559) (lf 1117004865827602448)) (node (node (lf 64325255864357) (lf 82472901722126) (lf 64325255864357) (lf 64325255864357)) (lf 6510338135) (lf 3342697) (lf 639040))) (node (node (node (lf 4630683653) (lf 138546787123246) (lf 4630683653) (lf 4630683653)) (lf 175926223028284) (lf 1126034063570387122) (lf 810737553593761820)) (node (node (lf 86871016292486) (lf 1130511267736879112) (lf 86871016292486) (lf 86871016292486)) (lf 1053954476615417994) (lf 14093884496544902398014) (lf 138551552344142)) (node (node (lf 15100797085) (lf 138001058283576) (lf 15100797085) (lf 15100797085)) (lf 66526963769417) (lf 3375425) (lf 109961766567966)) (node (node (lf 65425170161703) (lf 7305658333195195957270) (lf 65425170161703) (lf 65425170161703)) (lf 193520556818524) (lf 3441021) (lf 14227767374))) (node (node (node (lf 2617368583) (lf 1144014369366474806) (lf 2617368583) (lf 2617368583)) (lf 117111747322053) (lf 139104664330421) (lf 1135014319085289502)) (node (node (lf 99516339626131) (lf 1130493675953225742) (lf 99516339626131) (lf 99516339626131)) (lf 5704933395) (lf 3350935) (lf 10469212176)) (node (node (lf 10773348927598900822020) (lf 138003205652568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 104576584825608356753915930) (lf 3359055) (lf 14362001452)) (node (node (lf 16711622839) (lf 11006738468) (lf 16711622839) (lf 16711622839)) (lf 1925351) (lf 10939383824) (lf 138553498501216))) (node (node (node (lf 1188959098322862084) (lf 136347495546944) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 127008023060679) (lf 69826975031351) (lf 123156241842222)) (node (node (lf 100615985488007) (lf 1130522263792844822) (lf 100615985488007) (lf 100615985488007)) (lf 119311307415701) (lf 3277079) (lf 86865713807376)) (node (node (lf 3154485291) (lf 7305658325498614562824) (lf 3154485291) (lf 3154485291)) (lf 6510321693) (lf 3539291) (lf 17046683694)) (node (node (lf 2056371) (lf 108864805060676) (lf 2056371) (lf 2056371)) (lf 6778560549) (lf 13087703092) (lf 100059182383148))))) (node (node (node (node (node (lf 155653) (lf 900819985864507436) (lf 155653) (lf 155653)) (node (lf 4362575901) (lf 134153572876356) (lf 4362575901) (lf 4362575901)) (lf 1892455) (lf 1597504)) (node (node (lf 13490004103) (lf 1144052852273938496) (lf 13490004103) (lf 13490004103)) (lf 1035937878814244998) (lf 66528440393817) (lf 98966985883700)) (node (node (lf 963857191810515078) (lf 891802896575283236) (lf 963857191810515078) (lf 963857191810515078)) (lf 9003002018649834406084) (lf 3490077) (lf 4295344144)) (node (node (lf 11068532865973856059404) (lf 9127657480) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6241755165) (lf 3473761) (lf 123157382692916))) (node (node (node (lf 1204363) (lf 98960341893166) (lf 1204363) (lf 1204363)) (node (lf 4228309039) (lf 118754504409176) (lf 4228309039) (lf 4228309039)) (lf 1621361843598295112) (lf 16644333688)) (node (node (lf 918820095354028164) (lf 1144052852273938510) (lf 918820095354028164) (lf 918820095354028164)) (lf 119310502125705) (lf 1040507) (lf 109956397858883)) (node (node (lf 14832345229) (lf 137999850258470) (lf 14832345229) (lf 14832345229)) (lf 999917878962176150) (lf 3457325) (lf 10469343260)) (node (node (lf 6936804533563976614036) (lf 108861181181966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523604047) (lf 3211639) (lf 16912449600))) (node (node (node (lf 10000375941) (lf 1135023662652096558) (lf 10000375941) (lf 10000375941)) (lf 614467) (lf 68727329169461) (lf 1116982328255512604)) (node (node (lf 149534722342924) (lf 137997836943368) (lf 149534722342924) (lf 149534722342924)) (lf 112713566560397) (lf 2089209) (lf 1135023667417153620)) (node (node (lf 1835164) (lf 1130522267014070342) (lf 1835164) (lf 1835164)) (lf 136903762043093) (lf 3547567) (lf 123155906297886)) (node (node (lf 855785096552530070) (lf 108861718052886) (lf 855785096552530070) (lf 855785096552530070)) (lf 1843417) (lf 3383707) (lf 17046683726))) (node (node (node (lf 9597689991) (lf 1144014369366589494) (lf 9597689991) (lf 9597689991)) (lf 117111747289221) (lf 9150688575524852891828) (lf 10939269164)) (node (node (lf 117110136348821) (lf 1130485979774369812) (lf 117110136348821) (lf 117110136348821)) (lf 1744981) (lf 3547567) (lf 12214255632)) (node (node (lf 12282290311) (lf 138005084799084) (lf 12282290311) (lf 12282290311)) (lf 1827027) (lf 3359063) (lf 12080021550)) (node (node (lf 1007677) (lf 107763280150566) (lf 1007677) (lf 1007677)) (lf 1990819) (lf 139648916504592) (lf 954848888547033116)))) (node (node (node (node (lf 286739) (lf 123151745286188) (lf 286739) (lf 286739)) (node (lf 8389107765) (lf 13288439878) (lf 8389107765) (lf 8389107765)) (lf 7047274535) (lf 13690830915)) (node (node (lf 11476770955) (lf 9371909869724328706120) (lf 11476770955) (lf 11476770955)) (lf 48933166964805) (lf 66528440164409) (lf 100066497396790)) (node (node (lf 253979) (lf 1130522264732368932) (lf 253979) (lf 253979)) (lf 1761367) (lf 3473695) (lf 918834384642424848)) (node (node (lf 1466419) (lf 78074720927756) (lf 1466419) (lf 1466419)) (lf 15101304989) (lf 3195235) (lf 12214337590))) (node (node (node (lf 1089541) (lf 1116992771199516718) (lf 1089541) (lf 1089541)) (lf 8523341855) (lf 68726792233005) (lf 16912449603)) (node (node (lf 1171471) (lf 1130480481410842632) (lf 1171471) (lf 1171471)) (lf 118760746303624) (lf 2056427) (lf 954875276826345539)) (node (node (lf 10551960982613777399822) (lf 1130512370469748792) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1777753) (lf 3522863) (lf 117658213859356)) (node (node (lf 9002857884217955877012) (lf 9530359822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101321375) (lf 3342711) (lf 136352864600136))) (node (node (node (lf 13221798021) (lf 98961281515572) (lf 13221798021) (lf 13221798021)) (lf 1663171) (lf 134706483601589) (lf 878300893987373086)) (node (node (lf 1543675923) (lf 1130494775330652172) (lf 1543675923) (lf 1543675923)) (lf 112713499443340) (lf 2040033) (lf 1117015863829921888)) (node (node (lf 417827) (lf 138001997807686) (lf 417827) (lf 417827)) (lf 1117015867454570708) (lf 3342661) (lf 376876)) (node (node (lf 35737953558581) (lf 10067296278) (lf 35737953558581) (lf 35737953558581)) (lf 942147) (lf 3539327) (lf 138552693194836))) (node (node (node (lf 10134610055) (lf 112155421147200) (lf 10134610055) (lf 10134610055)) (lf 8412670170696942895236) (lf 66528440377399) (lf 123156241842220)) (node (node (lf 1237015) (lf 1130512368053829652) (lf 1237015) (lf 1237015)) (lf 64327135043605) (lf 3326217) (lf 638992)) (node (node (lf 1515687) (lf 76974940848136) (lf 1515687) (lf 1515687)) (lf 2056403) (lf 3178841) (lf 13690830894)) (node (node (lf 94905178124558540946620442) (lf 107764488110136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852597349) (lf 10603749406) (lf 1144000075715428380)))) (node (node (node (node (lf 1138821) (lf 123151745400876) (lf 1138821) (lf 1138821)) (node (lf 12685058205) (lf 14496399448) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 14228414548)) (node (node (lf 1155085) (lf 1144026463994495052) (lf 1155085) (lf 1155085)) (lf 48933166964745) (lf 66527500640313) (lf 1144014371850010678)) (node (node (lf 1269899) (lf 137999716106276) (lf 1269899) (lf 1269899)) (lf 65426780905495) (lf 3309861) (lf 116553870213136)) (node (node (lf 8929043885775664726162) (lf 9396092940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16980353229) (lf 3211625) (lf 139650191573046))) (node (node (node (lf 4630585349) (lf 5235015726) (lf 4630585349) (lf 4630585349)) (lf 1441187619047702584) (lf 69826438094895) (lf 17047249022)) (node (node (lf 43432789794827) (lf 1130493675550572552) (lf 43432789794827) (lf 43432789794827)) (lf 15772262603) (lf 114852565098911132447113276) (lf 123156241842254)) (node (node (lf 14966579343) (lf 138001058201656) (lf 14966579343) (lf 14966579343)) (lf 66526426882121) (lf 3359035) (lf 10603560990)) (node (node (lf 65424767508519) (lf 90169885884436) (lf 65424767508519) (lf 65424767508519)) (lf 1843297) (lf 3375485) (lf 123158993305676))) (node (node (node (lf 2617319431) (lf 9298059832039456702516) (lf 2617319431) (lf 2617319431)) (lf 46734412128261) (lf 136905641205941) (lf 1008895937332641822)) (node (node (lf 46732801187861) (lf 137998105493516) (lf 46732801187861) (lf 46732801187861)) (lf 12322848423038629232654) (lf 3285391) (lf 1135043458626453624)) (node (node (lf 1466531) (lf 2056296) (lf 1466531) (lf 1466531)) (lf 778333) (lf 3342663) (lf 13690830892)) (node (node (lf 1405189058262908980) (lf 108862657576996) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 1990885) (lf 89620801110032) (lf 138552827412566))) (node (node (node (lf 13356032135) (lf 1144026463994478656) (lf 13356032135) (lf 13356032135)) (lf 98531217821735768226848834) (lf 69826975260759) (lf 98966985670702)) (node (node (lf 100615985488019) (lf 1130494776001740822) (lf 100615985488019) (lf 100615985488019)) (lf 134704470319301) (lf 3293461) (lf 16643981328)) (node (node (lf 1351817) (lf 7305586267904576503816) (lf 1351817) (lf 1351817)) (lf 6510321749) (lf 3359067) (lf 15033172014)) (node (node (lf 1564851) (lf 12348932152) (lf 1564851) (lf 1564851)) (lf 7315693605) (lf 1335342) (lf 1144001175226794014)))) (node (node (node (node (lf 1138823) (lf 1144030862041055276) (lf 1138823) (lf 1138823)) (node (lf 4362592311) (lf 966760) (lf 4362592311) (lf 4362592311)) (lf 1621361843598311524) (lf 14362894422)) (node (node (lf 42334217805837) (lf 1135023662652096590) (lf 42334217805837) (lf 42334217805837)) (lf 57729259970569) (lf 16711884985) (lf 123156241842240)) (node (node (lf 85837127663780156267462668) (lf 11141341222) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 118211661586583) (lf 3260711) (lf 1135019264605519888)) (node (node (lf 64325255864341) (lf 90169483231246) (lf 64325255864341) (lf 64325255864341)) (lf 6510338127) (lf 3244397) (lf 14227767360))) (node (node (node (lf 4630814725) (lf 139646432968750) (lf 4630814725) (lf 4630814725)) (lf 175926223028280) (lf 2007157) (lf 89620667170844)) (node (node (lf 9597698182) (lf 1130512367248523272) (lf 9597698182) (lf 9597698182)) (lf 1679437) (lf 14093884496544365527102) (lf 139648916504654)) (node (node (lf 1294492) (lf 1130512371275055172) (lf 1294492) (lf 1294492)) (lf 103972048137830297584173128) (lf 3408193) (lf 112160789856286)) (node (node (lf 65424633159703) (lf 91269531746326) (lf 65424633159703) (lf 65424633159703)) (lf 193520556818520) (lf 3473789) (lf 14362001486))) (node (node (node (lf 4764852231) (lf 7527172402059630149686) (lf 4764852231) (lf 4764852231)) (lf 112713432342661) (lf 134705544077493) (lf 1144003926154002462)) (node (node (lf 117108525670547) (lf 1130494775464869902) (lf 117108525670547) (lf 117108525670547)) (lf 14430150867) (lf 3416479) (lf 10603446288)) (node (node (lf 12148056197) (lf 138003205685336) (lf 12148056197) (lf 12148056197)) (lf 1827037) (lf 3457359) (lf 15033172012)) (node (node (lf 16711622837) (lf 11006754852) (lf 16711622837) (lf 16711622837)) (lf 1990887) (lf 117658683621392) (lf 139653010145376))) (node (node (node (lf 9740205138888510980100) (lf 138546787237952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 118210990497927) (lf 113039213253971786519593014) (lf 136350381572142)) (node (node (lf 118208171532423) (lf 1130537656955863062) (lf 118208171532423) (lf 118208171532423)) (lf 134704738771093) (lf 3293463) (lf 4295327760)) (node (node (lf 7181017131) (lf 101164197019656) (lf 7181017131) (lf 7181017131)) (lf 6241820749) (lf 3318163) (lf 100067638165556)) (node (node (lf 9224227824150015983770) (lf 7969885260326791331908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547845) (lf 12215148598) (lf 4295344172))))) (node (node (node (node (node (lf 155655) (lf 100060793061420) (lf 155655) (lf 155655)) (node (lf 8389140541) (lf 972885278631592004) (lf 8389140541) (lf 8389140541)) (lf 7449944167) (lf 13422362691)) (node (node (lf 13490004101) (lf 1144024264971239496) (lf 13490004101) (lf 13490004101)) (lf 8486466154191170060422) (lf 66528440393785) (lf 954862087988478004)) (node (node (lf 963870385950048390) (lf 1130512369127571492) (lf 963870385950048390) (lf 963870385950048390)) (lf 8117540287063797563540) (lf 3522845) (lf 116553870065680)) (node (node (lf 61026049810471) (lf 9127690248) (lf 61026049810471) (lf 61026049810471)) (lf 8389369885) (lf 3490145) (lf 136351522422836))) (node (node (node (lf 1335435) (lf 100059853537326) (lf 1335435) (lf 1335435)) (lf 8523341879) (lf 7449976939) (lf 16643981379)) (node (node (lf 112159649513604) (lf 9372081013107238862932) (lf 112159649513604) (lf 112159649513604)) (lf 119310502109321) (lf 2072827) (lf 963880284506996808)) (node (node (lf 8117414155484147122316) (lf 1130537658029604902) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 972895731106496662) (lf 3506477) (lf 10469359644)) (node (node (lf 9002857885867424759972) (lf 118756785979406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6375989279) (lf 3252619) (lf 17046683712))) (node (node (node (lf 13221601413) (lf 7379517383576880857140) (lf 13221601413) (lf 13221601413)) (lf 680003) (lf 136905641320661) (lf 1144003926019784732)) (node (node (lf 149534722342920) (lf 137997836976136) (lf 149534722342920) (lf 149534722342920)) (lf 121509793800333) (lf 2089185) (lf 1117010366271782998)) (node (node (lf 303139) (lf 138001997692998) (lf 303139) (lf 303139)) (lf 136903762043081) (lf 3178821) (lf 136350046027806)) (node (node (lf 828762948696850582) (lf 118757322850326) (lf 828762948696850582) (lf 828762948696850582)) (lf 843877) (lf 3408255) (lf 117661971955796))) (node (node (node (lf 10134560903) (lf 9371954895824997842998) (lf 10134560903) (lf 10134560903)) (lf 8412670172896167502018) (lf 9298262528114529304756) (lf 116559171977260)) (node (node (lf 810733704834072708) (lf 1130493676355878932) (lf 810733704834072708) (lf 810733704834072708)) (lf 64327403610181) (lf 3178761) (lf 524304)) (node (node (lf 15503646887) (lf 138005084799086) (lf 15503646887) (lf 15503646887)) (lf 1827019) (lf 3408215) (lf 12214255662)) (node (node (lf 516139) (lf 108862791794726) (lf 516139) (lf 516139)) (lf 8929278100447367282850) (lf 10940022812) (lf 7379517370382741323804)))) (node (node (node (node (lf 548883) (lf 139646432968748) (lf 548883) (lf 548883)) (node (lf 4094009373) (lf 13288521798) (lf 4094009373) (lf 4094009373)) (lf 7986864231) (lf 1335374)) (node (node (lf 13624254603) (lf 9372062992111659581512) (lf 13624254603) (lf 13624254603)) (lf 57729259987013) (lf 66528306077785) (lf 963870386754863158)) (node (node (lf 1286299) (lf 137999716024356) (lf 1286299) (lf 1286299)) (lf 65426915254343) (lf 3490079) (lf 1116992771199516688)) (node (node (lf 12282405043) (lf 90169349013516) (lf 12282405043) (lf 12282405043)) (lf 14832804045) (lf 3228003) (lf 12214452278))) (node (node (node (lf 872488965) (lf 1144014369366392878) (lf 872488965) (lf 872488965)) (lf 12819292319) (lf 13429720636300764741676) (lf 16913031292)) (node (node (lf 25840603766799) (lf 1130481580922486792) (lf 25840603766799) (lf 25840603766799)) (lf 118760746287240) (lf 2072701) (lf 1117004865827602499)) (node (node (lf 10671546511) (lf 16845832248) (lf 10671546511) (lf 10671546511)) (lf 53332287348821) (lf 3178809) (lf 136349911810076)) (node (node (lf 9002857885867424645268) (lf 134149948997646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 17114587351) (lf 3449251) (lf 138551887888456))) (node (node (node (lf 1105927) (lf 7896107282434980642868) (lf 1105927) (lf 1105927)) (lf 1728707) (lf 139104933028053) (lf 89620801388574)) (node (node (lf 10134659219) (lf 1130504670935449612) (lf 10134659219) (lf 10134659219)) (lf 120960038027404) (lf 139654890193120) (lf 1135030262339436640)) (node (node (lf 1351843) (lf 14496784472) (lf 1351843) (lf 1351843)) (lf 1117012018962530504) (lf 3162439) (lf 12080021548)) (node (node (lf 66524279136309) (lf 91270471270436) (lf 66524279136309) (lf 66524279136309)) (lf 106994141370981130044981282) (lf 1335312) (lf 139652204838996))) (node (node (node (lf 13355835527) (lf 954875276826345536) (lf 13355835527) (lf 13355835527)) (lf 8412670172895966150788) (lf 69827109511255) (lf 123158389325868)) (node (node (lf 10256632915856606773254) (lf 1130522263658627092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 102762974726248130400632900) (lf 3457297) (lf 14227767312)) (node (node (lf 1368201) (lf 78074452492296) (lf 1368201) (lf 1368201)) (lf 2056395) (lf 3211609) (lf 639022)) (node (node (lf 1564861) (lf 108863999754296) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 13087522846) (lf 9371900838335818137628)))) (node (node (node (node (lf 1204357) (lf 136347495546924) (lf 1204357) (lf 1204357)) (node (lf 16980091061) (lf 14496481368) (lf 16980091061) (lf 16980091061)) (lf 15503777959) (lf 14227767363)) (node (node (lf 24740957921293) (lf 9298113888429124780108) (lf 24740957921293) (lf 24740957921293)) (lf 57729259986953) (lf 16712114393) (lf 109955995164736)) (node (node (lf 1286173) (lf 1130504672680280102) (lf 1286173) (lf 1286173)) (lf 103367511432038939215151174) (lf 3326245) (lf 138546787123216)) (node (node (lf 1482805) (lf 9396207628) (lf 1482805) (lf 1482805)) (lf 14832738461) (lf 3260777) (lf 13422362688))) (node (node (node (lf 2483134469) (lf 116553870213166) (lf 2483134469) (lf 2483134469)) (lf 1441187619047702584) (lf 1990771) (lf 89620667007004)) (node (node (lf 43433863667727) (lf 1130494775062216712) (lf 43433863667727) (lf 43433863667727)) (lf 13758980235) (lf 1139548161054572732) (lf 136350381572174)) (node (node (lf 14966841503) (lf 138001058218040) (lf 14966841503) (lf 14966841503)) (lf 53332287332425) (lf 3391803) (lf 10603577374)) (node (node (lf 65424767508503) (lf 9932996628) (lf 65424767508503) (lf 65424767508503)) (lf 1585320401457348696) (lf 3391869) (lf 138552156323916))) (node (node (node (lf 4764803079) (lf 9371846808334429126708) (lf 4764803079) (lf 4764803079)) (lf 97926681079912863791333380) (lf 136905641074869) (lf 1116999920575774750)) (node (node (lf 10182836931262867980292) (lf 1130484879860072462) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12322920488879339945998) (lf 3293443) (lf 1144050655733727352)) (node (node (lf 1351717) (lf 2056302) (lf 1351717) (lf 1351717)) (lf 761931) (lf 3391821) (lf 639020)) (node (node (lf 12416639157) (lf 118758262374436) (lf 12416639157) (lf 12416639157)) (lf 1876163) (lf 10939121680) (lf 139652339056726))) (node (node (node (lf 1122313) (lf 116553870327872) (lf 1122313) (lf 1122313)) (lf 98531217785703672605851654) (lf 69826975260727) (lf 10939269166)) (node (node (lf 118208171532435) (lf 1130504671606538262) (lf 118208171532435) (lf 118208171532435)) (lf 117112149942421) (lf 3326229) (lf 16912449552)) (node (node (lf 1515657) (lf 82472499068936) (lf 1515657) (lf 1515657)) (lf 6510321741) (lf 3391835) (lf 16643981358)) (node (node (lf 1564843) (lf 12348997688) (lf 1564843) (lf 1564843)) (lf 7852564549) (lf 12080930868) (lf 1116979577060179998)))) (node (node (node (node (lf 1204359) (lf 1135030259721961516) (lf 1204359) (lf 1204359)) (node (lf 4362592303) (lf 901228) (lf 4362592303) (lf 4362592303)) (lf 1621353597059760200) (lf 15033720928)) (node (node (lf 112710479093899) (lf 1144030862041055310) (lf 112710479093899) (lf 112710479093899)) (lf 57730333745161) (lf 136905573990584) (lf 136350381572160)) (node (node (lf 10537312397) (lf 16845684774) (lf 10537312397) (lf 10537312397)) (lf 122609976533143) (lf 3309863) (lf 1144026463994478608)) (node (node (lf 64324987297813) (lf 91268994875406) (lf 64324987297813) (lf 64324987297813)) (lf 8523620447) (lf 3285391) (lf 14362001472))) (node (node (node (lf 9463472261) (lf 963880277192015918) (lf 9463472261) (lf 9463472261)) (lf 175926223011896) (lf 68727597867093) (lf 89620667285532)) (node (node (lf 10604372106) (lf 10402988040) (lf 10604372106) (lf 10604372106)) (lf 59928551661581) (lf 140204511576254) (lf 1008922875703066708)) (node (node (lf 15033680028) (lf 16845930564) (lf 15033680028) (lf 15033680028)) (lf 12691900403601495457864) (lf 3473729) (lf 10603839518)) (node (node (lf 101717107859607) (lf 101165136543766) (lf 101717107859607) (lf 101717107859607)) (lf 193520556802136) (lf 3506557) (lf 15033172046))) (node (node (node (lf 2617434119) (lf 7822320307239519846454) (lf 2617434119) (lf 2617434119)) (lf 125908377215173) (lf 9298276040563618513108) (lf 3087368227)) (node (node (lf 117110136283283) (lf 1130504671069667342) (lf 117110136283283) (lf 117110136283283)) (lf 14295916691) (lf 3449251) (lf 360464)) (node (node (lf 1026919682161262724) (lf 1130537661385048152) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1810643) (lf 3539279) (lf 16643981356)) (node (node (lf 136351858475188) (lf 134151425392676) (lf 136351858475188) (lf 136351858475188)) (lf 1892515) (lf 123156241842192) (lf 138555109113976))) (node (node (node (lf 1188989884648439812) (lf 139646433083456) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 127008023044231) (lf 113038991888536552793096246) (lf 138549404860462)) (node (node (lf 118209782210711) (lf 137998776582166) (lf 118209782210711) (lf 118209782210711)) (lf 134705007206597) (lf 3326231) (lf 112155286667280)) (node (node (lf 15771984011) (lf 107761266884616) (lf 15771984011) (lf 15771984011)) (lf 8389369941) (lf 3375457) (lf 12080119860)) (node (node (lf 1548349) (lf 118760409858116) (lf 1548349) (lf 1548349)) (lf 16443547813) (lf 12214362166) (lf 116553870065708))))) (node (node (node (node (node (lf 286727) (lf 112155286831148) (lf 286727) (lf 286727)) (node (lf 4094074925) (lf 118760544075846) (lf 4094074925) (lf 4094074925)) (lf 7986815079) (lf 13423370312)) (node (node (lf 109960357789828) (lf 9150548940839411433544) (lf 109960357789828) (lf 109960357789828)) (lf 1035945575395639430) (lf 66528440295513) (lf 1008905283517022260)) (node (node (lf 7896026205551422750854) (lf 11007123492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9003002018649834406036) (lf 3359007) (lf 136347495284752)) (node (node (lf 61026049777679) (lf 134149546344456) (lf 61026049777679) (lf 61026049777679)) (lf 15101305045) (lf 3514795) (lf 138550545711156))) (node (node (node (lf 1335443) (lf 918834384642424878) (lf 1335443) (lf 1335443)) (lf 4228243487) (lf 137454725709994) (lf 16644595832)) (node (node (lf 112160656171146) (lf 9372081019704308629600) (lf 112160656171146) (lf 112160656171146)) (lf 118760746303684) (lf 2089211) (lf 1135017065582231619)) (node (node (lf 1302559) (lf 137999850324006) (lf 1302559) (lf 1302559)) (lf 999917878962077846) (lf 3457327) (lf 109961632350236)) (node (node (lf 9002857885867424759956) (lf 9530310670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523603999) (lf 3277175) (lf 13422411848))) (node (node (node (lf 11074183301) (lf 900818886352961588) (lf 11074183301) (lf 11074183301)) (lf 1614019) (lf 136905641320629) (lf 89620801224734)) (node (node (lf 149534722326536) (lf 1130537656016338952) (lf 149534722326536) (lf 149534722326536)) (lf 120960038027460) (lf 2072825) (lf 1135024764781297750)) (node (node (lf 319523) (lf 138001997725766) (lf 319523) (lf 319523)) (lf 123709622493385) (lf 3195205) (lf 138549069316126)) (node (node (lf 855785096552431766) (lf 10067181590) (lf 855785096552431766) (lf 855785096552431766)) (lf 942181) (lf 3473791) (lf 123159530176596))) (node (node (node (lf 11208302727) (lf 109956397858880) (lf 11208302727) (lf 11208302727)) (lf 7822338331541218279556) (lf 9298276040562678857908) (lf 116553870237740)) (node (node (lf 954848892909928580) (lf 1130494775867523092) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933972254741) (lf 3211529) (lf 13422362640)) (node (node (lf 1035927981061849222) (lf 16845291630) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 2056415) (lf 3424599) (lf 524334)) (node (node (lf 516123) (lf 118758396592166) (lf 516123) (lf 516123)) (lf 1876069) (lf 10469531676) (lf 918820090991345692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135017065582231596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8389107757) (lf 972886378143219782) (lf 8389107757) (lf 8389107757)) (lf 7986798663) (lf 639043)) (node (node (lf 13624270987) (lf 9372081006510169096264) (lf 13624270987) (lf 13624270987)) (lf 40136939708425) (lf 66528306077753) (lf 1116992774085738550)) (node (node (lf 1302683) (lf 137999716040740) (lf 1302683) (lf 1302683)) (lf 48934106488855) (lf 3195173) (lf 112155286831120)) (node (node (lf 12148170899) (lf 101164465455116) (lf 12148170899) (lf 12148170899)) (lf 16980353237) (lf 3309923) (lf 136351656640566))) (node (node (node (lf 1409359877) (lf 109955995140142) (lf 1409359877) (lf 1409359877)) (lf 17114325175) (lf 69826438324303) (lf 17046986878)) (node (node (lf 43432789811215) (lf 1130484879457419272) (lf 43432789811215) (lf 43432789811215)) (lf 1663051) (lf 14020088513050675216444) (lf 1135019269370642508)) (node (node (lf 12819095703) (lf 1130522266074546232) (lf 12819095703) (lf 12819095703)) (lf 66526426882133) (lf 3277113) (lf 138548935098396)) (node (node (lf 1499191) (lf 9530425358) (lf 1499191) (lf 1499191)) (lf 14967038111) (lf 3187075) (lf 139651399532616))) (node (node (node (lf 1006706695) (lf 8265042163909842763828) (lf 1006706695) (lf 1006706695)) (lf 46734412161093) (lf 139104933028021) (lf 89620801503262)) (node (node (lf 7748434236364146507923) (lf 1130512367516958732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 120960037978252) (lf 3187075) (lf 1144037461594194016)) (node (node (lf 1368227) (lf 16846094424) (lf 1368227) (lf 1368227)) (lf 1117015867454570696) (lf 3260743) (lf 524332)) (node (node (lf 66524816023607) (lf 101166076067876) (lf 66524816023607) (lf 66524816023607)) (lf 1892581) (lf 548880) (lf 123159664394326))) (node (node (node (lf 11208417415) (lf 1117004865827602496) (lf 11208417415) (lf 11208417415)) (lf 1630279) (lf 69827109511223) (lf 138549404860460)) (node (node (lf 10256777031044682629126) (lf 1130537656821645332) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 102762089264516544363790356) (lf 3490065) (lf 14362001424)) (node (node (lf 12416508041) (lf 81372987424776) (lf 12416508041) (lf 12416508041)) (lf 9224371956932425629850) (lf 3277145) (lf 14227767342)) (node (node (lf 1548467) (lf 118759604551736) (lf 1548467) (lf 1548467)) (lf 7047258149) (lf 1335340) (lf 9372080982320913285148)))) (node (node (node (node (lf 1335429) (lf 138546787237932) (lf 1335429) (lf 1335429)) (node (lf 16980091037) (lf 884840) (lf 16980091037) (lf 16980091037)) (lf 15503769766) (lf 14228676692)) (node (node (lf 42333143965709) (lf 9371954907919625748556) (lf 42333143965709) (lf 42333143965709)) (lf 57730333745221) (lf 16712114361) (lf 10939383872)) (node (node (lf 10478164998020038606868) (lf 1130511269750145062) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 103366625961301253300994070) (lf 3162407) (lf 139646432968720)) (node (node (lf 31339638464533) (lf 81373390077966) (lf 31339638464533) (lf 31339638464533)) (lf 16980353181) (lf 3309929) (lf 13690830912))) (node (node (node (lf 2483200005) (lf 136347495432238) (lf 2483200005) (lf 2483200005)) (lf 1441187619047702584) (lf 7986913395) (lf 89620667023388)) (node (node (lf 86871016292486) (lf 1130504670667014152) (lf 86871016292486) (lf 86871016292486)) (lf 15772246155) (lf 2089087) (lf 138549404860494)) (node (node (lf 8191210140077751713934) (lf 1130537659237564472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66526963769429) (lf 3350935) (lf 10603724830)) (node (node (lf 65424633258023) (lf 90170020102166) (lf 65424633258023) (lf 65424633258023)) (lf 1585320401457348696) (lf 3416479) (lf 139651667968076))) (node (node (node (lf 1543626759) (lf 100060793143350) (lf 1543626759) (lf 1543626759)) (lf 97926681115941660810297348) (lf 139104664461525) (lf 1134996726899245086)) (node (node (lf 10182981059645083369476) (lf 1130485979371716622) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 5839167571) (lf 3318163) (lf 1144052854756982908)) (node (node (lf 10773348923200854310916) (lf 2056310) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 761883) (lf 3490125) (lf 14227767340)) (node (node (lf 136901614297269) (lf 11006705700) (lf 136901614297269) (lf 136901614297269)) (lf 1876131) (lf 10939269136) (lf 136354475212896))) (node (node (node (lf 40133315338247) (lf 123151745400896) (lf 40133315338247) (lf 40133315338247)) (lf 98531217821732469624815622) (lf 69826975162455) (lf 10939383854)) (node (node (lf 118209782145171) (lf 1130511268676403222) (lf 118209782145171) (lf 118209782145171)) (lf 134704738771141) (lf 3162391) (lf 17046683664)) (node (node (lf 101166211170440) (lf 90169080578056) (lf 101166211170440) (lf 101166211170440)) (lf 8389402717) (lf 3440987) (lf 16912449582)) (node (node (lf 2056383) (lf 972878682501349432) (lf 2056383) (lf 2056383)) (lf 7852564517) (lf 12080144436) (lf 9372062969021915398174)))) (node (node (node (node (lf 1335431) (lf 1144037459110920236) (lf 1335431) (lf 1335431)) (node (lf 4362592287) (lf 16375513196) (lf 4362592287) (lf 4362592287)) (lf 13282196222757368004680) (lf 15033172035)) (node (node (lf 112710479093893) (lf 1135030259721961550) (lf 112710479093893) (lf 112710479093893)) (lf 119310502125765) (lf 2056315) (lf 138549404860480)) (node (node (lf 12684861589) (lf 1130522264866586662) (lf 12684861589) (lf 12684861589)) (lf 999917878962176198) (lf 3326247) (lf 139646433083408)) (node (node (lf 134702591025301) (lf 101164599672846) (lf 134702591025301) (lf 134702591025301)) (lf 6510338079) (lf 3482023) (lf 15033172032))) (node (node (node (lf 10000343173) (lf 1117004865827602478) (lf 10000343173) (lf 10000343173)) (lf 565315) (lf 68727597867061) (lf 954852741669879836)) (node (node (lf 10604372102) (lf 16845438984) (lf 10604372102) (lf 10604372102)) (lf 12249052438445024641036) (lf 17114833145) (lf 1117009266760155220)) (node (node (lf 15033680028) (lf 138001863589956) (lf 15033680028) (lf 15033680028)) (lf 123709622509781) (lf 3506497) (lf 116558836432926)) (node (node (lf 7010591510958326464662) (lf 7969822184643240591382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843423) (lf 3539325) (lf 16643981390))) (node (node (node (lf 4764917767) (lf 9298059833138968330294) (lf 4764917767) (lf 4764917767)) (lf 117111478853765) (lf 9298276040563618513076) (lf 10939121708)) (node (node (lf 99516339626117) (lf 16845488142) (lf 99516339626117) (lf 99516339626117)) (lf 16309215443) (lf 3482023) (lf 376848)) (node (node (lf 10847144907794593103878) (lf 138003205767256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1810635) (lf 3391829) (lf 16912449580)) (node (node (lf 516157) (lf 11006820388) (lf 516157) (lf 516157)) (lf 1925283) (lf 138549404860432) (lf 139654620758136))) (node (node (node (lf 1188989885118226438) (lf 1144030862041055296) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1035945575462789314) (lf 2039929) (lf 139648916504622)) (node (node (lf 118209782145159) (lf 1130504672546062372) (lf 118209782145159) (lf 118209782145159)) (lf 121510330671253) (lf 3391773) (lf 138546786959376)) (node (node (lf 59926403915789) (lf 108860778528776) (lf 59926403915789) (lf 59926403915789)) (lf 6241820701) (lf 3408225) (lf 109963242962996)) (node (node (lf 4362575925) (lf 13154189380) (lf 4362575925) (lf 4362575925)) (lf 15369543845) (lf 13087719478) (lf 138546786975788))))))
set_option maxRecDepth 524288 in
private def p15861 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27544ef89c10b5e15141e1825705c60d4255fc3c3069d2af624389de9567274c55b89d9157e273c4e8804d136e05ac55989cc951f274455b8977053600cc4ec804d157a01cc4e6840b151e2aaa55ecab713a225dc55e89d2957f27444bb8abf158312244ef4abf8536013455e89d300e601c44e689b7028e102c0d88aab11de058255ec29b00662a4255dc19f01d12ae6058815e956f274403489d300ce273403289b7009a2aca55ac57b0a392ace146823f155e147c29b855315632a4c4ef4aaf953a277a556c3e913b12aae1f4841e9553107c4e3c9b10b2110d611f83f505ca095a06bc19b01ad0d8e12482a1138d0c9e203847d03a610d40ca8462864b0c941b18326954f01cc2e34aa585b60c8a551c2e704ad2a861fd82f713dd28ee1238a3a953f0144078800300f92a760dd8a8c953714dc2cc841a95330a2414f841f07da274254bc493091a273c0cf89dc952b00c4016898c9527103c1898276952329f402a8a8f8b2e01f40e3c57b09d107160e281f3038d246e0a2891a951b051c2334a8b828e06cc0b088ef0841200618c828488cf102c02e81608507092413f41ef8b3a13e20d6c06d050506a60d681ef0351118610281ff040220021e9c46707a611822ddc4a10702026426b842b030616ec291c59f0a4529f6204841e93eb145c2a6815f016227d253cc3ff02b90bd617a836e93cb091c1ff815d01b2038c014809d04d9149e0c484a30a4d055e204840b13c900d60a2803502fe055a53bc0e3034d29d604480a494b3129c25284cc8173022405c4a57836605824fac41304eb090413a48ef947216422dcc937032e23ba2b0c2ed0b7216b42b049ef848e0a944e3c04104d5270612081470a2e15340b0847104ed26f60f585390b8614ca2dac21d0469136e2da84db0afe0eda12ac23f04a926ee1208272936316bc2a644d989b2152a4d1c14502ad266603280869237065c1f7803702b115261f68297083d14b60e985170b5e14b215fc0cd01cd02a61588375057d029e05380130151144e09983b689e7042c11380b50255115e10e89f48893115c22483e489af083c21584b089a708141bb839905fb0ee4099c239026316142c3853e81ab012413340bf877212ec047c5c10af901de004800114b1001e1f78156800b023c028800500aa270a002c08f14fa01dc0288053009e01341248999137610542d289c702d205ac4db89bd07de001c05f80bb050e29a40988013004603541a0829f038627040c6800501d226c206ac30b133204cc09889bd138e272c17e8407099e134c4d840078912272a002c007000a00040cb854902b2025c28980d509ae13ca269c19703a50bf60e18323031a0b6c074408f80aa013c026808f09a6268a179c2f305fa0dba09fc3b3027d134e09680be89a30b8c13544cf8a5a14bc26784d30b42165418ec47d078e107a047c053009e0134268899d132e247448d831b063a04b4047836f02820e2c09d49ad8012000453a49a1871a0b32268c24900ee013c02680070002105454681bd02d2134418c8285053e265c4cf89af134e266c4d0848914ed265e096850f951602da268c169151a06f403b804f000e00044f78a79133e26bc4d3899b080e0fbc20f859309a2143c0ac8157032a06640cb8099135a265c52b80cd13e2268250dc04901d127d6102823893e3012418080e893df286c4f789f1090e27d250dca8f1422122c50d4a8f8926122450a4a8d809a1692545c023020529c60868a7094ef0fb42038a7714ad2a260668104897b129c25e4a7f8b3a14ba53ec05100aa29f44e181af14fd29f60d78055009e013453e810113452a1e16d836e950b0ebc0a04a8385c60cf2540c3ff009609a253fc05100a601342d289ba94fb01340d7810100a6013c2d2899c94f716c4287456d89a20a1c2b6830b067929e609680bc820304b40804a77883e02642cc81570a2b136428a4a7587da107c52a825694b30cf452c825694e716742b7408f811e02e2538c36f03e20492537c249050129a612482828b8f092453741078046041a283ca690a0d040605c80230201156e2e3855a94df10541414a6d819a0402535c115028529a62e1857c81c3038406d802894cf0e341824a6594b60ee2531c249082a0a1a2d2c14f082a059a2acc5c30ab1166e2d2859a94c316c42a345638afa170c2b14a5f89fe15fa26fc4df0ab514862db852094bb15f41dc4a5b946615fa2b4c5870ad1137626e85668a930024003800107f209540ac85490af6144a52cc5470b6215b252bc00900020fb412a841f14ab151c2d8859294a710fc10584ae94a308f42de4a4f8b8216ca526c15102a607ea525c2b506dd28f62508a3c9493137c27680c2948f14ec27fc5b709fd13be51f823489c314fc06184e109dd203e1028201101d2916125824d06dd290e068843b060d29060848385022d28fe519853a947b0e142574a3b87f609aa51cc5af0a2d02f605e801b017d28de2e5823509c7138c2a0452b89c614aa293c5270975171e2cf85c68a4f171c2cf8526946b0b6c1834a338b6e16d2518c10b043e08e40958a2f8a7228b62e1850694571724286c5870a1917062e185c0945308e4513c5c10b8614e2512c21d0a07080c0848239012a14fc08c823d89c2140a11dc39b0771077e11e81df04750ef6085839f043e04a21ddc2b3058d0d4e1de83530775) (q (ReplayFast.packedGroup 6 0xaac4ef805513ae102424980a3061a15442a686a50af616bc2cb84e50ad6107c2a4807d067a0f9c4e8802b09a106f60dd8a9280f7275c4bb81bd061601ec4ef8319136e09d44e7816b139a2a740dd85170a3616bc2ce84e509f22a7a13ac489036a2b5c12bc407063906f64bb89c1037a014c54941bd938201ec4bb89d70a8226dc13a825713be101c0de8ac3136506f603889d7151206bc0de89cd028e058428f85370b32107c54c83eb156e277424c834c84af01ec2a089b700e227044bb89d708fe277c203848113ba05ac4e6814714c626cc01789db0786265c1a7834b13360a7c171818713a2057c11f83ed0a3e136412b427580f615044db80710492275c27584e9157214dc2bd89cd0b3214740a3840b02c206bc082801513be154c20f8a9907ce0fac1f689dd04ea27422a9c24913ae12044ee8aaf13a20a7c2a94aaf93ae0fb420e4aad847e095a2a0c9c100f6275c56089cd0816277c54e851f0a6e1664556841f15320fac1f689dd13a212642a04aad93be25dc4e08aaf13ae11fc24089dd00fa2ab401783db079e2b2c4d94ac1955e01ec20a8aac955f275c274857b0a3a2ae455789cc957305ac4e0c9cf13822b044bb8051136e0134027899b00fe001455c898c9583273c03d8ac1158f10540bb4ac193822ab603d824912ee275c03f807d0066274414f8aad0509270603d824912ee275c27589c10a6e01340298599139a105414289df080e122454c49c180f609244eb84eb09d214dc2bd85990a3a270403889df080e12240408a99139a105414249c7828e05824e0c4e90af6147427585370b3201ec12489d7136e103c2d189cd00e6105414289df080e2a622d1c14708162b32207cac113ad01ee4bb89d300aa168c4eb8409048201ec18582770aa215ec28e840f02d627340a3815f07860504096899b030e276a207cac7136d0aa656e8127015a2b3a03dc9d313be2b1c4db82a915be273457289c712ee01544eb8409081e266c5708adb0b2216bc4e0807b006600bc4e889b305f2055a572c2a913a6275c2048ae389d614dc2cc842095bf274c0b585a28553277c4eb847f090227741e1834f06960bdc154440f80d6103a563c9df13a6168c4bb8055158e2a4e0b589cc8b47273c4bb8a9315be14dc27585a295c3263454a80c100f5168e02a807d005e2a542d189b295bf275c204859913be12242104a9393ae273c4bb8055048226dc4ef84891526271e4e38ada95bb275c556caad00cd2b6e4eb840913b32aac4ec4ad98816051c0b0851f0a6e0c762cc85ab06392b5e29b84eb09fa2a7a56ac11d01c912361f5848d14f927c62a4841f13a20fac4ee819f13e12b0e017807c95670c3c13b4ab180e20a122d6c071050115de4eb80730f56273448389dc8acf0c541ac85670b5a15da531c2fb1565168e2d181568b6301cc53145a393ae0a5412082e305f22adc4e880331586095a2c5c30104d510460298411090a2ac205fc39d017d002e206842508fa168c2d585b10a6e162c27e83cd001603c2296c1b30a5a02022a0c2f7069914ce030854089eb170c29981ea81af06d417b80d713ba13d421b84850a6e16ac23e40d785c60be417b89b313ba032c06b49ef956e27bc4e84ab5939a2ad44ef42bf83620afa569c03f010d2ac6040843708fa2ac428f4ab580c22ad23bfc9b3139e27740d4819b0efd2b46123826a959f02e44cd4107807a021a05bc107016d2b360d88160956f0be417d8ab713a12b2e0cf82fb08c52ad60518ab50103051c0404ac9884a10b2287c0cb01e1103e096840f00aa090413b830b0a1d2b1e12081bb15260afc55acab50aa12b16029807c9587151c2d884e700f90b1616282c306dd2ae609680b8956f0fd44ee4ab18a6e16aa54dc5b10b160f322d0c5af0b412a3e04480ba94af051c02980818822295a03fc07f000202022a2c23f0066095a2a0c5410366277a2a0c14702c210444ef4435806610d2209c147082206ec0b042bf828e104c0b04157823a010c15f40a38482103c186827680cf151402680a312ee01a4032806700c6274c4db89cd02ae266c2a0829113aa2a844ee8a8f02ea2a5e0ab89cd136e274c4e781b1151a147c29b85ab13be0c4c21b847c8a8315044ea8aa113ba27042d78591083e2a3e24789f582ea273a4e0c14713e91506120830f04ee27042a840a38a8a028c1448295053a274c4ea807300e201b44e689b7133603044c687ab13ba2a5c4d989070a8212044ef4541939e275424d854092132a6c28f454193aa1e840ef83c30a821f5c2a1858906a5241e0d8848f033614b454647ab802200842a9c3fb04eb0bdc13540a38a8a013413a807300e201b44e689b7133603044c680a3136600bc54740a38022007400d8909120e047405182c3058a050c09d80e707560bd213ac545009a274c3d5807d0812090402684eb09d214dc2bd85530a3a09d455b8ab1136d2ade026806f00d627344cd814715712a5e08e8ab68f57274c03a8011003a00bc54a89b3023a2adc4ea82ab158603940ed8a970f552b0e2048241009a273c2498a7d0b2216bc2a68277061e26dc0378176956f004400e82f901cd151655b89d112ee0a6c019804d0a8a01cc03889cd151e26da559c3c306952a3e03e84e9138315ec28e8aae8a8b274c2048ab705522a3c23f89d112ee0a6c019823f009a2acc03789cd157a) (ReplayFast.packedGroup 6 0x19414389df0616101c20f84cf0b2a074c2ce81950ade2a0c074416180060a8c4ea834d00ee273420a89d705422744144824900ce01944d982e704ea15b42a3407793ae102c0ab8003054227441f682a313aa0a2403389df02c200fc06681bd064e0c2c03b82e305ca03a44ee8195033e273c26781d2864f019c0668003007e055c4eb82a113a20fb41448065020a107c4d6859505c61674074852f032a07540e989ce837b275c1f680ca82c3275c20580030542274415189d5051203bc4d940cb8816051c065816080f301e403341578006019c03281af02ae16944e641578512000c15189d5054227444eb806713be121c0d989cf081606bc1f68065037a26cc01f80cd15120c2c20f85950b3a15bc19e82e305ca055a0dec9df0512000c15189d5054227444eb8487081603ba033c00302da06f4033415795762772033c003136e273402e89d700ce0a240ab89d5052e274402089cd0006017402682ff80d2021a0abc9b7139a01740338289038a27344e781b113ae000c02e804d13be12243c78069092a2b4c4ee89071365019e0ab89d5136e013400189d7139e124c03389cd028e102c0d884670a3e14dc2b885990a92107c4e883e706c60b8c19e831113bd09d601c827482af000c0ba81568553101c0658a9c82af275c001804d13be101c151815700d2273c06b85c7139909ae0ca80e882af000c4eb83eb07da277455089d0809b000c026840f13e901360018175139e274c02689d513ae0a440ab404d837a000c02689d304d60a244eb828d13a2019c1528aa1152e2772152c03f133109fe15a82cc84d7019c4e6826b037a273a135c26b13ae102420f85910b5e145c299426b8006275c1f383ed13dd095e00980ba83b323bc20e404d809a06f60ba8002809b274c02689d513ae0a444e7815780ce2ad2077c0390a92295413a404d809a26cc4e7800313ae274c14689d115422774020828900ce27344838999136d01364e789d713a601344e883ed00ce27344eb840913be035e2448081019723bc20f407980ca265a033c16d000501360018aa1054a1dfa001c97713ae000c144829b052a0a744e889d313aa091c033804d00a601444e689b7082a2002033c97713ae000c14d89d1048e0a744ea829513a60a2406b806705f2012413583cf07f6277413f830b0632277c4db8407037a120421b847d0b4e167428d8a8d1525019e06b897713ae000c14e89d5052a274c14480670632126c55f406792ee26cc01780d713ae000c14a89d3051226dc06580670616277c0de80f109f2167428d8a8d154e2732033c9d712ee000c14e89d5052a274c14d89d10512277c03c87ab00e627744e683eb00ce2a7203cc9d712ee000c14a89d305120a6c4e882470501019e28b85af09ca019c03c40d792ee275c001829b13a2091c14e89d5052a274c14480d705f2012413583cf01de26dc18c8ab081df25dc4eb800305362744123829d13aa035c17c8289009209ac1fd89dd079e0a544e989cf01de0c2c4ef81b5082227340398a6881df25dc4eb800305362744123829d13aa035c17c8289009209ac1e7829513a6150414240d780060a244bb89d70536274414a89d3053a275412380d7063216b206bc9cf12ee26cc017800313ae0a6c4e8829d13aa103c4db80cb01de0c2c4ef8407036a035c07884fd09f614dc2bd85ab0a6211f421b89dd07f6125419340ef80060a244eb8977052a274c4e789b30536274414e89d5136e15dc1238ac7050902e6176857f00f716dc2af400392ee02e44e6805313ae02e44e6840b04ae0764185807b13aa25dc1a682ff1366000c4db807113be2b640d78a6d0aa616542cb859d0af615bc274812d13362b840ab811d05c6050c1d9833a800701ec4ea80b9139a0d344eb840b0842275c4bb81d9017227342058147061616442cb85af0af613dc28b84e902be01f403f8003152a0aa407742ff92ee01ec4ea80b9139a0d344eb840b09a102e60b580b884eb08fc1f68aa284af0764185807b13aa25dc4eb89d305560904204805504ee15442a6857b0b5e165c272848d158627744d9834d14fa15241f389d1048e01242c54167806601f205cc1d9061601ec4ea897713ae273c24982ff04ea01340298051009e27344db899b029e10544ef8167035e03f412b853709d601fc00280b9131909d64e7807b13aa25dc4eb849303b20c2c24c827513be101c2a985950b2e16742bd856f09d20cf403e82e302ae2a522a9c9d913ad1506039817684eb275c03d89d5139e25dc4db827513bd13660a781768933273c03d89d512ee275c24989b3158613ac29b859913be101c210434f824e050217fc07b13aa25dc4eb849303b20c2c4e982410812015413b85510af6165c4ec41d980f627544bb89d705fe0d3c24c89df080e136406681d900e205ac54489cd035e051c02981610a3e14dc2cc89f083b313644eb89df080e12641a782ff00f627544bb89d305560154051830d0aa21a94443857b03b2165c5448549083e123400889d107ce162c4ee44d985fe25dc0b589cd00a625dc4ef89b313ae101c1a784d195c62b0a24cc34f00f627544bb89d7136e014424c89cd13be0c440dd8ad8893305ac17f434f80f627541a6cabd13ad0d2e1208ab285ff0bfc0bb4275862209d218ec11d02850bfe2d8831c85eb0bfc17a431d80f627544bb89cf13a6))) (q (ReplayFast.packedGroup 6 0xd922d3c3a70b4d20a6524850a9003024c4d047ab844e04aa291c3850422148c08b455381be154a294c1550345148e52880788a0314a429185008eff10ec21346a5948e08e2336ca2f0471171e12c82ca8b87084c53b42c1870210ac160426781c6050a0c8c19104cd16ee335866d07c916de0c780288a4b0e3412c85250605143608882270a1916c602282ac8b5f024416645ab843a16aa2d6ca4703bd16ae10d88288b4f02b409545a5815e0e9409545a3876208c425e459f81c60492160c0990581060e21581828b1702640614575843613ba208c0af146107961028499082216fc0f2857389c608e22abc22d03f514961b482c689630e1404a41838132060a193c3270a49012e02584b0817f128c05f4277851a09da2a5c39b0aad149e14985728a2b11542ba44f787d6162a1c1c3a30a4d0b3e14e82ce841b08341c14467874e119a272c2250a29135610884e4807700ec27b443586fa152a175c299086900e601c82ea82df012426a407380e605ba134c04b04d115561158a2d074e04a4075832287070e0c2aa4575831a038c2ba44678456119a28ac3a10a2916761bf80948b330e9c51685c1025206d423340978706025a2c7c39d076d023e1db808f08cd163609883b889cf081428f44e5870a046225dc3b30281025e04b8118865f08c425d427780660fb4204807d0966139c2728a6113622ab4197827686bf014c1af426b94c229ec135458b880e120420f4587802229a20ecc171034d057e0ec815e8b0b06c406543f980760fe44d1457b874e04aa2bcc3850422103a2bbc10d021e04ea09ec10d021e04f22bac1d7034d0576023815c800b00b4002427780aa09da2b9c05500f915c615e829b04a9143e028850e8adf087c11b455581360462224c0f501f600a21ddc39305b60d0412c855506060eec224456d873a128c084837904d90d46192832905b60d422b5c2db06820c120aec1a102b915a61ce8207011e0eda293c179016208a421985268abf0de404a4207844a081a2aec39b06f2025452f83b88aaf02bc095850706a50d661ac85888aab09e41534553813e049204ac20d012a04622a8c9ff13060a3c5044529840215420aec3fd02b9141611a848d944e119a1b1c37708710b560bc84108313062428282d48237083408d844306c616fc246450d8312143429443b586e60cdc1da4207873a081a2a8c179030512362158381091912661c0849885830ac4160454f844214d61d085348a9b0884233454b8416110c2134549831a069a1b2c3650599058e0b181be8a8f28fc207454386d20b322a0c3fb00ed14de2e083cc8a6b11b4233432185b60c82299c2b105a914c606881a88a5f0e8c158852a8a5b10cc1e6452b879a156c16a451f86fa10f4213437b87460dea28bca4f084d145623c846686f70894103c46f08cd046e103837b0136034c08d45058a5615721fac5690b910bee17d83d2825b01c4537405f825a0fd4030805f12e10fd6096897900ba25ca096c05100a601544dc40b78dd61b7c05a86da80d704b403580b6800b001403e42eb85d60fd227cc3ff09f109ae1fc826a89fb011413244d5853e135227dc3ff009606f203fc03100f90016002807e89f3012c56844b189620282268c04909a10fde0cc83f689ef0fe412a43f787ee056212bc257010d13ce1ad832285cf00ec1fc82e7032e152c28a815885cf0b9c55644f180c6041a276c063010d09ae01d8aad02b20b8c135435f8816057a167c05315850b2e165835f059d13a627489ba8697017c1a544eb876e09b42bf44e994e6153a154c05d0b4503761f682a8819f037406744d787d6123c20f43f587ea2ab226ac2f915a10bfe02082fe8847063c06742c9860a0da4164442180ee09941fd8306878b108c1e2842089a30c0451d44cf80d229ba25ac489096912ee1d881368973240c482836e882b29fc0e9416f882a05ba25ac40b151512ce14a8a90896305344f240d78816035a257c0530a59104610785ba857f06cc208414580c20afa003c145000d126625084d6822f042408b412b821604aa246c4a1096505660a281588233042408c411b8212046a094c10b025109de120827682bf051c0af4467894612e221cc4a114a5109e25084ae881f128425843cd894612ea1b1c5430a090d662a184f0869b161c2c243278b0e155a007c57b001d0b962bd84fa8573167c276426d8b6e09b20f5c5b703d50a8e2db855484e7170c13942878b3a169a142c58f07990a062c683cc84eb15e41ac42738ae60d62136c57506b107ae29a81ea801f135400741ad849206b2134c14d14f100d61f9803482230e9427940d5848e0352067c111019d099e25484388497092c15c4125821a04920aec14d02b909961238266837b091c13641938956109a0b7c249050905860a98192826f043c09b4101894a12d203cc211147901de123826880cf091c132405b80e61692026c2471501000e03b89d3009a016c4cd800300ce019403c810101fa02f203cc00300ee274c026805b00f2266a0abc40904822aa4139407780ce01dc0ab847f069a275418c8abe82af01dc0338157082a000c0328a6882af019c03b824900060194140831913aa275c4e6840b010e010401f89d1136603be14b80ee80ef000c03382a313aa0d3403b89cd02de273c0b080cd007e10540ab89d7054227441f682890492) (q (ReplayFast.packedGroup 6 0x13dc49b815d158623a2016c02d07d215c2017c953005e122402f81d3078a0a6c48e893d028a09a20e9c4890b2216542cb8a3914fe071c52b88f300a206d40e98167032a09a448b4145832a12ba02fc173118622d44588a9d1472164428d828700ba06cc244840b02e612d420d8289078e0fb41f5847d1172231c18884f905ee2302017c17300be23244938053028a100c4b088fd0552147451c81c70b22059c49f802f05120a7427c895f05f20bdc48341678536059a0a2c053049212ac254814d15020f941f383fd028a258447e8969091e16120a2c961053624fa02fc17309ae2a04147805f119223f44938a8d028a0aa44a24a8d8a3a071c03e8033127d135e493840302e6017c4b088c911fa252c14a82a90a3a28e40e38591005f01f426b802f12d205744784a8b87d2106a4acc959052a2302147c8c912960a3c49f4a87836606ec47a43ff87fe253a483c8f1120e25a21ffc297127905be1ff816e890f121c249893895071224243892e950312ac254814d048e0ffc1f24a7987f628d253bc40b083d057e205815e811f08841bb808e94db0cdc1b9858e94cf087c1cf82fc94c702bc0954a5f839e2192246c221074212344ed49cd89fe111a368c39d139a153200ec01d0da128d61c3833f146929561ce820504420ee42bf85891466138c21382370876072424e408f840a163c047857f0b1228cc2718a5391de121411b46ff8dfe14fa528c3530262227a527c22b0a6929261cc8331076d09de02a82768a4f00c4293436584520d9228ac2130a2929060188002947f1e5419a879a844b08944124537873a14dc1db482d8442087410d882c947b13440d14a37841e109a011c02301cd06f61fd81bc834f0bdc0d347ab815a1eaa518c01b002202823efc7df06721eba0bec17d0325283e10182fc940b085408049cd939a172229bc5370af9158e1db8563062d27ee1ce854c93ef07cc0f681a493eb0e7411082fc814b0d4c09881de802b008c00a80a493e30e5c08049ef844202fa2cfc2130b3d033e16e80ce93cb0a6c4fe4557821e155a4f0c39d0771277e4ef8a05051e283a4efc295053627ea4eec37506e621b2361c37706e61b0a4edc205135927660ed84cc93af088428949bf8442141a26cc9bf13ee06ec4f0408f873a023a0c7c14d09b1033e0c780ce8fd30ddc1bc83750fd11c6e1bb83750e351f465038a11052a26020d5c1f303da06aa3e2c7d106620cdc3e249d587320eda3e8c7d1065a1f224e9c3b30285274610082050cdd1fe60e787f8939f0ddc1ba88708b6f084c0868a4d0b6e07ea4e6c34d077115ce1ed83cf08b9141e102857311dd13be273820509dd04ae1cf821f0772141c095489586ee0dd41b9889493771e6c19b87a08dff0d341a944518402081437f431587320c52222c44508a126761068a470b85266e1fe845e932f26bc4cf81b31339263e1c88304912f004c44b4533874602c4299438f871e0c0a4c6c205039610d451f85b48b4f08a42d3497b875e2a92207c205081d25c616f831e920b0e0421c4533886614ca1abc357081d240e1c6836f05860c2207cc22101f1229e0ff889e8d4b080c35248a186862a9244fc22103a208da270c5390b8214d225ec4e103bd08be11784bc912f004405d4881845a263243bc5c10fb608a4481420984120dfc069811690cb086c11b481d932e08ca228c45107c9202e126824706051f1e4c7897b0182267a0ecc1d903551dfe10d846f074612340ef46d18022039a2d7c9a5132203044c045ab803600440524599874e08ac0944459842a11641c781008b1708ac2cc457b845615ea298c43b0a610d061a082db0a53096453340f9946e0f32079c0f901e600a20c0c38d150d037e06f84c10301037e06f81d50fb2050c294858a8aa70e5410985528b17037c0e482130ee61e7c3eb82050b5608cc29d853d14660ae427387c70b3e024c4b987bc8a53076c06f41818ee61d6c4dd87da81bf06042608143021a084c0c084a502821dfc1168a4d031a07ec3b983970eb605e443b821d0402170c29d853d0a420ae4294812501be03640b189bb11421b44058858b005216bc44b43f587ea0c52296c21301be14b23bfc7db0ee61d6c432877f120a170a3bfc8770eb5170e1008238831711642e141818fb21dcc405814309861d6c0bc820f0942084c40e859f01c6024c3cf8457043a14e429d8521146614a40c0818b02aa13d41ab877f035120763cf84570a7628cc3e384e70fad202e3b9880b114e227c40e480b90161f6a40fc22d12e1202e3b989bb1015204e22a83911335202e3b9881f0452204c405487790ee22024e0c22d038126ee1c187bc937301c40824189845202c421983a305620622294c213012604742944877870621da409c457102614e20b1c22d02c5155e0c685569337038c4cd49b7841e147a4d9c393020126b61108238934305e40c0499b868628d24cbca3f00f10b1e1c682c6931b0ebc07e8136913f0e0c44f48138b820d944094865844608a4432497986d60d841824977876229124b9c0b1018514ae1d1852a812f084404b4447842229020c8c2df088e06422dfc28d12fd08f6049823d09a9058e07c81628ae715cc2df497181fa070a482c5390b82240a2cfc3910b3d240e1b287bc91df081421345298a520602352c6a5012d14b60ad81a286cb0e8c296435b86b6) (ReplayFast.packedGroup 6 0x140b588ff1222066c472416b8b7206640ce88e8828f051c0d881b5124d046e42287e51006216c42e811b10bd051e47c88e305ce23da03fc0051226065c4784053893a06644284033800a254c01983ef07d22432019c1eb02d600cc4a9891d00a600140a3817b0b2e071c03f891282f7102c20e414792a605ac019891d0816051c2c9841c828f06dc0c2895302d62474205814702f62a6a0dbc16b0066254c0f58249123a06e420581c9094a129c35486a708de107c34a8591040a08d451c853906be17041b286a2830b05ac019895303d6092448e81b70372102c0e4849f094a129c21b846b08ea107c446888f0b22125c51c88a912ca21a41af8185040a26f411a417b82d600cc4a981eb049224740db81b90392127c25284a704aa223c4348205046a14e429d8a33102205ec214835709e90956205846f083e164451c835f08622552124c1eb12a600cc0b5800504aa243c491840b00a6092212ac1eb12a600cc12a816b12390956002805300061014124c9c71472164402a41eb82ea22fa0d0c005116622ac01a88c482bf061c02c815e806700cc4a98175117e0a744a7416786c20dac210415b85b60cfc181411788ae28bc2d340e79426264415e89fc80fb0d94515811080e307fc52840218406297a00cc01904d217a40f5832b0042068403884c70c0607ac03881670c660cac31686c314a900860f5832b004201f403880e302b501f621d860302ce113c22a862d0c661b0c1ce8a6511dd008621d83d507c2008403e811701ce119203ec021087607ac1d980e70c2e0cb4542861a804307ac1ea83e100fa117c12a8117075e180c0f5832b049217e42f681ff0ade008429c40e78c0607ac195816701ce18cc3168377137d07ae30182870ba209bc1a9839d0afa28b42e0854d040e07ac2f680cb0c2109be301826f050f059c319426f8c4e131c316817184420e740b84269876629aa010ca2d00420ef20b8c37702e10206101808084ab180c31381d10bf107ae2d1863308da07aa126c229086602c429540198c420f0c00c4247872e1134074812483d7092412685ff0c360ebc07e832883a7087411c41a78786050a0d0c391101505c6102851282df0ddc0d04169852a25f20b3c4c30982274c0868603094e05bc1ca816902ce0eb40b883770da6196435c86c90bc2087c198854a82df05bc0b8c6110c06274c086817102ce069c08681670c06074c32c8a630bc1074e1cd83b90afe28cc123824d040a139c47784390876299c328864b01c60c220d3c6d30caa06861028a6682e3274c1c8839b0c060ee42bf8a330c4e18b42738616826304c411b416f86ee0dd43574169821a0e545224167894e25da0aec179016a14320a4c2210291056e123824d131d052e10b8124829307fc270889e822f12940868397148901865238116804303ac1924019848e0924153860700320a24010808700c1039e226814880c301840734149848e09341c740e79302092412389de80c30184124824701cd051614d85be81cf25f4145897e80c30a6403040d78292052c0f540cb815e15ea040c221046d01f631383310c3501c630b83370c4d01ae21d80d10a4501861248247052627e201ec03d0b6101561f7841c809f010451d404b860a15041834047869623d201cca83090e257a019c3c309362962017c8bf052a2502016c37714a900160b4817112a624b4017817303ee07e4002802d116a22e420583ed006622ec01c800100b222b40e088c9091206cc20d817311920fb420584a9094a164c2c88a610b4201ac185831908fa230421b829701de231c55688af07fa05ba01cc1730072164451c8081119100e60b983ed08162324244841a80670fb40b98061051a012a016c005125a035c016803900660fb42594039852a015448b84b5127d00b6002893d01ae24b401783ed0536013c038802d14c2164c01c402d805e24b406b804f00e20a6c1f6802d038e165c01cca77124d00b649680d7009e0a6c016815d124a00e4473402d87da00cc14d854505c600bc49680d7009e01c402380cd124e014c0a280cb035e039c03e8947023a00b4467407d93720c644af407185360fb40fb81f9080e070420f85930b22298451c8a571232249403882eb0072247c47383191511013e14d83ed006612a425283fd02ce101c20f85930b22165c5308a39038e151412a8a5705c60aec232815b124200b403e88cb009e29d446d416787fa0a6c1f684ab095205344a5824907ca100c20f8597038e059a0b7c2e3034211920b3c92702bb014c0b340d7800a11fc4968489091e25a425484a5133606841fe845d12f211fc044c3c314b1017e1f483eb12c50016002826f082e2a02025c0d7119100160b9892d000a22d4464848903662a04201817304d223140ca8a8b082a1652002c005128e0014496804b124228844ad8053053a12d2025c1f103f205bc14f84f905ee07641344005925a00bc044807100be2a0403883e9080600140ae891c800b0fa45408403124e259c4af8053053a121c555815f0b2e061c0e388e1059e0014478804b11a502261f4892d1502100c48c815d1295012e044804a82bb12244848a56828b0a74562405f86320a7c537402f805e24e40b9802f116e245402988f5126207c40fc8a9d0a3a28e40e3859100be0a2414e829b052a24bc494892b02de09a40d384f880bf)))) (q (q (ReplayFast.packedGroup 6 0x18e419b8a5081cb157c0cd866481a719c4322855d0d75018634386bd0d9e1b2c320837f01a60744030407f80fe0206264814080ff02040a7814d00fe051c10b814b045a05dc066819f030a0772066c21713e1020626480750c12187426483750102031c15c853d0b06050c26481470432050411885ef0b8627843504081813217ba03fc4c9028501ae0ff8196804f088410e867e8043179407284cb0c5200840a78153019a01ac013814d010201fc262869280ff080c10d886500fe2072066c0cd020b188c0e785fa819b053c0a9806b004f07b40e040218c52132c01085e507ae005c01383e3019903962f281c901c9040e07e897a81cb040c31440cd88be039451a80cc804313140104103870a17bc02f85cc819b05ec082852280ff10ec29d807f035101ae0a9814d034a01ac0d140818442080c1c280808043132c0104081903a14c403040218bca0084311814f0102072408181c4810318bc1108081019a1b1a040c62f070a0204334805f0bb5020611080cc8043179404086d70d261b54010853b09fe19c425885e2810308840f880810a7217040f585350d1a0dec35841f18c46073c348868d08da12320f5c6c509ca1a3a0e3c62308de17ea0dfc2050aea109a0dcc53b14bd06de1bb88ee8343043c0d041b386ee0eda0d8c3770a7e0d3411d86ba834f0ddc28341a1894e08c4526419d8d3a0f5c1f1845d0d32051c1b982310ad21a820cdc2090b3a1982082c1050c2506660a181470999065e513889e82970e5c0a54185802e009c123417b82f61a1421e868882f710fc22186be820b17d406985e48207053c00f802702a6040c4e0810482d70d9451385b482af055c32d41678a7602020b2c3650c9d057e10f82210cb5055e2f185a50d75051e08684a5042e293208dc3a701e503160628359077103ce10f866d0f550256215809481df115c517811081c30b8407a8322819b14d4513808081470e7c3d54095840a151c11c4089873a0dcc26d843480c3080c030808080ff03444e6406f89fe28cc2238a43084d017e2d6809480b301b4537405586e60eda029c2d707320c5a00cc0190b6d011e00c84448077006407940398032112201bc019077500ce00c80e0806300641f24029803200a2017ca6907b2092a003c2f9143500060038001006600140f8836703ee0d8401881770786050409b8065054a00ba018c033000e00140bb8063000207c41b08ad3005f069c0838124800f00140fc803303e2001c0d1802f00020cac25284a7006205ac42988550786213c0b88846800f00cc000800503e207e40b68007034a00c624a8088800f00cc4a98001005e129401b805f0786022418e847f000e10642c98a7b007224b402f81a100620fdc4d188d102fe258a01cc005000500de24a82fa805f254c553816d005d00d60208264800f101c2028966800301545538047007601644a98033000a0db41b3836106d600e400084b9081200d40ca836b06da00141b383610972001c25484a5094e0c7c443888b093a0fec232890f05c620f419e843309d100d6023800106d60db4002836706c212e4003803312a600e401d805903e207e418f8887109a28f424e4007800a0c344894001803200cc4a98055007200ec02c814f000a12ac25481f106ce129c0fc836b07de00d41fd84d107ca068c201841f063e164c53d800110aa21340ac8165006e211423c88f0800300644a983ef0066015401c8059095212ac0a7803b006a0fec1f28403083e165453985911362164c53d84a5000a07e40f884d103461194171836b06ce0c7c21d8047094e014c03780a3061a0004445888902ae0cec0038377146e20f42d985c106c901be495819711d5014e03f8938806b00140fc81f1006606944a9803900b200d4499805312c500d600281f903e200cc0d2895307de015401c804700760164077817b02d6102453e80490b2616442cb8a7b1362071c01a834b00de233447a80cd15a901be0cc852711f6231c037808681df00140fc81f1006606944a9803900b20612023c03b00b201544a98033000a242c49783ef0236250c01c8a7d0b2629ec48d88ed09a225741fb803102da230201dc94f00b201544a980330236051c1f78039007624ec53e8597038e149c0b688b8807700e401d892b08120fbc13b8a7d01de22dc2c9859111d2057c4d880468077124c0b6803b04ee250201dc3ef06ce12941b588bb14fa164c5308a7b00760fe4462831f119210ac186888882bf033401f826a828f00141b6836706c20dac48084b904ee05b4459411b954e015202cc95300aa0164553894302da256202cc29d05222a9c0b688ba80ab00cc0028177000a000c02c803312a606740318ad309e2247420583ef00aa164c53d836106da0b341b5836714e200140fc81f10346046c0158159028605ac265819a82370d841b5836706da29c400281f903e2068c0fb84a502ce266418281bf02362a1c0a3893880b300cc4a9819d123a001402c890f121a23641f4815e80b3102c02a85930b2229ec51c805911ba246c15488d5054a235a02cc40b00aa164451c83ef00b2057c4e389350366259a0cec3ff008213b40fb836707fe01044cc8137033a132c0a0419d923a07dc0fc81bf0072255c54388df0e1a20ac0588860833712a41b084a506d6117c1e983fb0609061624e885082f725240cc892a82d7) (q (ReplayFast.packedGroup 6 0xe7425182450486029400640558c02052c1ce84a3003e027c04e81410072058c02a815d0ad2034c0e4814d02ca17f20aec37302b9058e300815f898e116431280710bed0576333820104421bfc11c415180a618c20a6c1d10bed049e07e85ea81db007c30f40538b46014a06cc2e101ea036421140b98482090c1cd82d2814b0dcc1ba86aa80ab085c11f82451366131c21d86c106e602e41db4009803e187c2f3800906ee18ac02a84c70c49015600f861f00120dcc30a805300aa17dc300801f0c3e07440524055803e187c00286010bfa073c0524053803e0502004c01f0c3e09041228009062a13742c089d48013007c30f8399001218ac0298631097e189423885fd097e1894300801f0c3e034c02a81c903a218542fb818d0315014e00f861f0732091412184a30c020884006c2fd03c213aa004c0090bfa007c30f8399048a09040a88317036a058c300400980a6128400f861f0732091412181af029a05e4250801f0c3e0f2c0068009048a0f24121812701da0b941db84eb0c0216a42bf81e102c611ec5198485084d054600f815d0c3d053600f815f0c3d014e250801f0c3e0e6411f82450482053423c86250bfa05ec30a81510bee084c0eb816501d6014c2b2807b05de0bb4068843b0a9105960c6801f0c3e070c11681650bd505ee00f861f029a18941cc85150bee082c4eb860082cb0914121816482f317ac0b2c10b09d5034e1228243076e034c2be81e303c209ca0b1c377040a034e122824301a6079c0f484ea82bf090412283990ac5057626e8581076d01561b9823f048a01542bf807b05da10ec066414d82ba079c0a6415d894609141208243074211b42b34135875204d20adc00106dd055e1418a6f079e004403b415380ee04c20a8c23f048a10d42218560829f097c2b5401f8992007c315414d848a09041d0846d07ea14d2080c18d103d007e00f84c50c61038e12c814d0201007e07185eb0272179c1c2801f0746183a00fc6010212007a0a6c43b0a49038e26480e2828f08142b740e38c56180410f82050cda180410f85cf0b4a183a00fc4a1048a090c00f8274819f081410f8a5281170ebc190403b81461d9a002c59f01c6063410981d50a5a068c00285570116051c01d80ce828f06340ea852d02c600a208ac0a306aa0932088c243048a09b2080c38d0a4601e406885bd047a0b22079c1cf039a1df2072c78503961e8205fc221040a023c1bb82370916124428b89fa814708a404dc433017d02061ba89e080ff08044fa406182f2062202ec17905820c9c08040478a7e0d341ce83770771005e00b80468077005c01d4039802e00e201bc017006d00ce00b80328063005c0184029802e00a2012c05d08250086219815c803f138c4ed4019813614041064017802e018400c801f0042193434f8675014628b42be813d0d2d008603080170032007c4e880210cfa053c32b402180c2274400b8019003e0ddc03f8021096e054c1cf8a6301e619da00cc01700c2006400fc5df0bae174c2ea84570a7228b40884019802e018400c801e8043057c11c8539145a17040ab857b02ca192200fc3df07ba0f5c1f186630cde05442dd84c50ce1006600b806100321b3434d820f028d006626285f300321a7c32b86d713a2046a00cc02102be115c29c8a2d02ae0e0c08b864e802f005c00c85d70cc619d434d8697070613143504019802e19d400b85d70032005c331863b003e04840d080218d420e0c34b401f8cc6007c0a680250176020434b4019802e045407285cc802f005c03080190cf219ac2ee86b30706168c36740198272008200bc061003e053401280bb002e00642ef867d0cde1adc040c0b1131626a40bf8002803301844e880810c1a0ddc03089d1073627d417e8219043a197c2ae80190bc902061bb85d50bb2009e10e8080802f274400b80250126028409081a1004e08e429e82b902b6009c11c853f069a04f4306415b8bbe19f44b986b682a701842e9864d0cae192422b853f069a01844e8865b0c9e04f4262814682a3197c08b8646829f0e7c07941478cf2194c35983a501e5006603089d1002e054400f80250272051c2538019098618741bb814f027a0e6c2bf82fd146608740db8673087e19ea0a7c6770d061ad410e843f0a0d051e33f86cf0362115a09ec3770475044608885d8826b0b6c19f832280a70cb402940e1875e0382098c38702b504160e7877e8203083c0c140d382620eda030c0610b9902061cd82fc80ff01fc05880af0c9101fe33b80ad0c9d018600b802500c202840a38093099213042638081045a040408281df0a7214f42e082b900fe034c1ce81c70a99034e35983650cf101fe35d89730cfd018626484c100c219ac36786b3070619e2030c4c1098e13240cc84c100fe01840f682191366034c0a583010595040633186a10d2e0e0c33a4061898e01fc1c984c10102132409e84a502a2054c03080df042a155c50281fb0432034c080868b13760672080c07f072613042638061140a132406f8151094a04f40a9821503f6086404080d30296067c09a812f0aae053c08282cd0596063c1b48aa106461f1426c85fa81a7034c1ce80e5020218d431e83830c6d04061bc8a0e80c313241eb83e308c604040fe821700c21a6c072c63b0cc6157434b406180c2034c11082390a7613fc07286430c7e) (ReplayFast.packedGroup 6 0x21ca034c1d90a7214fc2e0834d00d20ddc1ba81eb11320d944484069841208ec026c8a310320794449403f8766225427d818f02ee20b44ec8209033900b626184c7007e16ac08383af0242013409b81f3043200b40458068805b0ebc02d88a107660c74049889509fa00b41958495011100b623f8071147e0764016853d066a0ae43b489730f4d01c64f389fd138a28444c08a1505360372026c12300020434026808700d3225427e814503c6203c41682fd13ea0e6c442404d86360dbc046802e807f0ebc26184c7009a01c404581370652070c44a81ed03ea08641ae836905be0b840c9812501aa01a40b9816d007e105c074803108a627da034c069028a0cac37f819880e301341d784c3098e01c40b9816d02ea0a94048834307220192048c0c5065612541a981a9012103161d7831f06ba04940fe8213018901c61d78071010f0b6c1a1831e80e32254034832b06a61624271809f007501a62d781db105a28fa026c3af0986131c026817302ea0bfc0348087002600fc0178071026e07cc0f681a3024a0e440e3832b06a602462bf85891466138c0cd809f030901c602d8001021a130c263831b06320dbc1b88391012206842c484e3013e28fc03880e7032d027e41681d88123130c26381e3105a203c04f89f5111d013600083af009a0d0c2cf8aa5021a0ebc16d839106de03d407d812f14d200bc1ed83cf002602440b0807703f6047c182404d80b60ebc26184c7061622540db81370432076c195849b092a0d4c0bb80ff0b1201340e684e3033207640f38071049e065a0ecc5c30472081440b8821022a1ffa0ccc1e3101e08e2044c3530b12138c0ec819b0112066401d41db8b5e28fc0168335033a203c4fa41b7898e225426183190b5e28fc416802d041a0cd40ed809f0f59063e4ee803a818b2254106807503360e744fa80c5147e063c0db8537030e279a106c895033616bc51f820988c227d20cdc19b0f49081e383846f0e0107e613c841683ef1e343df82070f85019616d81f700ca021a0fbc041007e0c12032c06500d20c82057c735015e1db20f8c2e912dd06f602081bc80c7018c12b40ad815a02c439e40898ede1d8c3bc80890eed07ae1bb8375108107a614e829712f9079e41a887f014621d20c4c7170312026c08086f8807700ec3d241e3905e21a4051886683c3086c10e8700813f027c0d341c5887a141a0d2c39d0b1a229a0b4c1a5022a05a2038c1c5132e2162016c02d114a01c444e41a184760d4c19a87b8805b00b40d041d7840a080c3f741cd9406278c4be82bf13d503fe4ca8989018226ba072c0ff01ca1e2a07fc0e5039903de07f80f7005107363c781d10ef504060eb810081371c440db809b0e05072e1cd871e838f0d7427940f3838e1bb2072c0f301c9071e19b86f281170d0c04541c590fa02c441d41c389360c920b4c837040e20920a2c551028a05a44fc41c1844206de1148224836b0ddc1ba87b48337066c3c441b38a7e0d340d8c23b0f8506be017836e833f020411d87b0830b063c0c28115033e21d20d2c879040e215a0d0c89b022a210a0cfc43510f5033e3df83370f7100260678008828f0dd444c40098b82119c51683bd036e103c0a3843707e2162c004418f912a20e4411818f106906763e187e100e30e6c038419b8ef21f343c9898d0fc1066608a84570f81065e43580a3106100ee01d8798831f10d452d89e083131c0c1138711016a049e38187170e1e049c38841859092208c0a6884a82f305e4264818483070e940c141858f9e05e437781850f7604543b8418589821f520c1c2010821057e11083790a05014e16e80528017002c564400f801e057a0bdc3770772296c24c4151815e05420bcc7d3029e1e74377877102f6115c29d84ff0eb212c40bc417b8e8203bc3dd417982721caa0b2c37d081d058e216800b8b36058a004c0090015058e004828082bf0024142400f8012003a0aeca31020d0546414857a829f1f3c3e9879d0ee20ddc22b853f069a08ec3dd414d8a66156c1b24127886614ba088c221040228a41b240ed8a3e296c1da40db843a0bf205cc43313dd029629c857d0b6608dc0d98491036d027e21d849c80a7036c2944047808e276a004c0530c6218040768009048a090c2b6853b040626b2035c21d0d49007e241842680130024076400d875e00e409b40098bce007c004839d094618541b9860104420bf41dc81e1013d00263188009001a007c035862a813f04442bf406b897e029202ac09d013e00a200fc01f001a131c315401f801a18ac3128009001a015422c801f065617dc05c860100d617ac10385fd024e25ea05cc009067218141ce84a3048a090c08580370c160dd41398a5c80ab18941988618803f007c315862506720cc4302861908b218040a681410c620e4430084a5021a0eb416d836f03be14e429f8559069a015406982b50c1e02e43054055865e02ac02a40d3872203ec01c8033029d02e61ba823a814b185419b862480e3081417e400d8c02183c102837709420914121839b047615f413981e705f900260a880ed001a002202ac0b90c1d00360b886008013002430c862b02a203b4006860102be0d4c068857f00f6185411f824506e60bba006c5e702a203b4263860100aa003422c80a506ea1ab40388680814b0544076839d01a60534312400d8442))) (q (ReplayFast.packedGroup 6 0x130401883730f7204543e6403180621d5408a8760806300ec29f834d0476033c2c787c2803f020401889d308a21bcc37a821d06ee007c08783b30472069c0e286f70a7e10ec1d8834d149205e4004808b0dd900c604089d3043a0ecc018814f09a60e6410e80890ebe021c3e54089800a167c04987dd0f821e4405880888063087408783b300120ebc018837708ae069c29f843b069a08ec04580cf06a5022e16d82670b3e0d0400089028063087401887c10ebe022c3e540878402021a045c2010736021e1b982fc806300242a980d9075e043c1d982db04ce167c1a0809d00aa000401c818112060acc225845b006209f41a840818102131c37a877709861f8408a87c0810302042618087008e1de2043c21d06ee115c29f834d04761e040d3843b09860ddc25683b30202053c1cc808b076d002e212800a8103130c04087650dc61e4c08a878c8103130c040808704360814099408786ee08ec3b640818436020404381c9011a069c0b8843b06561272047c479091902361bb81b308ad021e1028377095a0ecc43281bf0a7e10ec1a680870b1e022e19589d90939021e1bb81b08103130c3b187890e9a04443c0407b84761e02037c98100d707a4038406193061f44148897e80bb012403b405b815a02ba02bc77508da1dc2026c72d08da1caa010c21100dd006604080190ea61e5c3b584c5010d006626280190ece1d2c3bc82210042267439240218dbe02643bc876d02a201ea00cc4c500321e94372874f00c21e6200cc4c50042006402d87610dba045c02b40218042087402e84c90099017626486f4804304e426280210ec21ccc36e85a70a16137c299875480431314010820109921f8408d87468043131437b86db00421baa00cc06b0856006436c805d0e5102260e784bc810f1edc08887b0810302043d9877309861f6c378814d0f79016e1c0805a81031e7c3eb87b30de2037c3c181d103fe1dcc10e82330a7628cc04089050fb102063cf87d70de2037c3c181ff0ee608740e882330a72130443b406b8e4601ac36e407b82721cd2038c9ff14220a644c140698f1a1e640e787be80b7087404a405782721cca026c6a50e5d00fe0c681d50315007e1028221073a023c05f80a50a761704519801f13f500b63b483390ee9005e12c82c6802b0a8417f400f843a088410f87f280130054185802d007e005c00781eb0eee1de439a8221073a27bc368812b077215f42bf8589145a28cc271812900ae0022007c4c700d2128c02d8017009a087c1cf810b007e1dac2f8877506ea06941dc812b13de1b443b1857d0afe10342348459145a0a8c03d876f02520cdc02b876d0562003c16c826c80d300fc016877880b7005409f404d807e005439a400f86ea02cc217800f0152024c066814b08760344178400f84a60944007403f802e00b400a803f009a0dd43db807d0f6101360168017002a00fc1cf83b90b12138c01d812b016a1d5201fc73b0e920dd405c873c805b00b4260803f073e1dac3bb817b0e9500fe260802d002e00fc0b787b4807f130400b802d06ea04ac05a816f0f8100b600a873b002a1cd400b8015098208741ba8747040a0bf41cd873c802b005400b802d0ed61edc3d88111022a1bf2016c02d06ea005400b877900fe1d2a016c375002a005c01687c3073a0ee42c484e300761d52016c375073602e41dc8583057200b201dc21d0b8500b637b8761013225ca00ac3af045e005200bc797002e1e8c3cc839b02f61d3a00bc7990ece1e5c1ba84c101461e9200ac017002a02ac016870f0e221bec3818709073605ec11187150982049a016c1e10dd60e6c3748375010d005e00a8017005a00fc44b8a75015613044e7803b047615fc2c18a330572030c02680990e9d01364e7886f100e21c42ae8363146e1f9c424843d0b3e21b2016c03f098201a200bc0170986131c038803b022a00b201dc87b007620ca00bc4c3098e027c29f834d002e013409e81470475005e04f853f069a0e7400b87e90771005600a805b0dca0784375839b0102130404383750e3a1c2c0828718810f0bf4042c2010db902060da845105f900b6016883880d306d4034823b0b12138c0ef80810eea073c3b24081843a115c03ac5c30ebd01a63e087b103ca1d5202dc015006600fe01f87a5073a05a42e4834d077202043cc8355049a20c201fc03f06aa0dd43d887b7049a20fc0828826807f20b401f839b04760bf42be85890402170427181df0ec20d943fc8774807f00fc03f87c2807f2064402881508de1b42016c8330ff600b4418403b90d60b5440440338766168c0a040158766050c1d980150281005e41681d900d214fc409834d112a067a00ac015002d00b61cd817a802f130c263871b002e06240f0845105fa27d40e540178dee1c6c104809a802b00b41a284c3098e00ec04980150b5600f40148087002e01d40b680c703f20ae4019853d013e063a00bc34505560ab402d8279007e0b6c08e8391002e0c1a01dc345007605cc0b68175010a020c0fc808900670d141d782db00660a8412e808b12e200c404380d280670e441818305002e021c0194089811206f424e4089811a064406c8029010e02242008030811b01a40c740898322114c0184087856e05f201dc34505560ab402d803f0b3e00ec034c82d00d100ee4e7803a80e3220c41d880d05aa) (q (ReplayFast.packedGroup 6 0x1cfc3a384e70e890016062801901a20334061810d00fa039c03982db01a600240ad803704c60b0c03d859f01ca077400280bd0f8d001606880cd0db61bcc37280050dc101f603f81790042034406680b501a600dc0468a07013601f2046c059099e00fc04889a4801728cc102837d02ca23bc06b84410015022e0968059005d00e606780eb007101f63a2807d0ee9020605980a50b5e03040f8407b817e09fc07b807a80d31dbc3bb851f0ee9010e01089ed00d227ca011c04300460282016c0b5005901fe0bc807f004101b605a80088063032c010c0d10f7e1e6401080b501b2034c0188179019a00643e087c301161ca4040854e80631bac3cc873d0f821f0c08b876c8043031405a80d30f32023401082db0e7a1f0c10f85550a72170c3aa4021816a0334063808d05b61e6406980d9020600c401080190e521f0403681668043228c0eb87eb10c600840dc408d8f32034c06c808b8f721f043e1808386fa10f44df407381ce023201ac009006a0182037c08300c101a6168899e80cf029407f85af01220c44060897480a302fc1664033801e13bc3fa87f1013e1fda017c0cf026d009637180370dea023c3724007800e261404c80b51425001e5058007016a00cc4c24007800e285a009c15701d200940378013002229a401783cf00ce0bcc0344007930a001c500402581560352003c08b142601cc18580e7063213e451089c900062904553805107de27a40dd80250a32146c53d81ef02b2143c0788195136a0324003407380e627a403c80df05ee287c02c89a9144228740c384810ee901e65378283079e028a03bc07901f101760d581dc8097005401ac03502ae000416d80e901b602c41b780a900ee0174008804a806b019c01a8265079e161c030408d81d2036c032402d805a02544ff808d141102560168095013a27e2025c0db009602c400981ae81d702fc0898a4a8123269c045896c805b27f45038091142100160168004815b02b4002404b80960012037c06f000901a6034800481d30ea400240e7867e001206fc349000903761a3800481b70e1c00240d989920012069c4c5000903462658004819f0eac00240cd82720012063c3c1000903161df800481870e2c00240bf8712001205cc46d015d02de1e78ad0816b0f0c0024027800a0f0c0304005869e009c00240b3930e16bc0458a18816325344a8808b117901c600e8ad2805b01c445340278b46009c01640af87420884514854c815b0e2413f40ab80ba0bd4054c3cf0152006c534409f840a05aa019c09f0066288a054c3d104c2092a03cc20304021c8a01dc0790af212c401d40378dee02a43a487a5006e02ac3f0876102721cc41c28a250ef102ae264803681531d843d286f703061f0a040c06d0b89016e040805b06220c344e140a5932225ac045899281470044568407180e214e2025c387009500ce14c8032813f0a6c019409d852e00ca04dc333006502661498032812b0a440194091851a00ca046c28b0065022e14e8032810b20b40424021870a008203dc07b06b60c8a044c88101c9002600482ad006501fe138803280c30aac030803280db0e341c2821109fe008408c8369100100ce3ca8033098a1ebc03687390dce1d440c187a680db1b9c3a8803300fe08842e1853b09fe12c4036407f8f5a1324019403984c600e2038ca2d0b82166452780eb026a05e2037c07714f20992036c1390e4d011e1d1804680d3054c09880491469018603087d1053a0a4c504404784421412013c047004e00dc1c1806880d70b2c00c4005800a1d0a034c0050eb5011e0028772806f00143ed4033800a1ea2016c0050de1009e00287bc8033001400c400980de01ac4f28070800b009c00280330ef21d9c110877100121d2c2e1807f008e14fc1b98777069a1dbc2638037005a0d4a002c4bb0616009c00280330ef21d9c04484c7008e1dda013c0270122045425d800501161e6404685390a7614fc2e08a33069a01a43dc806d008e1f02036c4bb000a043c01983b3094a131c3df81f7029205e41d78181006e220407e82b5017601b41a84069886a29b403487c08117009c0488115073a12ec00287990f620dd40454091804e1b7437281110dd5009e25d8005012a082c04883770066009c3e140958976001401980950fc2026437b87c3012207fc0e9853d0a7e131c15c834d12e60d4c04985c70fbd026601984bb000a00240bc83990f6e0dd404587a4812b12ec0028033012207fc3e187cd06e6009a048c0330f4902360ff81d280ab01542e3401f82aa007a045c1ff01b502263b887670ef205243ba4085838220ec111885880d70cac0354081939628541878a0c80f70d742a1405b938a0c4c503403f80b602da002c03f000a1d9a01fc5a3000a00fc37281150f4901a626387be807f00143cc403b87e2058a018c47f00d1007e10089a0800b007c3b18005003e1b7a002c01f010200143ba84c100621c943a5876d0ef2041403f876506e600fc3b7403180621d2a002c01f01021dd44e98777040a0ddc3b6839b05fa03b410d876f000a1d92018c15f0ef1007e00f86e1003e00c42608781022a1e22018c01f0062162427184570f0d00c600f878706ee01ea00fc031003e0204042845900760dcc376403b843a00ec1cd86ea810f0444390408588b203ca01dc0850a2500c600f808108b2) (ReplayFast.packedGroup 5 0x69800302f200140038205006e02e406886f3000a000406980370442000c0bc83a100320aec0038205094202d405789ad08ee11cc29c853b0b820f340048745019a0134084838501c6140c00587c88013034c01b8005000e0814068800302f202bc08b8056800f0014001817901b2034c06880370fba08842a785cb09c601d2002c76701a600dc37280310e9d000e00280030ecd0016010800301a600dc37283830e9d000e010800301b2034c01b875f02221dda001c0d901a6034410280090006003c11c85390a7628b45198037007e15ec03d40038012001c0e4820501a603440668019004200340028881010a039411c85070a7610ec27f85210006024c01184d503521c8c00f87248007000400180b5059602b412d80e100510016001800480130044066800900310046009813a800f004409d800700270064001800100a60152003c02103be14ec519820501b2034400380ef00d100460108003019a006400480111102001654780ad00090046069803703be14ec5198205001a109c27f85390b8203441d18077008e0d94206842f040e10dc392803b00be1972006c0d3070a0df439187e302221fb2004c0b50002005c2e382b5007a0282003c0d301a200cc39f40058176000e05a800104f601ba000c001000a04ea000c00102f202d4001802d004e01044cc805a800702d406c80d3000203342678a6f025a01640458a31045a05e403380248003033400180a7146205740628577016a0004030806d058a29a402282db016d000e06285770006036c07382db00e6056c009800906da00e4191400380d60044010800d002a13e400d80d3016a014400382af00061b7438280870e25000e00180a502fe1ff4126881a803702d4025401180220062009c0e70069004603580b5018a02fc06680d100c20194038804f02ea05cc03181a90112010a006c00505c603440068071002213e4027801500822664276813b005e08b40d581dd01ca010a008c019000a00340ae82ca801b03440138aa705c601b427c8177000a04ec000857700f200341e78ad1112e22040ee8195008a012401580130576036405a80070ae6000c05283f302b205fc28886dd0b36020456489aa801b001409d82e309f2034453481ad0036004400e888114760174006403b812e00ea01cc2db0071014e06e805280630e0c0104005800a034406c80d3006e00c437686f30dca020c37a403181a600dc00280cd00fa00c439b82210b861cca018c00501b2034c01b807d045600c42848a3301a201fc3d087a30e9e26dc3cd407f81a2170c3af875d09ce1d5a03ec0d901a2033429c853b145a28cc018807b8e6e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15861 : (runProg 6 (evenMask 217) (s15861,get4 s15861 0) p15861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h12 h40 h64 h72 h76 h80 h84 h88 h103 h120 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have good : Claims4 f s15861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5441 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1502 29),(R (R (R Z7743 u40 40) u104 104) u118 118),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2574 u116 116) u118 118),(R (R (R Z4079 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z5746 u96 96),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,(R Z1813 u103 103),Z3054,Z4435⟩,⟨⟨(R Z559 u76 76),Z6364,(R Z559 u76 76),(R Z559 u76 76)⟩,Z2182,Z3455,(R (R Z4814 u72 72) u87 87)⟩,⟨⟨(R Z1116 u24 24),(R (R Z6856 u40 40) u104 104),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u45 Z2337 45),Z3760,(R (R (R Z4983 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5508 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z7810 u40 40) u104 104) u118 118) u123 123),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2653 u20 20) u56 56),(R (R Z4104 u12 12) u76 76)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5831 u103 103),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,Z1848,(R u45 (R u29 Z3115 29) 45),(R Z4550 u96 96)⟩,⟨⟨(R u80 Z711 80),(R Z6432 u118 118),(R u80 Z711 80),(R u80 Z711 80)⟩,Z2237,Z3528,(R Z4888 u72 72)⟩,⟨⟨Z1353,(R (R Z7129 u40 40) u104 104),Z1353,Z1353⟩,(R u45 Z2394 45),Z3850,(R (R (R Z5009 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5557 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u49 (R u1 Z1675 1) 49),Z2963,Z4170⟩,⟨⟨Z354,Z6004,Z354,Z354⟩,(R Z1948 u40 40),(R u128 (R u120 Z3292 120) 128),Z4663⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z6572 u40 40) u104 104),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,Z2270,Z3619,(R (R Z4931 u12 12) u76 76)⟩,⟨⟨(R Z1408 u123 123),(R (R Z7354 u40 40) u104 104),(R Z1408 u123 123),(R Z1408 u123 123)⟩,(R u128 (R u80 Z2477 80) 128),Z3880,(R (R (R Z5034 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5684 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1755,Z2995,(R Z4318 u86 86)⟩,⟨⟨Z503,(R Z6164 u123 123),Z503,Z503⟩,(R u109 Z2122 109),Z3337,(R (R (R Z4738 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z960 u20 20),(R (R Z6668 u116 116) u123 123),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2316 109),Z3710,(R (R (R Z4965 u12 12) u76 76) u86 86)⟩,⟨⟨(R u29 Z1471 29),Z7581,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2518 113),(R Z4044 u72 72),(R (R Z5056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5456 u86 86) u96 96) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1506 29),(R (R (R Z7770 u40 40) u104 104) u116 116),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2578 49),(R (R Z4086 u12 12) u76 76)⟩,⟨⟨(R u65 Z221 65),Z5777,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1818,Z3061,Z4458⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6372 u40 40) u104 104),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2187,Z3462,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z6861 u40 40) u104 104) u123 123),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2357 109),Z3764,(R (R Z4990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5527 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u29 Z1568 29),Z2743,(R (R Z4114 u12 12) u76 76)⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z5942,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,(R (R Z1867 u104 104) u116 116),(R u109 (R u93 Z3150 93) 109),Z4587⟩,⟨⟨(R Z747 u16 16),Z6496,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z2241 u123 123),Z3542,(R (R (R Z4913 u12 12) u76 76) u103 103)⟩,⟨⟨Z1357,(R (R (R Z7147 u40 40) u104 104) u118 118),Z1357,Z1357⟩,(R u109 Z2409 109),Z3856,(R (R Z5016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5599 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2978,(R Z4198 u87 87)⟩,⟨⟨Z406,(R Z6024 u123 123),Z406,Z406⟩,(R Z1972 u104 104),(R u128 (R u120 Z3304 120) 128),Z4688⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2280,Z3639,(R (R Z4936 u12 12) u76 76)⟩,⟨⟨Z1413,(R (R (R Z7372 u40 40) u104 104) u118 118),Z1413,Z1413⟩,(R u49 Z2497 49),Z3885,(R (R Z5039 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5716 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1761,Z3000,(R Z4346 u86 86)⟩,⟨⟨(R Z509 u76 76),Z6192,(R Z509 u76 76),(R Z509 u76 76)⟩,Z2152,Z3357,(R (R (R Z4742 u12 12) u72 72) u76 76)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z6704 u123 123),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u109 Z2322 109),Z3722,(R (R (R Z4969 u12 12) u76 76) u87 87)⟩,⟨⟨(R u29 Z1476 29),(R (R (R Z7607 u40 40) u104 104) u118 118),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2523 49),(R (R Z4052 u12 12) u76 76),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5472 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1510 29),(R (R (R Z7797 u40 40) u104 104) u116 116),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2590 49),(R (R (R Z4092 u12 12) u76 76) u103 103)⟩,⟨⟨(R u65 Z239 65),(R Z5794 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1826,Z3068,Z4506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6392,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2199,Z3491,(R (R (R Z4851 u72 72) u96 96) u103 103)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7009 u40 40) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2362 109),Z3793,(R (R Z5000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5533 u87 87) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1595 93),Z2802,(R (R Z4119 u12 12) u76 76)⟩,⟨⟨Z310,Z5968,Z310,Z310⟩,(R u45 Z1873 45),(R Z3182 u64 64),(R Z4626 u103 103)⟩,⟨⟨(R u80 Z758 80),(R Z6512 u116 116),(R u80 Z758 80),(R u80 Z758 80)⟩,Z2248,Z3586,(R (R Z4920 u12 12) u76 76)⟩,⟨⟨Z1368,(R (R Z7180 u40 40) u104 104),Z1368,Z1368⟩,(R u109 Z2424 109),Z3868,(R (R (R Z5021 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5614,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1729,Z2986,Z4228⟩,⟨⟨Z459,Z6092,Z459,Z459⟩,Z1996,Z3320,Z4708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6606 u40 40) u104 104) u116 116),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2294 u76 76),Z3649,(R (R (R Z4956 u12 12) u76 76) u86 86)⟩,⟨⟨Z1426,(R (R Z7523 u40 40) u104 104),Z1426,Z1426⟩,(R u113 Z2507 113),(R (R (R Z3976 u12 12) u72 72) u76 76),(R (R Z5044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5723 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1770,Z3009,(R Z4366 u86 86)⟩,⟨⟨(R Z536 u12 12),(R Z6228 u123 123),(R Z536 u12 12),(R Z536 u12 12)⟩,Z2162,Z3399,(R (R (R Z4746 u12 12) u72 72) u76 76)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z6766,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2329,Z3732,(R (R (R Z4973 u12 12) u76 76) u87 87)⟩,⟨⟨(R u93 Z1488 93),(R (R (R Z7706 u40 40) u104 104) u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2527 49),(R (R (R Z4065 u12 12) u76 76) u87 87),(R Z5232 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5487 u86 86) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1553,(R (R (R Z7805 u40 40) u104 104) u116 116),Z1553,Z1553⟩,(R Z2649 u56 56),(R (R Z4099 u12 12) u76 76)⟩,⟨⟨Z263,Z5816,Z263,Z263⟩,Z1833,Z3094,(R Z4526 u96 96)⟩,⟨⟨(R Z695 u16 16),Z6416,(R Z695 u16 16),(R Z695 u16 16)⟩,Z2224,Z3500,(R Z4873 u72 72)⟩,⟨⟨Z1322,(R (R Z7060 u40 40) u104 104),Z1322,Z1322⟩,(R u45 Z2383 45),Z3800,(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5540 u87 87) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z2942 u123 123),Z4138⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5992,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R Z1920 u103 103),(R Z3234 u64 64),(R Z4644 u103 103)⟩,⟨⟨(R u80 Z807 80),(R Z6528 u123 123),(R u80 Z807 80),(R u80 Z807 80)⟩,Z2259,Z3614,(R (R Z4927 u12 12) u76 76)⟩,⟨⟨Z1378,Z7323,Z1378,Z1378⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3876,(R (R (R Z5029 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5662 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1749,Z2991,Z4248⟩,⟨⟨Z491,Z6116,Z491,Z491⟩,(R u45 Z2090 45),Z3328,(R (R (R Z4733 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z907 u20 20),(R Z6632 u116 116),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u45 Z2312 45),Z3680,(R (R (R Z4960 u12 12) u76 76) u86 86)⟩,⟨⟨(R u84 Z1448 84),(R (R (R Z7541 u40 40) u104 104) u118 118),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u113 Z2511 113),(R (R Z4018 u72 72) u103 103),(R (R Z5049 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5729 u96 96) u103 103),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1799,Z3018,(R Z4402 u87 87)⟩,⟨⟨Z555,Z6268,Z555,Z555⟩,Z2177,Z3427,(R (R Z4773 u72 72) u96 96)⟩,⟨⟨(R u29 Z1044 29),Z6809,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2333 45),Z3741,(R (R (R Z4978 u12 12) u76 76) u87 87)⟩,⟨⟨(R u93 Z1495 93),(R (R Z7733 u40 40) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2532 49),(R (R Z4072 u12 12) u76 76),(R (R Z5419 u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5444 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1503 29),(R (R Z7745 u40 40) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2575,(R (R (R Z4080 u12 12) u76 76) u96 96)⟩,⟨⟨(R u84 Z177 84),(R Z5752 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,(R Z1814 u103 103),Z3055,(R Z4438 u103 103)⟩,⟨⟨(R Z560 u76 76),Z6366,(R Z560 u76 76),(R Z560 u76 76)⟩,Z2183,Z3456,(R (R (R Z4815 u72 72) u87 87) u96 96)⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z6857 u40 40) u104 104) u116 116),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2338 45),Z3761,(R (R Z4986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5510 u87 87) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1564 29),(R (R Z7818 u116 116) u118 118),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2654 u20 20) u56 56),(R (R Z4110 u12 12) u76 76)⟩,⟨⟨(R Z295 u72 72),(R Z5837 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1853,(R u45 (R u29 Z3121 29) 45),(R Z4559 u103 103)⟩,⟨⟨(R u80 Z712 80),(R Z6436 u119 119),(R u80 Z712 80),(R u80 Z712 80)⟩,(R Z2238 u123 123),Z3531,(R (R (R Z4906 u12 12) u76 76) u86 86)⟩,⟨⟨Z1354,(R (R Z7137 u40 40) u104 104),Z1354,Z1354⟩,(R u45 Z2396 45),Z3852,(R (R (R Z5010 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5570 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u49 (R u1 Z1678 1) 49),Z2965,Z4178⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z6008 u116 116),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1957,(R u128 (R u120 Z3295 120) 128),Z4668⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z6576,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,Z2271,Z3620,(R (R Z4932 u12 12) u76 76)⟩,⟨⟨(R Z1409 u123 123),(R (R Z7362 u40 40) u104 104),(R Z1409 u123 123),(R Z1409 u123 123)⟩,(R u128 (R u80 Z2480 80) 128),Z3881,(R (R (R Z5035 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5686 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1756,Z2996,(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z504,Z6172,Z504,Z504⟩,Z2136,Z3339,(R (R (R Z4739 u12 12) u72 72) u76 76)⟩,⟨⟨(R u84 Z970 84),(R Z6680 u118 118),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u109 Z2318 109),Z3716,(R (R (R Z4966 u12 12) u76 76) u87 87)⟩,⟨⟨(R u29 Z1472 29),(R (R Z7589 u40 40) u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2519 113),(R Z4046 u72 72),(R Z5108 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5459 u86 86) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1507 29),(R (R (R Z7771 u40 40) u104 104) u118 118),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2579 49),(R (R Z4087 u12 12) u76 76)⟩,⟨⟨(R u65 Z226 65),Z5778,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1820,Z3062,(R Z4470 u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6376,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2189,Z3464,(R Z4840 u72 72)⟩,⟨⟨Z1254,(R (R Z6893 u40 40) u104 104),Z1254,Z1254⟩,(R u109 Z2359 109),Z3767,(R (R (R Z4991 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5529 u87 87),Z35,Z35⟩,(R u29 Z1569 29),Z2754,(R (R Z4115 u12 12) u76 76)⟩,⟨⟨Z300,Z5956,Z300,Z300⟩,(R (R Z1869 u104 104) u116 116),(R u109 (R u93 Z3151 93) 109),Z4595⟩,⟨⟨(R Z748 u16 16),Z6500,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2242,Z3543,(R (R Z4915 u12 12) u76 76)⟩,⟨⟨Z1358,(R (R (R Z7148 u40 40) u104 104) u119 119),Z1358,Z1358⟩,(R u109 Z2412 109),Z3857,(R (R Z5018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5600 u96 96) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2982,Z4204⟩,⟨⟨(R u1 Z408 1),Z6052,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1973 u104 104) u118 118),(R u128 (R u120 Z3307 120) 128),Z4698⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6596 u123 123),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2291 u76 76),Z3641,(R (R (R (R Z4952 u12 12) u76 76) u86 86) u87 87)⟩,⟨⟨Z1414,(R (R (R Z7375 u40 40) u104 104) u123 123),Z1414,Z1414⟩,(R u49 Z2502 49),Z3886,(R (R Z5040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5717 u96 96) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1762,Z3003,(R Z4350 u86 86)⟩,⟨⟨Z512,Z6200,Z512,Z512⟩,Z2156,Z3359,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z6723 u40 40) u104 104),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,(R u109 Z2323 109),Z3725,(R (R (R Z4970 u12 12) u76 76) u87 87)⟩,⟨⟨(R u29 Z1483 29),(R (R Z7689 u40 40) u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2524 49),(R (R Z4055 u12 12) u76 76),(R Z5171 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5483 u86 86) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1532 93),(R (R (R Z7798 u40 40) u104 104) u118 118),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),(R (R Z4094 u12 12) u76 76)⟩,⟨⟨Z247,(R Z5795 u103 103),Z247,Z247⟩,Z1827,Z3072,Z4510⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6396 u123 123),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2209,Z3495,(R (R Z4852 u72 72) u96 96)⟩,⟨⟨Z1304,(R (R (R Z7010 u40 40) u104 104) u116 116),Z1304,Z1304⟩,(R u109 Z2363 109),Z3794,(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5534 u87 87) u96 96) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1627 u16 16) u24 24),Z2807,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨Z315,Z5976,Z315,Z315⟩,(R u109 Z1905 109),Z3183,(R Z4630 u103 103)⟩,⟨⟨(R u80 Z759 80),(R Z6516 u118 118),(R u80 Z759 80),(R u80 Z759 80)⟩,Z2250,Z3589,(R (R (R Z4922 u12 12) u76 76) u86 86)⟩,⟨⟨Z1369,(R (R Z7207 u40 40) u104 104),Z1369,Z1369⟩,Z2435,Z3873,(R (R Z5024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5615,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1730,Z2987,Z4234⟩,⟨⟨Z478,(R Z6096 u123 123),Z478,Z478⟩,(R Z1999 u40 40),Z3324,Z4724⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6608 u40 40) u104 104) u116 116),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2297 45),Z3651,(R (R (R Z4957 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R Z1437 u12 12) u20 20),(R (R Z7531 u40 40) u104 104),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u113 Z2508 113),(R Z3982 u72 72),(R (R Z5045 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5724 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1786,Z3011,(R Z4370 u87 87)⟩,⟨⟨Z550,Z6244,Z550,Z550⟩,Z2170,Z3418,(R (R (R Z4748 u12 12) u72 72) u76 76)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6770,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R u45 Z2330 45),Z3733,(R (R (R Z4974 u12 12) u76 76) u87 87)⟩,⟨⟨(R u93 Z1489 93),(R (R (R Z7708 u40 40) u104 104) u119 119),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2529 49),(R (R (R Z4066 u12 12) u76 76) u87 87),(R Z5234 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5493 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7806 u40 40) u104 104) u116 116) u123 123),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2650 u20 20) u56 56),(R (R Z4100 u12 12) u76 76)⟩,⟨⟨Z267,(R Z5821 u103 103),Z267,Z267⟩,Z1834,(R u128 Z3097 128),(R Z4534 u96 96)⟩,⟨⟨Z696,(R (R Z6418 u40 40) u104 104),Z696,Z696⟩,Z2230,Z3503,(R Z4874 u72 72)⟩,⟨⟨Z1323,(R (R Z7087 u40 40) u104 104),Z1323,Z1323⟩,(R u45 Z2384 45),Z3813,(R (R (R Z5005 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5541 u87 87) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2946,(R Z4146 u96 96)⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z5996,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,Z1924,(R Z3235 u64 64),(R Z4646 u103 103)⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z6536,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,Z2263,Z3615,(R (R Z4928 u12 12) u76 76)⟩,⟨⟨Z1380,(R (R Z7324 u40 40) u104 104),Z1380,Z1380⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3877,(R (R (R Z5030 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5663,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1751,Z2992,Z4250⟩,⟨⟨Z492,Z6120,Z492,Z492⟩,(R u109 Z2110 109),Z3331,(R (R (R Z4734 u12 12) u72 72) u76 76)⟩,⟨⟨(R u84 Z923 84),(R Z6636 u118 118),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z2313 109),Z3684,(R (R (R Z4961 u12 12) u76 76) u86 86)⟩,⟨⟨(R u84 Z1454 84),(R (R (R Z7542 u40 40) u104 104) u119 119),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u113 Z2512 113),(R Z4026 u72 72),(R (R Z5050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5730 u96 96) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1800,Z3021,(R Z4410 u87 87)⟩,⟨⟨Z556,Z6284,Z556,Z556⟩,Z2178,Z3428,(R (R (R Z4802 u72 72) u86 86) u96 96)⟩,⟨⟨(R u29 Z1051 29),(R (R Z6831 u40 40) u104 104),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u45 Z2334 45),Z3756,(R (R Z4979 u12 12) u76 76)⟩,⟨⟨(R u93 Z1499 93),Z7734,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2556 113),(R (R Z4074 u12 12) u76 76),(R (R (R Z5420 u86 86) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5446 u86 86) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1504 29),(R Z7748 u116 116),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2576 49),(R (R Z4083 u12 12) u76 76)⟩,⟨⟨(R u84 Z183 84),(R Z5767 u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1815,Z3056,Z4442⟩,⟨⟨(R Z562 u76 76),Z6368,(R Z562 u76 76),(R Z562 u76 76)⟩,Z2184,Z3458,(R (R Z4819 u72 72) u87 87)⟩,⟨⟨Z1161,(R (R (R Z6858 u40 40) u104 104) u118 118),Z1161,Z1161⟩,(R u45 Z2339 45),Z3762,(R (R Z4988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5521 u87 87) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1566 29),(R u49 Z2682 49),(R (R Z4111 u12 12) u76 76)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z5852,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z1859,(R u109 (R u93 Z3141 93) 109),Z4568⟩,⟨⟨Z722,Z6440,Z722,Z722⟩,(R Z2239 u123 123),Z3533,(R (R (R Z4907 u12 12) u76 76) u87 87)⟩,⟨⟨Z1355,(R (R Z7145 u40 40) u104 104),Z1355,Z1355⟩,(R u45 Z2397 45),Z3854,(R (R (R Z5011 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5588,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u49 (R u1 Z1679 1) 49),Z2975,Z4186⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z6012 u118 118),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1968,(R u128 (R u120 Z3298 120) 128),Z4682⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6580 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2276,Z3632,(R (R Z4934 u12 12) u76 76)⟩,⟨⟨(R Z1410 u123 123),(R (R Z7370 u40 40) u104 104),(R Z1410 u123 123),(R Z1410 u123 123)⟩,(R u49 Z2490 49),Z3882,(R (R Z5036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5701,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1759,Z2997,(R Z4342 u86 86)⟩,⟨⟨(R Z506 u76 76),Z6180,(R Z506 u76 76),(R Z506 u76 76)⟩,Z2150,Z3351,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96)⟩,⟨⟨(R u84 Z971 84),(R Z6692 u119 119),(R u84 Z971 84),(R u84 Z971 84)⟩,(R u109 Z2319 109),Z3718,(R (R (R Z4967 u12 12) u76 76) u87 87)⟩,⟨⟨(R u29 Z1474 29),(R (R Z7597 u40 40) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2521 113),(R (R Z4050 u12 12) u76 76),Z5128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5463 u86 86) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1508 29),(R (R (R Z7774 u40 40) u104 104) u123 123),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2586 49),(R (R (R Z4090 u12 12) u76 76) u103 103)⟩,⟨⟨(R u65 Z227 65),Z5787,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1821,Z3066,Z4490⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6384 u118 118),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2197,Z3465,(R Z4846 u72 72)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6951 u40 40) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2360 109),Z3769,(R (R (R Z4994 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5531 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u93 Z1591 93),(R Z2757 u56 56),(R (R Z4116 u12 12) u76 76)⟩,⟨⟨Z308,Z5960,Z308,Z308⟩,(R (R Z1870 u104 104) u116 116),Z3158,Z4611⟩,⟨⟨(R u80 Z755 80),(R (R Z6504 u40 40) u104 104),(R u80 Z755 80),(R u80 Z755 80)⟩,Z2243,Z3581,(R (R Z4918 u12 12) u76 76)⟩,⟨⟨Z1359,(R (R Z7149 u40 40) u104 104),Z1359,Z1359⟩,(R u109 Z2420 109),Z3861,(R (R Z5019 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z5611,Z88,Z88⟩,(R u113 (R u65 Z1705 65) 113),Z2984,(R Z4210 u96 96)⟩,⟨⟨(R u65 Z434 65),Z6060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1974 u104 104) u118 118),(R u128 (R Z3313 u96 96) 128),Z4702⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6602 u40 40) u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2292 u76 76),Z3642,(R (R (R Z4953 u12 12) u76 76) u86 86)⟩,⟨⟨Z1417,(R (R Z7493 u40 40) u104 104),Z1417,Z1417⟩,(R u49 Z2505 49),(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z5041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5718 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1763,Z3005,(R Z4352 u86 86)⟩,⟨⟨(R Z533 u12 12),Z6208,(R Z533 u12 12),(R Z533 u12 12)⟩,Z2157,Z3395,(R (R (R Z4744 u12 12) u72 72) u76 76)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z6740 u40 40) u104 104),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,(R u109 Z2325 109),Z3726,(R (R (R (R Z4971 u12 12) u76 76) u87 87) u103 103)⟩,⟨⟨(R u93 Z1484 93),(R (R Z7697 u40 40) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),(R (R Z4056 u12 12) u76 76),Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5485 u86 86) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1533 93),(R (R (R Z7801 u40 40) u104 104) u123 123),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2617 113),(R (R Z4095 u12 12) u76 76)⟩,⟨⟨Z261,Z5800,Z261,Z261⟩,Z1828,(R u128 Z3090 128),(R Z4515 u96 96)⟩,⟨⟨Z671,Z6408,Z671,Z671⟩,Z2210,Z3496,(R (R Z4857 u72 72) u96 96)⟩,⟨⟨Z1307,(R (R (R Z7014 u40 40) u104 104) u123 123),Z1307,Z1307⟩,(R u109 Z2364 109),Z3797,(R (R (R Z5002 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5535 u87 87) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1628 u24 24) u64 64),Z2893,(R Z4130 u86 86)⟩,⟨⟨Z320,Z5980,Z320,Z320⟩,(R u109 Z1906 109),(R Z3209 u118 118),(R Z4638 u103 103)⟩,⟨⟨(R u80 Z760 80),(R Z6520 u119 119),(R u80 Z760 80),(R u80 Z760 80)⟩,Z2253,Z3591,(R (R (R Z4923 u12 12) u76 76) u87 87)⟩,⟨⟨Z1370,(R (R (R Z7267 u40 40) u104 104) u118 118),Z1370,Z1370⟩,(R (R Z2456 u40 40) u64 64),Z3874,(R (R Z5027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5616,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1735,Z2988,Z4244⟩,⟨⟨(R Z480 u12 12),Z6104,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z2001 u40 40),Z3325,Z4726⟩,⟨⟨Z883,(R (R (R Z6616 u40 40) u104 104) u119 119),Z883,Z883⟩,(R u45 Z2299 45),Z3672,(R (R (R (R Z4958 u12 12) u76 76) u86 86) u103 103)⟩,⟨⟨(R u84 Z1441 84),(R (R Z7539 u40 40) u104 104),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2509 113),(R (R Z3994 u72 72) u87 87),(R (R Z5046 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5725 u96 96) u103 103),Z141,Z141⟩,Z1788,Z3012,(R (R Z4378 u87 87) u96 96)⟩,⟨⟨Z551,Z6252,Z551,Z551⟩,Z2171,Z3420,(R (R (R Z4749 u12 12) u72 72) u76 76)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z6771 u40 40) u104 104),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R u45 Z2331 45),Z3735,(R (R (R Z4976 u12 12) u76 76) u87 87)⟩,⟨⟨(R u93 Z1490 93),(R (R (R Z7710 u40 40) u104 104) u123 123),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2530 49),(R (R Z4070 u12 12) u76 76),(R Z5289 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5501 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z7808 u40 40) u104 104) u118 118) u119 119),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4102 u12 12) u76 76)⟩,⟨⟨Z282,(R Z5822 u103 103),Z282,Z282⟩,Z1838,(R (R Z3102 u116 116) u123 123),(R Z4542 u96 96)⟩,⟨⟨(R u80 Z708 80),(R (R Z6420 u40 40) u104 104),(R u80 Z708 80),(R u80 Z708 80)⟩,Z2233,Z3505,(R Z4875 u72 72)⟩,⟨⟨Z1327,(R (R Z7099 u40 40) u104 104),Z1327,Z1327⟩,(R u45 Z2385 45),Z3823,(R (R (R Z5006 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5545 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2958,(R Z4158 u103 103)⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R (R Z5998 u40 40) u104 104),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,Z1943,(R (R Z3263 u119 119) u123 123),Z4654⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z6540 u40 40) u104 104),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R Z2266 u12 12),Z3617,(R (R (R Z4929 u12 12) u76 76) u103 103)⟩,⟨⟨Z1394,(R (R Z7345 u40 40) u104 104),Z1394,Z1394⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3878,(R (R (R Z5031 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5665,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1752,Z2993,(R (R Z4313 u86 86) u87 87)⟩,⟨⟨Z495,Z6128,Z495,Z495⟩,(R u109 Z2116 109),Z3333,(R (R (R (R Z4736 u12 12) u72 72) u76 76) u86 86)⟩,⟨⟨(R Z934 u86 86),Z6644,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u109 Z2314 109),Z3688,(R (R (R Z4963 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R Z1462 u76 76) u96 96),(R (R Z7543 u40 40) u104 104),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,(R u113 Z2514 113),(R Z4030 u72 72),(R (R Z5054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5731 u96 96) u103 103),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1811,Z3023,(R Z4414 u87 87)⟩,⟨⟨Z557,(R Z6288 u123 123),Z557,Z557⟩,Z2179,Z3430,(R (R Z4804 u72 72) u86 86)⟩,⟨⟨(R u93 Z1088 93),(R (R Z6840 u40 40) u104 104),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2335 45),Z3758,(R (R (R Z4980 u12 12) u76 76) u96 96)⟩,⟨⟨Z1500,(R (R Z7741 u40 40) u104 104),Z1500,Z1500⟩,(R u113 Z2557 113),(R (R Z4075 u12 12) u76 76),(R (R Z5424 u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5455 u86 86) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1505 29),(R (R Z7769 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2577 49),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z5776,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R Z1817 u103 103),Z3060,Z4450⟩,⟨⟨Z564,(R (R Z6370 u40 40) u104 104),Z564,Z564⟩,Z2185,Z3460,(R (R Z4823 u72 72) u87 87)⟩,⟨⟨Z1167,(R (R Z6860 u40 40) u104 104),Z1167,Z1167⟩,(R u109 Z2356 109),Z3763,(R (R Z4989 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5523 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1567 29),(R (R Z2731 u118 118) u119 119),(R (R Z4112 u12 12) u76 76)⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z5868,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,(R (R Z1865 u104 104) u116 116),(R u109 (R u93 Z3147 93) 109),Z4583⟩,⟨⟨Z724,(R Z6444 u123 123),Z724,Z724⟩,(R Z2240 u123 123),Z3540,(R (R Z4911 u12 12) u76 76)⟩,⟨⟨Z1356,(R (R (R Z7146 u40 40) u104 104) u116 116),Z1356,Z1356⟩,(R u45 Z2398 45),Z3855,(R (R (R Z5013 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5598 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2976,(R Z4194 u86 86)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z6020,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R Z1971 u104 104) u118 118),(R u128 (R u120 Z3301 120) 128),Z4686⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6584 u118 118),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2279,Z3633,(R (R Z4935 u12 12) u76 76)⟩,⟨⟨(R Z1411 u123 123),(R (R (R Z7371 u40 40) u104 104) u116 116),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u49 Z2492 49),Z3884,(R (R Z5037 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5709 u96 96) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1760,Z2998,(R Z4343 u86 86)⟩,⟨⟨(R Z507 u76 76),Z6184,(R Z507 u76 76),(R Z507 u76 76)⟩,Z2151,Z3352,(R (R (R Z4741 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z988 u87 87),(R (R Z6696 u119 119) u123 123),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u109 Z2320 109),Z3719,(R (R (R (R Z4968 u12 12) u76 76) u87 87) u96 96)⟩,⟨⟨(R u29 Z1475 29),(R (R Z7605 u40 40) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2522,(R (R Z4051 u12 12) u76 76),(R Z5139 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5471 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1509 29),(R Z7776 u116 116),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2589 49),(R (R (R Z4091 u12 12) u76 76) u103 103)⟩,⟨⟨(R u65 Z233 65),Z5788,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1822,Z3067,Z4502⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6388 u119 119),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2198,Z3489,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R u93 Z1286 93),(R (R Z6984 u40 40) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2361 109),Z3773,(R (R Z4999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5532 u87 87) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1592 93),Z2801,(R (R Z4118 u12 12) u76 76)⟩,⟨⟨Z309,Z5964,Z309,Z309⟩,Z1871,(R Z3181 u64 64),Z4616⟩,⟨⟨(R u80 Z756 80),Z6508,(R u80 Z756 80),(R u80 Z756 80)⟩,Z2245,Z3585,(R (R Z4919 u12 12) u76 76)⟩,⟨⟨Z1360,(R (R (R Z7150 u40 40) u104 104) u123 123),Z1360,Z1360⟩,(R u109 Z2421 109),Z3866,(R (R Z5020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5612,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1723,Z2985,(R Z4222 u103 103)⟩,⟨⟨Z455,Z6068,Z455,Z455⟩,(R (R Z1976 u104 104) u118 118),Z3318,Z4706⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6604 u40 40) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2293 u76 76),Z3647,(R (R (R (R Z4955 u12 12) u76 76) u86 86) u96 96)⟩,⟨⟨Z1420,(R (R Z7514 u40 40) u104 104),Z1420,Z1420⟩,(R u113 Z2506 113),(R (R (R Z3975 u12 12) u72 72) u76 76),(R (R Z5042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5722 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1765,Z3006,(R Z4362 u86 86)⟩,⟨⟨(R Z534 u12 12),Z6224,(R Z534 u12 12),(R Z534 u12 12)⟩,Z2158,Z3397,(R (R (R Z4745 u12 12) u72 72) u76 76)⟩,⟨⟨(R u84 Z1023 84),(R (R Z6756 u40 40) u104 104),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u109 Z2328 109),Z3729,(R (R (R Z4972 u12 12) u76 76) u87 87)⟩,⟨⟨(R u93 Z1485 93),(R (R Z7705 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2526 49),(R (R (R Z4062 u12 12) u76 76) u86 86),Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5486 u86 86) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1536 93),(R (R (R (R Z7803 u40 40) u104 104) u116 116) u118 118),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R (R Z2626 u116 116) u119 119) u123 123),(R (R Z4096 u12 12) u76 76)⟩,⟨⟨Z262,Z5810,Z262,Z262⟩,Z1832,(R u128 Z3091 128),(R (R Z4522 u96 96) u103 103)⟩,⟨⟨(R Z694 u16 16),Z6412,(R Z694 u16 16),(R Z694 u16 16)⟩,Z2211,Z3498,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨Z1321,(R (R Z7045 u40 40) u104 104),Z1321,Z1321⟩,(R u109 Z2365 109),Z3799,(R (R (R Z5003 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5539 u87 87) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1629 u16 16) u64 64),(R u49 Z2895 49),(R Z4134 u87 87)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5988,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R u109 Z1917 109),Z3211,(R Z4642 u103 103)⟩,⟨⟨Z776,Z6524,Z776,Z776⟩,Z2254,Z3613,(R (R (R Z4926 u12 12) u76 76) u96 96)⟩,⟨⟨Z1375,(R (R Z7312 u40 40) u104 104),Z1375,Z1375⟩,(R (R Z2458 u16 16) u64 64),Z3875,(R (R Z5028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5655 u96 96) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1736,Z2989,Z4246⟩,⟨⟨(R Z483 u12 12),Z6108,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u45 Z2084 45),Z3326,Z4730⟩,⟨⟨(R Z906 u20 20),(R (R (R Z6624 u40 40) u104 104) u123 123),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u45 Z2301 45),Z3677,(R (R (R Z4959 u12 12) u76 76) u86 86)⟩,⟨⟨Z1443,(R (R (R Z7540 u40 40) u104 104) u116 116),Z1443,Z1443⟩,(R u113 Z2510 113),(R (R Z4006 u72 72) u96 96),(R (R Z5048 u12 12) u76 76)⟩⟩,⟨⟨⟨Z148,(R (R Z5727 u96 96) u103 103),Z148,Z148⟩,Z1789,Z3016,(R (R Z4390 u87 87) u103 103)⟩,⟨⟨Z554,Z6256,Z554,Z554⟩,Z2176,Z3422,(R (R (R Z4750 u12 12) u72 72) u76 76)⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R (R Z6798 u40 40) u104 104),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,(R u45 Z2332 45),Z3737,(R (R (R Z4977 u12 12) u76 76) u87 87)⟩,⟨⟨(R u93 Z1492 93),(R Z7716 u123 123),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2531 49),(R (R Z4071 u12 12) u76 76),Z5311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5502 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1556 29),(R (R (R Z7809 u40 40) u104 104) u118 118),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2652 u20 20),(R (R Z4103 u12 12) u76 76)⟩,⟨⟨Z291,(R Z5830 u103 103),Z291,Z291⟩,Z1846,Z3105,(R Z4546 u96 96)⟩,⟨⟨(R u80 Z709 80),Z6424,(R u80 Z709 80),(R u80 Z709 80)⟩,(R Z2236 u123 123),Z3506,(R (R Z4882 u72 72) u103 103)⟩,⟨⟨Z1349,(R (R Z7120 u40 40) u104 104),Z1349,Z1349⟩,(R u45 Z2386 45),Z3830,(R (R (R Z5007 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5556 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u49 (R u1 Z1669 1) 49),Z2959,Z4162⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R (R Z6000 u40 40) u104 104),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,(R Z1946 u40 40),(R u128 Z3291 128),Z4662⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z6564 u123 123),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,Z2269,Z3618,(R (R Z4930 u12 12) u76 76)⟩,⟨⟨Z1407,Z7346,Z1407,Z1407⟩,(R u128 (R u80 Z2471 80) 128),Z3879,(R (R (R Z5033 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5670,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1753,Z2994,(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z502,(R (R Z6140 u40 40) u104 104),Z502,Z502⟩,(R u109 Z2121 109),Z3335,(R (R (R (R Z4737 u12 12) u72 72) u76 76) u87 87)⟩,⟨⟨(R Z959 u20 20),(R Z6648 u123 123),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2315 109),Z3708,(R (R (R Z4964 u12 12) u76 76) u86 86)⟩,⟨⟨(R u29 Z1468 29),(R (R (R Z7544 u40 40) u104 104) u123 123),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2517 113),(R Z4042 u72 72),(R (R Z5055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5737 u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R Z1812 u103 103),Z3052,(R Z4418 u87 87)⟩,⟨⟨Z558,Z6360,Z558,Z558⟩,Z2180,Z3452,(R (R Z4811 u72 72) u86 86)⟩,⟨⟨Z1114,(R (R Z6848 u40 40) u104 104),Z1114,Z1114⟩,(R u45 Z2336 45),Z3759,(R (R Z4981 u12 12) u76 76)⟩,⟨⟨(R u29 Z1501 29),(R (R (R Z7742 u40 40) u104 104) u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2558 113),(R (R Z4076 u12 12) u76 76),(R (R Z5429 u86 86) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15861 ok15861)
