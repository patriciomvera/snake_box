import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s38092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391773) (lf 8707601870102859120652) (lf 155653)) (node (lf 794689) (lf 864790095440904244) (lf 9445615772429915291704) (lf 794689)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1153059503383511062) (lf 17114603743) (lf 17114603743))) (node (node (lf 79174032212100) (lf 3539277) (lf 9445471637450629873684) (lf 79174032212100)) (node (lf 59926672416781) (lf 1135023667417153620) (lf 9076870068527682142312) (lf 59926672416781)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 891813891691561016) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288473615) (lf 3416479) (lf 8781541974282720559126) (lf 3288473615)) (node (lf 106114751783085) (lf 105562780467216) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449665551) (lf 139654889193596) (lf 7449665551) (lf 7449665551)) (node (lf 1990771) (lf 1130538762238869612) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 7674638259462424887334) (lf 118208171532435)) (node (lf 135802505339063) (lf 7896161312436369653788) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 698140415144149006) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 8707610875103090622472) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3440941) (lf 6051207674188580175886) (lf 1335435)) (node (lf 810742502000967812) (lf 954863182198366262) (lf 9076870042139403075640) (lf 810742502000967812)) (node (lf 8523341855) (lf 9371954890327439704108) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1130533259848810532) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 8560172037099036901396) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 17047249022) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 891820488761327684) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015049) (lf 878287698908119056) (lf 6789149506826970382372) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 6346391615862070296604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 792718755695558664) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549875) (lf 5460875831733246869512) (lf 16980549875) (lf 16980549875))) (node (node (lf 466965) (lf 810734798842003486) (lf 8707800042780114944038) (lf 466965)) (node (lf 3825655861) (lf 7527055295275178770462) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 1130531059349127182) (lf 679963) (lf 679963)) (node (lf 70927023792239) (lf 8560117987306438590472) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 9445480641351349747726) (lf 11074117765)) (node (lf 3288653861) (lf 1008913531800387648) (lf 8781695121958818873412) (lf 3288653861)) (node (lf 96718788228421268288241712) (lf 105564793733166) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 1130517866820010022) (lf 1925351) (lf 1925351))) (node (node (lf 6346382602072256233604) (lf 3195235) (lf 9076843000750429503508) (lf 6346382602072256233604)) (node (lf 34637770711055) (lf 7084261372214724771856) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 9371900858127027437632) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1130517868967493702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 9445525689442251440164) (lf 10134659219)) (node (lf 99517816152213) (lf 8264916049926136627228) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 1098963530357309448) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783975) (lf 7305577260705321746440) (lf 17114783975) (lf 17114783975))) (node (node (lf 846763051944411276) (lf 1008893184392585246) (lf 8781478938181588418608) (lf 846763051944411276)) (node (lf 417835) (lf 7527136360068471586846) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 882790749048438804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889394241) (lf 8707754990291166740488) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 8781713106670514438158) (lf 11208302727)) (node (lf 3825606665) (lf 138551552344136) (lf 9076843028238220197958) (lf 3825606665)) (node (lf 1614019) (lf 7084369478396991160372) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1130511270421233712) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938927759) (lf 3482023) (lf 9002803823975835500566) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 783705504831881232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1130537660848177232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 878288799225069596) (lf 9445624768634053771300) (lf 117110136283283)) (node (lf 31339772698647) (lf 7896026204447548293148) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 828747552983023628) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023609) (lf 9076473698983914684424) (lf 2023609) (lf 2023609))) (node (node (lf 4362330141) (lf 918828892922937388) (lf 8707800048277673082928) (lf 4362330141)) (node (lf 2056347) (lf 138549069316126) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 1130494776001740822) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 8781713103371979554824) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 3359007) (lf 7674638245168773726220) (lf 548875)) (node (lf 352291) (lf 954862082686738484) (lf 8781541992974418231352) (lf 352291)) (node (lf 16980091053) (lf 918828887084433452) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 1130500274499485732) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739467) (lf 3457359) (lf 7674638249566820237332) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 1144031961552699459) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023044231) (lf 139650057355316) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 1044936279022436408) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175837705) (lf 3539325) (lf 8707800033984021921814) (lf 26939175837705)) (node (lf 864788446912544912) (lf 7822338300747308433424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12322920488879407054862) (lf 1130480481410842632) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662515) (lf 1153059509289091182) (lf 16443662515) (lf 16443662515))) (node (node (lf 819742003734659206) (lf 10940022812) (lf 7231952430489609371686) (lf 819742003734659206)) (node (lf 100617327796375) (lf 9298122869240100470812) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255893) (lf 1130494775464869902) (lf 15101255893) (lf 15101255893)) (node (lf 70926889558125) (lf 6789194527430081380360) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 6493992582353198022670) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1135007169977540662) (lf 8707755023276515573828) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 810743595270570030) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 1107975678689460260) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 3391835) (lf 7674737328758622568468) (lf 95118293049483)) (node (lf 130303739076749) (lf 6420169578360718196752) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101424440460528091144) (lf 9371954895824997842998) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 1130517868833275972) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 774698305241579536) (lf 8707610890496253411364) (lf 114908697043081)) (node (lf 64325255864371) (lf 7084261378811794538524) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034097808) (lf 882790748243132424) (lf 15034097808) (lf 15034097808)) (node (lf 16980549813) (lf 6493893499862860808200) (lf 16980549813) (lf 16980549813))) (node (node (lf 237595) (lf 864777994370547742) (lf 9003056034351061729318) (lf 237595)) (node (lf 4362543157) (lf 6715425577628246376478) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1130534357884059662) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634616894) (lf 9076626821371245559816) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 8781442890692871716878) (lf 13221798021)) (node (lf 3825606695) (lf 1135012670153392192) (lf 8781713136357328388164) (lf 3825606695)) (node (lf 141300197728433) (lf 8265060175009817395246) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 1130533259983028262) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 6493992586751244533782) (lf 7527046286980775231620)) (node (lf 91277957880799342247591950) (lf 86871082516496) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 138551351017536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 1130533262130511942) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 8707691955289546227748) (lf 14161207443)) (node (lf 101716973625493) (lf 7084333436405832597532) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 1153006725885853704) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 8781316786604770230280) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 13087522846) (lf 7674728336952530599984) (lf 8117414155484147122316)) (node (lf 1548459) (lf 105563719991326) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1130517865612050452) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002305) (lf 9445624753240890982408) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 6051207677487115059220) (lf 13355835527)) (node (lf 1400875) (lf 963882476215304259) (lf 9445795924111591833670) (lf 1400875)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130517867491098672) (lf 16443580645) (lf 16443580645))) (node (node (lf 711647915559436422) (lf 3277173) (lf 7674674279463350894614) (lf 711647915559436422)) (node (lf 8781505959233624260750) (lf 7084360451406527102992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 117661971955796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1130533264412213352) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 819744752848519196) (lf 9076734923155465437220) (lf 810733704834072708)) (node (lf 65424633258023) (lf 7822284264148849655836) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419007622332438) (lf 891797947766325260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007273) (lf 6789140484234552836104) (lf 2007273) (lf 2007273))) (node (node (lf 794655) (lf 11543273516) (lf 9076843016143592292400) (lf 794655)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 882790749182656534) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 9445804897225986129928) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8707754992490189996044) (lf 1204357)) (node (lf 1400995) (lf 12080930868) (lf 8781587028970692018232) (lf 1400995)) (node (lf 4362592303) (lf 8265060173910305767468) (lf 4362592303) (lf 4362592303)) (node (lf 8657838161) (lf 891802890870751259) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476787339) (lf 3375445) (lf 7305739396888977145876) (lf 11476787339)) (node (lf 97318390292645) (lf 15033983072) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 9371810780636921724982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 1071957876786708536) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398541) (lf 3441023) (lf 8707908120375079010326) (lf 44533509398541)) (node (lf 105564995960976) (lf 116557896908816) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 1130484879457419272) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851398) (lf 1134992876326379548) (lf 9002839861568947552294) (lf 963870386419851398)) (node (lf 7010591510958326464662) (lf 9372080982320913285148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034138836) (lf 1130504671069667342) (lf 15034138836) (lf 15034138836)) (node (lf 114852675792889672121417788) (lf 8560081958509419560968) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 7674584203072756809742) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 918839882200670272) (lf 9445624786226239815748) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 7527091332868290822190) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 1130500274633703462) (lf 942147) (lf 942147))) (node (node (lf 112709673787525) (lf 3318163) (lf 9076689878363098628116) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 7526974222785304559632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630859) (lf 12885491776) (lf 630859) (lf 630859)) (node (lf 1925227) (lf 1130533261996294212) (lf 1925227) (lf 1925227))) (node (node (lf 936828446616682632) (lf 810737552788455440) (lf 6789194542823244169252) (lf 936828446616682632)) (node (lf 64325255864341) (lf 8264852999531353325596) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 936833943771676680) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8559928836122088685576) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 918821190502998046) (lf 9076861025044543668262) (lf 1269907)) (node (lf 106115288719541) (lf 98966650126366) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130485979774369812) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106302) (lf 8560172030501967134728) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 8560172033800502018062) (lf 4764803079)) (node (lf 7046897703) (lf 1144021520621748288) (lf 8707800060372300988486) (lf 7046897703)) (node (lf 1153027620231151800) (lf 116559910174766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130537658029604902) (lf 1990819) (lf 1990819))) (node (node (lf 2080514063) (lf 3178861) (lf 8707601875600417259542) (lf 2080514063)) (node (lf 97318524510351) (lf 6641602564839673528336) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 14227767368) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944442740780) (lf 1130538759688732742) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 29139004465171) (lf 13087408144) (lf 7674728330355460833316) (lf 29139004465171)) (node (lf 134702322458773) (lf 810733699665920028) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 698139315498287116) (lf 16443482325) (lf 16443482325)) (node (lf 16577896681) (lf 6493929528659879837704) (lf 16577896681) (lf 16577896681))) (node (node (lf 105014031999119) (lf 1144001175226966046) (lf 9445615768031868780592) (lf 105014031999119)) (node (lf 1564843) (lf 7896125284738862252062) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1130533258775068692) (lf 6241820701) (lf 6241820701)) (node (lf 17249050849) (lf 9002947931467330224136) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7674521155976508391444) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 13691805772) (lf 9076843033735778336848) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 954862082686779444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130533260654116912) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 3252619) (lf 7305793441184017317910) (lf 783713206178758790)) (node (lf 26941189365777) (lf 98965710602256) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132620) (lf 139652204838996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 1130537662458789992) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519248516) (lf 89620667236380) (lf 9076843009546522525732) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 9371810766343270563868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650899) (lf 1044920335097200652) (lf 16577650899) (lf 16577650899)) (node (lf 17248886969) (lf 8707601867903835865096) (lf 17248886969) (lf 17248886969))) (node (node (lf 237585) (lf 95668450951214) (lf 9445804919216218685488) (lf 237585)) (node (lf 8389107765) (lf 7822230229749414133804) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1130517865746268182) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 6493893502061884063756) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 8781713105571002810380) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 9003056044246666379320) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 116559775957036) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 936838892849070116) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217707533) (lf 3490133) (lf 8781478922788425629716) (lf 42334217707533)) (node (lf 130303739125925) (lf 16913031292) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1107986673805738040) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219409) (lf 3211649) (lf 9445795897723312766998) (lf 5436219409)) (node (lf 12282405043) (lf 9371954874934276915216) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 738675560167014408) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781798452) (lf 7674476113383164837896) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 188425) (lf 1144021518205829148) (lf 8560181054193896308774) (lf 188425)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1130512367651176462) (lf 778323) (lf 778323)) (node (lf 9445872513900345000124) (lf 9445525674049088651272) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 9002749776382260445198) (lf 10000343173)) (node (lf 1035927981531652258) (lf 954870336271843392) (lf 9002947964452679057476) (lf 1035927981531652258)) (node (lf 4362543153) (lf 9371765740242601426990) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 1130511269750145062) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3473761) (lf 8781587009179482718228) (lf 95118293049477)) (node (lf 26941189316623) (lf 9371648630159615164432) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1130538759554515012) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 878307490117713936) (lf 8560081973902582349860) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 7084324429206577840156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1062934733338279944) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 6051198663690790535176) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 33537050976269) (lf 954870333990141982) (lf 7305739412282139934768) (lf 33537050976269)) (node (lf 105565532897460) (lf 100066161770526) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 2105473) (lf 9076680864566774104072) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 8781587005880947834894) (lf 4764917767)) (node (lf 7046832165) (lf 589859) (lf 9445669823322025230406) (lf 7046832165)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1153059504457252902) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 3309933) (lf 7231916392896497319958) (lf 87420906365067)) (node (lf 131403519221903) (lf 94567664025616) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 17046683720) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1062963871671484496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 1143993478645571600) (lf 8707755005684329529380) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 9371756723147742019612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 747682759690207244) (lf 16443416725) (lf 16443416725)) (node (lf 2105591) (lf 7674521149379438624776) (lf 2105591) (lf 2105591))) (node (node (lf 999903581552459918) (lf 864785690951942188) (lf 8781541988576371720240) (lf 999903581552459918)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1153059503249293332) (lf 15101305037) (lf 15101305037)) (node (lf 1157564759124213952) (lf 8781695088973470040072) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4899086345) (lf 3391821) (lf 6789140490831622602772) (lf 4899086345)) (node (lf 8633859947400709554314) (lf 14227767331) (lf 9445795929609149972560) (lf 8633859947400709554314)) (node (lf 954875284410613892) (lf 112162266251316) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369543845) (lf 1130538758212337712) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3187075) (lf 8781532967083465801750) (lf 26939175854093)) (node (lf 4362477613) (lf 864770298124697616) (lf 4362477613) (lf 4362477613)) (node (lf 7449747527) (lf 9372081014206750490710) (lf 7449747527) (lf 7449747527)) (node (lf 131407344877742) (lf 1071986464089030764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838725143) (lf 918841536836894748) (lf 9445795905419894161444) (lf 5838725143)) (node (lf 101717107957927) (lf 7822338307344378200092) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 1071941932861472780) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 6494001586253917896712) (lf 2056315) (lf 2056315))) (node (node (lf 6509797393) (lf 11678277678) (lf 8560172056890246201400) (lf 6509797393)) (node (lf 12953559221) (lf 7527091331768779194412) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 1130533258909286422) (lf 1040479) (lf 1040479)) (node (lf 3162383) (lf 9445372553860781031436) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 7674593209172499939340) (lf 286725)) (node (lf 6510092305) (lf 864790088998453300) (lf 7674737348549831868472) (lf 6510092305)) (node (lf 12685058205) (lf 8265006130714777223212) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 747687708499165220) (lf 15101321375) (lf 15101321375))) (node (node (lf 9195012228) (lf 3359055) (lf 6789149498030877360148) (lf 9195012228)) (node (lf 59926403915789) (lf 1144030864524427348) (lf 9076870070726705397868) (lf 59926403915789)) (node (lf 5839069255) (lf 9298167918430513791028) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 1130512370469748792) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957263) (lf 3441021) (lf 9076689879462610255894) (lf 5435957263)) (node (lf 97318524526737) (lf 9298023783451228373008) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920488879407054918) (lf 138002668584987) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7986913395) (lf 1153059509154873452) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 963877533110681628) (lf 8560081975002093977638) (lf 100615985488007)) (node (lf 101717107859607) (lf 116558702215196) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1130485979371716622) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 8781397851398063046664) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3457325) (lf 7231799294908138962958) (lf 1597579)) (node (lf 1026919682631049378) (lf 1008906383028650038) (lf 9445804923614265196600) (lf 1026919682631049378)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1071946881670430756) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3473751) (lf 8707745989688981749780) (lf 86321394720907)) (node (lf 103915728511117) (lf 1144052852273938499) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 891820486613844036) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 734173610343907344) (lf 7305658340891777351716) (lf 114908697059465)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 15034097868) (lf 1130500272620437512) (lf 15034097868) (lf 15034097868)) (node (lf 16443662517) (lf 5534662808028219293704) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825377289) (lf 819744752982736926) (lf 8781587019075087368230) (lf 3825377289)) (node (lf 3825655861) (lf 7895990176750040891422) (lf 3825655861) (lf 3825655861)) (node (lf 614427) (lf 1062934733740933134) (lf 614427) (lf 614427)) (node (lf 69826975227999) (lf 8707691939896383438856) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 7231916388498450808846) (lf 13221601413)) (node (lf 3825524773) (lf 12886237248) (lf 9003056050843736145988) (lf 3825524773)) (node (lf 106115691389105) (lf 9298023799943902789678) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887))) (node (node (lf 7526974222789667537028) (lf 3260771) (lf 9076861015148939018260) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 711647910793822224) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 117660629778496) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 954852740864573456) (lf 7305739405685070168100) (lf 12013707411)) (node (lf 134702322573461) (lf 94568469331996) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879316) (lf 1130537656016338952) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783959) (lf 7674512142180183867400) (lf 17114783959) (lf 17114783959))) (node (node (lf 990878240020267148) (lf 1008913529518686238) (lf 9076626843361478115376) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 7822284265248361283614) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 891797948303196180) (lf 1810525) (lf 1810525)) (node (lf 1729453183866765376) (lf 8781541966586139164680) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 9076861011850404134926) (lf 13355786375)) (node (lf 7046897713) (lf 139646433034307) (lf 9445777909713082318918) (lf 7046897713)) (node (lf 1630403) (lf 100067638165556) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 891809493645049904) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3178869) (lf 9076590800270807924758) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 7527055287578597376016) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 138552156323916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1130538760359821392) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626117) (lf 878296495806578716) (lf 8560226089090658467876) (lf 99516339626117)) (node (lf 65424767508519) (lf 100066027552796) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 1130504670935449612) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985321) (lf 9445408580458776805384) (lf 17248985321) (lf 17248985321))) (node (node (lf 6509813789) (lf 918841537910636588) (lf 8781587024572645507120) (lf 6509813789)) (node (lf 9224227824150015983770) (lf 139648580960286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 792718756635082774) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 9076861008551869251592) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 7305739392490930634764) (lf 77978150488493595035746308)) (node (lf 417827) (lf 963869287243235380) (lf 9445624779629170049080) (lf 417827)) (node (lf 16980091037) (lf 11543314476) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3490127) (lf 8707655917696434176020) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 15033172003) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200121538) (lf 7527136373262611120182) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927719) (lf 1130531062167699512) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3359103) (lf 8781587010278994346006) (lf 44531361882121)) (node (lf 105564995961004) (lf 112159850332176) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407022094) (lf 698136016694919176) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 963857191810515078) (lf 10469531676) (lf 8560118003799113007142) (lf 963857191810515078)) (node (lf 135801968418967) (lf 123155772080156) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761493) (lf 792718756098211854) (lf 1761493) (lf 1761493)) (node (lf 68727329366109) (lf 7231916385199915925512) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 3408175) (lf 6789140487533087719438) (lf 1089541)) (node (lf 1368103) (lf 105564055601216) (lf 8781541999571487998020) (lf 1368103)) (node (lf 12819292335) (lf 7527082325669036064814) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1153011674963247140) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3440987) (lf 8560181044298291658772) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 6641530507245635469328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532526851584983048) (lf 138550679928886) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047258185) (lf 1044942876092203076) (lf 7047258185) (lf 7047258185))) (node (node (lf 114910844559501) (lf 783715955024183312) (lf 8781397866791225835556) (lf 114910844559501)) (node (lf 64324987412517) (lf 711654507863588892) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734800) (lf 1130511267736879112) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443547829) (lf 6789041405042750504968) (lf 16443547829) (lf 16443547829))) (node (node (lf 253979) (lf 878307491057238046) (lf 9076843010646034153510) (lf 253979)) (node (lf 4362543157) (lf 7084360459103108497438) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1130538755930636302) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186097745982) (lf 9445561702846107680776) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9445525677347623534606) (lf 1105927)) (node (lf 3288653833) (lf 1135012667535679552) (lf 9445795923012080205892) (lf 3288653833)) (node (lf 141300197695665) (lf 112161863598126) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 1071947981182058534) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 7305649325995941199894) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 9297870661063897497616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 139650862661696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590572) (lf 1071965573368102982) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 8781478931584518651940) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 7527055294175667142684) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 1153059502443986952) (lf 16443416787) (lf 16443416787)) (node (lf 140204310192311) (lf 9002677715489687502856) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 8560172052492199690288) (lf 1302559)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1044920335634071572) (lf 6510321693) (lf 6510321693)) (node (lf 17249067233) (lf 8560226073697495678984) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 6789077440436839301140) (lf 11208417415)) (node (lf 3154485291) (lf 1008918479804039244) (lf 8707908152260916215888) (lf 3154485291)) (node (lf 46734412161093) (lf 105565196386356) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1044931880975925296) (lf 15638241477) (lf 15638241477))) (node (node (lf 783705509597364358) (lf 3309941) (lf 8707691947592964833302) (lf 783705509597364358)) (node (lf 1450033) (lf 7527082309176361648144) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 123159530176596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735147) (lf 1071984265065775208) (lf 8523735147) (lf 8523735147))) (node (node (lf 954848892909928580) (lf 864780749122306076) (lf 9445669804630327558180) (lf 954848892909928580)) (node (lf 65424633159703) (lf 7896071240443822080028) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248573974) (lf 1130512367516958732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443580601) (lf 7305649318299359805448) (lf 16443580601) (lf 16443580601))) (node (node (lf 4362330129) (lf 13087637548) (lf 9445777897618454413360) (lf 4362330129)) (node (lf 8389140541) (lf 95669054717996) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1130511268676403222) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 9076897037348888281096) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 8707800028486463782924) (lf 1335429)) (node (lf 1466531) (lf 12080144436) (lf 9445669815625443835960) (lf 1466531)) (node (lf 4362592287) (lf 112161729380396) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 891802896575283236) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13624270987) (lf 3391829) (lf 7674674278363839266836) (lf 13624270987)) (node (lf 97318390292621) (lf 16912449571) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 963870381587365942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1130534360702631992) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473609) (lf 3473791) (lf 8781695096670051434518) (lf 3288473609)) (node (lf 105564995944592) (lf 117657408552976) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 698140414741495816) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415253) (lf 6493884492663606050824) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 188437) (lf 1135014318951071772) (lf 9445561719338782097446) (lf 188437)) (node (lf 9076653869361651925158) (lf 6420241643651337650206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 882790748645785614) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 8707655911099364409352) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 8560027918612425900046) (lf 4630683653)) (node (lf 100617059360903) (lf 918841539252813888) (lf 8560226106682844512324) (lf 100617059360903)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 942115) (lf 828753601303609382) (lf 942115) (lf 942115))) (node (node (lf 95118293082253) (lf 3375457) (lf 9445624759837960749076) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 7822122127965194256400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 7822338327135587500096) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1071964473856475204) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 810727102260609040) (lf 7231916400593078714404) (lf 936845489248256140)) (node (lf 64324987297813) (lf 86871887822876) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1130517864806744072) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260759) (lf 8707502788712033533960) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269899) (lf 918841536971112478) (lf 9445795906519405789222) (lf 1269899)) (node (lf 12416639157) (lf 7084369466302363254814) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 738675560972320788) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 8707745983091911983112) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 8560181040999756775438) (lf 2617368583)) (node (lf 7046750217) (lf 112163272884296) (lf 8781587036667273412678) (lf 7046750217)) (node (lf 1153027620231151792) (lf 117659421818926) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 1107976778201088038) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154255887) (lf 3195245) (lf 6494001593950499291158) (lf 3154255887)) (node (lf 105015240155303) (lf 7084324422609508073488) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 14362001480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1153059506604736582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3557007381) (lf 1134996725959720976) (lf 8560172045895129923620) (lf 3557007381)) (node (lf 6936804533563976614036) (lf 7896017197248293535772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 1130484879725854732) (lf 14832803989) (lf 14832803989)) (node (lf 2023669) (lf 6789077433839769534472) (lf 2023669) (lf 2023669))) (node (node (lf 855771350710796430) (lf 1144021518340046878) (lf 7674737344151785357360) (lf 855771350710796430)) (node (lf 1564827) (lf 112160789856286) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1071941933398343700) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 9076734907762302648328) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1122313) (lf 3424585) (lf 8559964871516177481748) (lf 1122313)) (node (lf 15772000427) (lf 1135019264605519939) (lf 9445777915210640457808) (lf 15772000427)) (node (lf 125908377247941) (lf 12080185396) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1071953478740197424) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3277175) (lf 7674728322658879438870) (lf 1187857)) (node (lf 4362477615) (lf 7084369458605781860368) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 123159664394326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 1108013062084804712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 85766739353628) (lf 9445777891021384646692) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 918820090991411228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134423) (lf 1130531059214909452) (lf 14430134423) (lf 14430134423)) (node (lf 2105529) (lf 9002749773083725561864) (lf 2105529) (lf 2105529))) (node (node (lf 532509) (lf 107214061240366) (lf 9445840948013237714992) (lf 532509)) (node (lf 4094009373) (lf 8264952087519248678956) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1044920335768289302) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 7674485122781442850828) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 9445804899425009385484) (lf 1335431)) (node (lf 99517413499013) (lf 864791188510081078) (lf 9445777902016500924472) (lf 99517413499013)) (node (lf 8523341879) (lf 117659287601196) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 1044925283906158628) (lf 17248821469) (lf 17248821469))) (node (node (lf 42334217805837) (lf 3539285) (lf 9002839851673342902292) (lf 42334217805837)) (node (lf 130303739125901) (lf 17046683683) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 112162400469046) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1130538758749208632) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724190736521) (lf 1597475) (lf 9076870023447705403414) (lf 79724190736521)) (node (lf 12148170899) (lf 138548129792016) (lf 12148170899) (lf 12148170899)) (node (lf 6510223377) (lf 1130493675550572552) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781667380) (lf 8559919828922833928200) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 466967) (lf 774706001822973982) (lf 8707755006783841157158) (lf 466967)) (node (lf 9076653868811560468630) (lf 94568603549726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 936833944174329870) (lf 778315) (lf 778315)) (node (lf 9445872513899808129212) (lf 7231952413996934955016) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 9076536752677232869390) (lf 11074084997)) (node (lf 1035923583015338118) (lf 963875884313002048) (lf 9076734940747651481668) (lf 1035923583015338118)) (node (lf 70922862534705) (lf 7527136368864564609070) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990885) (lf 891803996086911014) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3490145) (lf 9076734914359372414996) (lf 112710479093893)) (node (lf 61026184060967) (lf 6420178585559972954128) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 9371864829330008408128) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1153029265336860699) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 89619861930000) (lf 8707655926492527198244) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 7527046286976412385308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 1130533257969762312) (lf 64327135158293) (lf 64327135158293)) (node (lf 113039213249465437307715638) (lf 6493920521460625080328) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 51129237020685) (lf 963859941058854942) (lf 7674674293757002055728) (lf 51129237020685)) (node (lf 499755) (lf 9297978755151535980574) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 792718756500865044) (lf 1728667) (lf 1728667)) (node (lf 70927023841377) (lf 9445615746041636225032) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 9445669792535699652622) (lf 4765048839)) (node (lf 3825508361) (lf 589891) (lf 8707908146763358076998) (lf 3825508361)) (node (lf 581699) (lf 9371954891426951331886) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 828759098861748272) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 3342701) (lf 7674638250666331865110) (lf 96216999387275)) (node (lf 131403384971407) (lf 9297933711458680799248) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1144052852273938504) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1130533262801600592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 1144021517400522768) (lf 8781541981979301953572) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7084369465202851627036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1130494775330652172) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001657) (lf 8559964864919107715080) (lf 17249001657) (lf 17249001657))) (node (node (lf 8191210140077751713934) (lf 878307491996762156) (lf 9002902917461288992816) (lf 8191210140077751713934)) (node (lf 2056371) (lf 8265105202209998159902) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 738675561106538518) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 9003056017858387312648) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598025) (lf 3440973) (lf 7305649324896429572116) (lf 598025)) (node (lf 1417261) (lf 14227767363) (lf 8781713156148537688168) (lf 1417261)) (node (lf 1026932878448541828) (lf 7896161325630509187124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041038983332) (lf 1153059505128341552) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 3219847) (lf 9445615753738217619478) (lf 44531361898509)) (node (lf 3288702993) (lf 7527136352371890192400) (lf 3288702993) (lf 3288702993)) (node (lf 5436399631) (lf 138553498501216) (lf 5436399631) (lf 5436399631)) (node (lf 139654017663150) (lf 1130534364192292972) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5838921751) (lf 954852741669879836) (lf 9445804912619148918820) (lf 5838921751)) (node (lf 101717107957911) (lf 7896125283639350624284) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 1130534357749841932) (lf 14430036119) (lf 14430036119)) (node (lf 1024123) (lf 6789149491433807593480) (lf 1024123) (lf 1024123))) (node (node (lf 6510092317) (lf 11677491246) (lf 8707746009480191049784) (lf 6510092317)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 1071941933532561430) (lf 778271) (lf 778271)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286727) (lf 3490077) (lf 6789194529629104635916) (lf 286727)) (node (lf 303139) (lf 98960878886964) (lf 8560181064089500958776) (lf 303139)) (node (lf 16980091061) (lf 105564659515436) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1130494776941264932) (lf 17114587351) (lf 17114587351))) (node (node (lf 9664798854) (lf 3408207) (lf 7305658332095684329492) (lf 9664798854)) (node (lf 90671650296583557193433100) (lf 14362001475) (lf 9445804952201567518828) (lf 90671650296583557193433100)) (node (lf 47833655336967) (lf 9371954894725486215220) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274535) (lf 936849887965347896) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 3473789) (lf 9445624760937472376854) (lf 44533509398543)) (node (lf 106114751783057) (lf 9371810759746200797200) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322848423588385046542) (lf 138004279394331) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577896691) (lf 1130537662861443182) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 1008895937198424092) (lf 9076590809066900946982) (lf 118208171532423)) (node (lf 135802102669479) (lf 9371900838335818137628) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 9002758780282980319240) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3506477) (lf 7305586271203111387150) (lf 1335443)) (node (lf 1026915284114751620) (lf 12215148598) (lf 7674737355146901635140) (lf 1026915284114751620)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1130534359360454692) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3490135) (lf 8781532965983954173972) (lf 95117487743115)) (node (lf 130304007577741) (lf 5829873768000938803216) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 123157516910646) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 711647910458277904) (lf 7674593222366639472676) (lf 114910844559503)) (node (lf 31339638579237) (lf 6641539521041959993372) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027423888) (lf 828747552714588168) (lf 14027423888) (lf 14027423888)) (node (lf 16980549861) (lf 6051171642093026263048) (lf 16980549861) (lf 16980549861))) (node (node (lf 466953) (lf 819741998096760862) (lf 9076734924254977064998) (lf 466953)) (node (lf 4362543159) (lf 95668115193886) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1130533258372415502) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975227967) (lf 8781478916191355863048) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 7305703364793423233038) (lf 11074183301)) (node (lf 2617548809) (lf 12885450816) (lf 9076843027138708570180) (lf 2617548809)) (node (lf 141300197744817) (lf 11677532206) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 1130531060959739942) (lf 1892547) (lf 1892547))) (node (node (lf 7527046280383705464964) (lf 3309923) (lf 9445795896623801139220) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 7526983229984559317008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59929625468997) (lf 9298122889031309770816) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 1130531063107223622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 954842291477438480) (lf 7674674287159932289060) (lf 14161191059)) (node (lf 103916265447589) (lf 9297933718055750565916) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 1107970729612066824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783927) (lf 8559955857719852957704) (lf 17114783927) (lf 17114783927))) (node (node (lf 990895282651873428) (lf 10940039198) (lf 9445561724836340236336) (lf 990895282651873428)) (node (lf 1564861) (lf 7896071241543333707806) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130512368053829652) (lf 6510321749) (lf 6510321749)) (node (lf 17249067261) (lf 9002902895471056437256) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 9445795893325266255886) (lf 10134610055)) (node (lf 7046832137) (lf 954875276826345539) (lf 8781713137456840015942) (lf 7046832137)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1130512369932877872) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911367) (lf 3195253) (lf 7231952421693516349462) (lf 96217938911367)) (node (lf 8781505959783715651726) (lf 8264925050528321617936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 139651667968076) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1153059507275825232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 878297595318222876) (lf 8781587017975575740452) (lf 117108525670533)) (node (lf 65424767508503) (lf 864776895194464284) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 882790748511567884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105589) (lf 6125057697579801018376) (lf 2105589) (lf 2105589))) (node (node (lf 253969) (lf 954857684640227372) (lf 9445669811227397324848) (lf 253969)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1130500273559961622) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 9445795890026731372552) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 7674674273965792755724) (lf 1106053)) (node (lf 1351843) (lf 963869282075697204) (lf 8560226100085774745656) (lf 1351843)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 1130504672546062372) (lf 8657838175) (lf 8657838175))) (node (node (lf 11476770955) (lf 3539279) (lf 8781442893991406600212) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 15033720928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117661100425350) (lf 8265006136212335362102) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986798663) (lf 1062950677531951160) (lf 7986798663) (lf 7986798663))) (node (node (lf 3288473613) (lf 3383707) (lf 9076734915458884042774) (lf 3288473613)) (node (lf 97318457409680) (lf 9298077826646756917264) (lf 97318457409680) (lf 97318457409680)) (node (lf 12322920488879004368910) (lf 1130481580922486792) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577880243) (lf 1153059509691744372) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419851410) (lf 13087506460) (lf 8707691956389057855526) (lf 963870386419851410)) (node (lf 105015642742935) (lf 138548935098396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843415) (lf 1130500273023090702) (lf 1843415) (lf 1843415)) (node (lf 68727329366077) (lf 7305703361494888349704) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3457327) (lf 7231862345302922264590) (lf 872488965)) (node (lf 3691372583) (lf 107215269199936) (lf 9002902928456405270596) (lf 3691372583)) (node (lf 12819292319) (lf 8264952088618760306734) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1153059504323035172) (lf 942187) (lf 942187))) (node (node (lf 86321394720901) (lf 3473755) (lf 8707754996888236507156) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 6715317483540607893520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532530700077006856) (lf 139650191573046) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1621353597059760200) (lf 1130531062973005892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114910844559497) (lf 783705504496336912) (lf 9002758795676143108132) (lf 114910844559497)) (node (lf 31339638464533) (lf 7526983236581629083676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 891797947497889800) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 7231763262812585050120) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286299) (lf 86866250981406) (lf 9445777892120896274470) (lf 1286299)) (node (lf 466997) (lf 7527082316872943042590) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 1153059502846640142) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 7305793433487435923464) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 8707691943194918322190) (lf 1543577607)) (node (lf 7046832167) (lf 1135014321366990912) (lf 9445804930211334963268) (lf 7046832167)) (node (lf 869299194305118384) (lf 9298077843139431333934) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 1130534359494672422) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3228009) (lf 7674584207470803320854) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 9371657637358869921808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 9372081002112122585152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 1130534361642156102) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 10939924496) (lf 9445561718239270469668) (lf 1220629)) (node (lf 134702591025301) (lf 95667980976156) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916693) (lf 698136016963354636) (lf 14295916693) (lf 14295916693)) (node (lf 9372058511608756486326) (lf 9076464691784659927048) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563215) (lf 1134993975838007326) (lf 8707746005082144538672) (lf 2080563215)) (node (lf 2056381) (lf 9371810767442782191646) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1130531059751780372) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 8707800026287440527368) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 7231799298206673846292) (lf 13355901063)) (node (lf 3020251147) (lf 13691543628) (lf 8781695128555888640080) (lf 3020251147)) (node (lf 97926681115943860034904130) (lf 9298023803242437673012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 1130531061630828592) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908618) (lf 3162487) (lf 8781478923887937257494) (lf 783713206245908618)) (node (lf 3288719405) (lf 7822230214356251344912) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 9371954912317672259668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 1130534363923857512) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087519248530) (lf 864776894858919964) (lf 8707908128071660404772) (lf 954862087519248530)) (node (lf 93694038668630720082395158) (lf 8265006121918684200988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 936833944040112140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007225) (lf 7674584199774221926408) (lf 2007225) (lf 2007225))) (node (node (lf 6509813777) (lf 810743594935025710) (lf 9076861030542101807152) (lf 6509813777)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 891797948437413910) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 9445840926023005159432) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 8781587004781436207116) (lf 1597573)) (node (lf 1351717) (lf 1135006070465912884) (lf 8707908139066776682552) (lf 1351717)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 891802894427799588) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 8560117993903508357140) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 16912769148) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453701) (lf 12214403126) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 1098979474550980664) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957257) (lf 3506559) (lf 9076843001849941131286) (lf 5435957257)) (node (lf 1466419) (lf 123154966773776) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1130485978969063432) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 6789032397843495747592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675913) (lf 1144003926019784732) (lf 8560172046994641551398) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 7084324430306089467934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 1130511268139532302) (lf 761939) (lf 761939)) (node (lf 9445872513900345131228) (lf 8781442887394336833544) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 8707601871202370748430) (lf 4630814725)) (node (lf 127005875364007) (lf 954868685058244672) (lf 8707800059272789360708) (lf 127005875364007)) (node (lf 17114325151) (lf 8264961095818015064110) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1130504672680280102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479126669) (lf 3408225) (lf 8560226080294565445652) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 8264843985735028801552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 7896125303430559924288) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1130534361507938372) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248256136) (lf 864780748316999696) (lf 7305703376888051138596) (lf 936845489248256136)) (node (lf 93089501971846011145191444) (lf 9297870667660967264284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 8781289765007005958152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 954852741804097566) (lf 9445804913718660546598) (lf 1286173)) (node (lf 12953526455) (lf 7527091324072197799966) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130493676355878932) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 8781532959386884407304) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 8707754993589701623822) (lf 4764852231)) (node (lf 3825606693) (lf 116559171977288) (lf 9002947965552190685254) (lf 3825606693)) (node (lf 1153027620231119024) (lf 9371909855430677545006) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069))) (node (node (lf 3154370575) (lf 3244397) (lf 8707610882799672016918) (lf 3154370575)) (node (lf 97318524477583) (lf 7527046280379342618640) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 15033172040) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1044949473161969744) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704491029) (lf 1134986279256612880) (lf 7674737337554715590692) (lf 5704491029)) (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 738675560435449868) (lf 16443416773) (lf 16443416773)) (node (lf 16577896633) (lf 7231799291609604079624) (lf 16577896633) (lf 16577896633))) (node (node (lf 999886538786652302) (lf 783720904101576748) (lf 8560181059691454447664) (lf 999886538786652302)) (node (lf 2056383) (lf 9298077834343338311710) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1130537656821645332) (lf 8389369885) (lf 8389369885)) (node (lf 141304224555201) (lf 9445669789237164769288) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4899020805) (lf 3457353) (lf 8707538824106122330132) (lf 4899020805)) (node (lf 11745452171) (lf 1144026463994478659) (lf 8781713142954398154832) (lf 11745452171)) (node (lf 117111747289221) (lf 1144013269854912564) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130534360165761072) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3309943) (lf 8560172038198548529174) (lf 9346855575561)) (node (lf 3288719377) (lf 8264961079325340647440) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 138552827412566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 1130538761970434152) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2080563219) (lf 107212853280796) (lf 8781713118765142343716) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 954848888547246108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038151) (lf 1062934733606715404) (lf 14967038151) (lf 14967038151)) (node (lf 1908921) (lf 9076536749378697986056) (lf 1908921) (lf 1908921))) (node (node (lf 794653) (lf 954858784151855150) (lf 7305793459875714990136) (lf 794653)) (node (lf 8389107757) (lf 98967589650476) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 1130531059885998102) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 8707502790911056789516) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 5534689832924518449166) (lf 1597575)) (node (lf 125906229502117) (lf 918834384642531382) (lf 9076861034940148318264) (lf 125906229502117)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 1130531060825522212) (lf 17248821457) (lf 17248821457))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 7305793440084505690132) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 17046986878) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 7896161326730020814902) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1153059505665212472) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 734172510832263184) (lf 9445804904922567524374) (lf 97316511015053)) (node (lf 12282388627) (lf 139647641436176) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 747682759421771784) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724904574675183108148) (lf 8707493781512778776584) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825393673) (lf 878296495940796446) (lf 9076689888258703278118) (lf 3825393673)) (node (lf 1515577) (lf 6715398556030482104350) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1130517865209397262) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 7305739390291907379208) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3506485) (lf 9445471634152094990350) (lf 13221568645)) (node (lf 1035927981061849222) (lf 963877535526600768) (lf 9445669822222513602628) (lf 1035927981061849222)) (node (lf 8657575993) (lf 7822284274044454305838) (lf 8657575993) (lf 8657575993)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3514795) (lf 8707908119275567382548) (lf 112711552835717)) (node (lf 61026184060943) (lf 6641539514444890226704) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 7896161332227578953792) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1153059506470518852) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 107212047974416) (lf 9002803831672416895012) (lf 3422724115)) (node (lf 101716973740197) (lf 7822194192156302082076) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1071941932593037320) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 6789068426640514777096) (lf 17114783987) (lf 17114783987))) (node (node (lf 85837127663780156267462668) (lf 963857187447791646) (lf 8560118009296671146032) (lf 85837127663780156267462668)) (node (lf 516147) (lf 9371765731446508404766) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 828747553519894548) (lf 2056395) (lf 2056395)) (node (lf 70927023841345) (lf 7674737322161552801800) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 8707908115977032499214) (lf 9597689991)) (node (lf 7046897701) (lf 1597512) (lf 8781695123058330501190) (lf 7046897701)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130504673351368752) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365063) (lf 3162479) (lf 8560081966206000955414) (lf 87420906365063)) (node (lf 131403384938639) (lf 9371720687753653223440) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 116561923440716) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 1130534362313244752) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626131) (lf 734173611149213724) (lf 9002902910864219226148) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 7527091322972686172188) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 792718755963994124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023657) (lf 8707538817509052563464) (lf 2023657) (lf 2023657))) (node (node (lf 253981) (lf 107213927022636) (lf 9445624775231123537968) (lf 253981)) (node (lf 1400987) (lf 117658348077086) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1130493676490096662) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 9076842994153359736840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 3457357) (lf 7674584206371291693076) (lf 79174032212100)) (node (lf 26941055082509) (lf 14228676692) (lf 9076861061328427384936) (lf 26941055082509)) (node (lf 1026937276495052932) (lf 116560312827956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 882806692436803640) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 3375485) (lf 7674737329858134196246) (lf 26939175854089)) (node (lf 4362477585) (lf 7822284257551779889168) (lf 4362477585) (lf 4362477585)) (node (lf 6376005647) (lf 139653010145376) (lf 6376005647) (lf 6376005647)) (node (lf 139654017630382) (lf 1130537662727225452) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 47832447049751) (lf 954870333855924252) (lf 6789194543922755797030) (lf 47832447049751)) (node (lf 135802102669491) (lf 112160655638556) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650839) (lf 1098963530625744908) (lf 16577650839) (lf 16577650839)) (node (lf 1040507) (lf 7231871349203642138632) (lf 1040507) (lf 1040507))) (node (node (lf 532497) (lf 13087653934) (lf 8781532985775163473976) (lf 532497)) (node (lf 12953559197) (lf 100067101294636) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 1130534358420930582) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 6789140486433576091660) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155659) (lf 3522845) (lf 7305703363693911605260) (lf 155659)) (node (lf 319523) (lf 954862087988478004) (lf 8707755016679445807160) (lf 319523)) (node (lf 12684992669) (lf 9371810775139363586092) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 792723704772952100) (lf 14967038111) (lf 14967038111))) (node (node (lf 9664798852) (lf 3440975) (lf 6789194534027151147028) (lf 9664798852)) (node (lf 90673421238059478307651620) (lf 1135024762163740739) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 138550545711156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1130517868027969592) (lf 7986864231) (lf 7986864231))) (node (node (lf 1140957193) (lf 3506557) (lf 8560226081394077073430) (lf 1140957193)) (node (lf 106114751766673) (lf 9664266256) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920481182422974478) (lf 698134917183275016) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662547) (lf 1130538762373087342) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 1008913529384468508) (lf 9445525690541763067942) (lf 118209782210711)) (node (lf 135802102669463) (lf 117658213859356) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 747682759824424974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 9445480638052814864392) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3522861) (lf 6125057700878335901710) (lf 1597587)) (node (lf 1026919682161262724) (lf 1135007172595253302) (lf 8560181070686570725444) (lf 1026919682161262724)) (node (lf 12953575583) (lf 7084360467899201519662) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 1130537657895387172) (lf 827459) (lf 827459))) (node (node (lf 112709673787531) (lf 3359067) (lf 9076680871163843870740) (lf 112709673787531)) (node (lf 130304812884133) (lf 6346382602065745772560) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 936856485035114564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316510998665) (lf 878288798419763216) (lf 8560036937906308562980) (lf 97316510998665)) (node (lf 31339638579221) (lf 6715326497336932417564) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159329734800) (lf 1130504670667014152) (lf 123159329734800) (lf 123159329734800)) (node (lf 16980549845) (lf 6124958618387998687240) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261038683465875464) (lf 864780749256523806) (lf 8707908129171172032550) (lf 1261038683465875464)) (node (lf 466999) (lf 9371729702649489375262) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186634747966) (lf 9002839845076273135624) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221666949) (lf 3473719) (lf 7674638246268285353998) (lf 13221666949)) (node (lf 7046750245) (lf 13087801408) (lf 9445777908613570691140) (lf 7046750245)) (node (lf 106115557171377) (lf 7822338317239982850094) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892515) (lf 1062940781927301158) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980976582794) (lf 3342691) (lf 9003083046053221351444) (lf 7527046286980976582794)) (node (lf 91277957943850287122169894) (lf 8264852992934283558928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1062958374113345606) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 963849490866397200) (lf 8560118002699601379364) (lf 12013723795)) (node (lf 103916265447573) (lf 9371720694350722990108) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509764628) (lf 1130538755527983112) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282651873420) (lf 10603749406) (lf 7305793455477668479024) (lf 990895282651873420)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 936833944576983060) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002337) (lf 9076689871766028861448) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 9445804900524521013262) (lf 11208351879)) (node (lf 7046897673) (lf 963882481382768716) (lf 9076861042636729712710) (lf 7046897673)) (node (lf 1728707) (lf 7822284277342989189172) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 936845489918836784) (lf 15906709733) (lf 15906709733))) (node (node (lf 6420178585566483398790) (lf 3228021) (lf 7305739397988488773654) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 95667175669776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 1062977065811017832) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136348821) (lf 810737553593761820) (lf 9002947946860493013028) (lf 117110136348821)) (node (lf 30239992635415) (lf 7527136358968959959068) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 1130511268005314572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248985273) (lf 6493992579054663139336) (lf 17248985273) (lf 17248985273))) (node (node (lf 532511) (lf 11544059948) (lf 8707908134668730171440) (lf 532511)) (node (lf 4362575925) (lf 7527055302971760164908) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 828747553654112278) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9076870015751124008968) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 8707691942095406694412) (lf 1138821)) (node (lf 1368227) (lf 1008905283517022260) (lf 8707800052675719594040) (lf 1368227)) (node (lf 4362592311) (lf 7896125292435443646508) (lf 4362592311) (lf 4362592311)) (node (lf 8657838173) (lf 882795697320525860) (lf 8657838173) (lf 8657838173))) (node (node (lf 13624254603) (lf 3244369) (lf 7231952420594004721684) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 15033172035) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 126457193447558) (lf 105565330604086) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798631) (lf 1130533261190987832) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957261) (lf 3408255) (lf 9445669796933746163734) (lf 5435957261)) (node (lf 864788446912544912) (lf 8265096187314162008080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 698139315229851656) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 5239505895649074839560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 8781478932684030279718) (lf 963870385950048390)) (node (lf 135801968320663) (lf 139648446742556) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843413) (lf 828747553117241358) (lf 1843413) (lf 1843413)) (node (lf 114852675792889672658288700) (lf 7674638242969750470664) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 7305649321597894688782) (lf 4630585349)) (node (lf 3691307015) (lf 918839888039215168) (lf 9076689904751377694788) (lf 3691307015)) (node (lf 17114325175) (lf 98967723868206) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 792724804284579878) (lf 876611) (lf 876611))) (node (node (lf 95117487743109) (lf 3490139) (lf 8781541973183208931348) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 7084252365015470014480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1008911876090298432) (lf 1663051) (lf 1663051)) (node (lf 15638249700) (lf 1062957274601717828) (lf 15638249700) (lf 15638249700))) (node (node (lf 792713258540826760) (lf 878297594512916496) (lf 9445480653445977653284) (lf 792713258540826760)) (node (lf 64325255864357) (lf 7895918118056491204636) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 9298262528114529304756) (lf 7674485120582419595272) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302683) (lf 918823944785068062) (lf 8781713119864653971494) (lf 1302683)) (node (lf 532537) (lf 8264952079822667284510) (lf 532537) (lf 532537)) (node (lf 1827027) (lf 698140415546802196) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 7674728314962298044424) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 7305793436785970806798) (lf 2617319431)) (node (lf 3825524745) (lf 1144019866924638272) (lf 8560226107782356140102) (lf 3825524745)) (node (lf 9445602264933595545776) (lf 8265096203806836424750) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990851) (lf 1098969578946330662) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3309929) (lf 8560027923010472411158) (lf 25840603766799)) (node (lf 97318524510375) (lf 6420241635954756255760) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 13690830920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845393964) (lf 1130537660177088582) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 3556941843) (lf 9664225296) (lf 7305793448880598712356) (lf 3556941843)) (node (lf 103915996881045) (lf 7084360458003596869660) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1130481581190922252) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001717) (lf 6124994647185017716744) (lf 17249001717) (lf 17249001717))) (node (node (lf 86441664369572064459407374) (lf 1135014319085289502) (lf 8781532981377116962864) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 10603790366) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1062934734143586324) (lf 8389369941) (lf 8389369941)) (node (lf 141304358772929) (lf 8781587002582412951560) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 7305586274501646270484) (lf 13356032135)) (node (lf 11745468587) (lf 13690830915) (lf 9003056057440805912656) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 9371810779537410097204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1062946279485440048) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206245908614) (lf 3211639) (lf 9076626829067826954262) (lf 783713206245908614)) (node (lf 35737416622125) (lf 8264952072126085890064) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 138552693194836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 1099005862830047336) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954862087049461892) (lf 878307490923020316) (lf 9003056033251550101540) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 105563585773596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 1130517865075179532) (lf 14430134471) (lf 14430134471)) (node (lf 2105577) (lf 8560027915313891016712) (lf 2105577) (lf 2105577))) (node (node (lf 6510092319) (lf 864786796906020910) (lf 9445795912016963928112) (lf 6510092319)) (node (lf 4094074909) (lf 7527082324569524437036) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 1130512368188047382) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 6051171644292049518604) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 8707908114877520871436) (lf 1138823)) (node (lf 3557138469) (lf 1144013272338382900) (lf 8781695115361749106744) (lf 3557138469)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 1130512369127571492) (lf 17248821471) (lf 17248821471))) (node (node (lf 1155085) (lf 3473749) (lf 8707691946493453205524) (lf 1155085)) (node (lf 95119232770189) (lf 16912449603) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 7896125297933001785398) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1130537659237564472) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 3539327) (lf 9076861016248450646038) (lf 44533509398537)) (node (lf 3691421747) (lf 9298167898639304491024) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 738665108095590408) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781798484) (lf 7305541231908302716936) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825393685) (lf 1144000075715338268) (lf 8707745999584586399782) (lf 3825393685)) (node (lf 9076626847213796245654) (lf 7527046288075924013086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 891797947900542990) (lf 761931) (lf 761931)) (node (lf 9445872513900345131196) (lf 9002803816279254106120) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 8781388847497343172622) (lf 9463472261)) (node (lf 819750800901554310) (lf 954868679756505152) (lf 8781587035567761784900) (lf 819750800901554310)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 882796796832153638) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3440993) (lf 8707800032884510294036) (lf 112711552868493)) (node (lf 1433647) (lf 85771570872336) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 112163071557696) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 1130537660042870852) (lf 15906726091) (lf 15906726091))) (node (node (lf 936845489248239752) (lf 864770297789153296) (lf 7674638258362913259556) (lf 936845489248239752)) (node (lf 93091568025198314593337380) (lf 9371657643955939688476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 1130531058946473992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390070) (lf 5534689829625983565832) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1946329101) (lf 954849988058832926) (lf 7231952435987167510576) (lf 1946329101)) (node (lf 12953526453) (lf 8264961087021922041886) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 9002893888271801679880) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 8707800029585975410702) (lf 2617434119)) (node (lf 3288637449) (lf 117653516124227) (lf 9076734941847163109446) (lf 3288637449)) (node (lf 1153027620096901296) (lf 123156980039726) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315726437) (lf 1153012774474874918) (lf 7315726437) (lf 7315726437))) (node (node (lf 81604190059559036492267526) (lf 3260781) (lf 6789194535126662774806) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 8264916043329066860560) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 16912449608) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 1130531063778312272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704687637) (lf 1144003925214478352) (lf 8560181053094384680996) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 98966515908636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 1130493675819008012) (lf 14295802005) (lf 14295802005)) (node (lf 17249001705) (lf 7305586267904576503816) (lf 17249001705) (lf 17249001705))) (node (node (lf 999903581552459926) (lf 878297596391964716) (lf 8707755012281399296048) (lf 999903581552459926)) (node (lf 1466539) (lf 9371864810638310735902) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130538756333289492) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 8707908112678497615880) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 139273) (lf 3375437) (lf 6493992585651732906004) (lf 139273)) (node (lf 15772016811) (lf 963886879429279828) (lf 9076861048134287851600) (lf 15772016811)) (node (lf 1026937276964839618) (lf 8265060178308352278580) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443547813) (lf 1130537658700693552) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973581) (lf 3449251) (lf 8707745990788493377558) (lf 1140973581)) (node (lf 35737416622097) (lf 100065222246416) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436432399) (lf 139652339056726) (lf 5436432399) (lf 5436432399)) (node (lf 1144045712696983726) (lf 1153059508886437992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3691241495) (lf 918820090991370268) (lf 9076861023945032040484) (lf 3691241495)) (node (lf 93696104730988573316399126) (lf 10469572636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967038103) (lf 1130533258238197772) (lf 14967038103) (lf 14967038103)) (node (lf 1153056760913526968) (lf 9445471630853560107016) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 4362313745) (lf 954870335063883822) (lf 7674728341350577111096) (lf 4362313745)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 1062934734277804054) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 8781289767206029213708) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 6051198666989325418510) (lf 1204363)) (node (lf 125906229436549) (lf 954863187500105782) (lf 9445795916415010439224) (lf 125906229436549)) (node (lf 8523341871) (lf 9298167914032467279916) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 1062939682415673380) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 7674728321559367811092) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 17046683715) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 891820483057057819) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 702640711203520528) (lf 6494001601647080685604) (lf 114908697059469)) (node (lf 16308953267) (lf 9372080975723843518480) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 1130494775062216712) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13724936101521842143284) (lf 9076428662987640897544) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 172041) (lf 810737553727979550) (lf 8560226090190170095654) (lf 172041)) (node (lf 35737953558581) (lf 783713201413275678) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1044920335231418382) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 7674674271766769500168) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 6789149494732342476814) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8707908145663846449220) (lf 8486322024707295297670)) (node (lf 8657575985) (lf 8265006131814288850990) (lf 8657575985) (lf 8657575985)) (node (lf 1876131) (lf 936839992360697894) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3162467) (lf 8781695095570539806740) (lf 112711552966797)) (node (lf 25841409253391) (lf 6715326490739862650896) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 116561118134336) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 936857584546742342) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570207763) (lf 918813493921603600) (lf 9076590807967389319204) (lf 5570207763)) (node (lf 101716973740181) (lf 7895981168451274506268) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 1130534357481406472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 7231790284410349322248) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386137229) (lf 1008895937332641822) (lf 8707691961886615994416) (lf 103914386137229)) (node (lf 516139) (lf 864777994706092062) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130504671472320532) (lf 1663131) (lf 1663131)) (node (lf 70927023611969) (lf 8560181037701221892104) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9076842997451894620174) (lf 10134560903)) (node (lf 7046733833) (lf 138546787188803) (lf 9003056051943247773766) (lf 7046733833)) (node (lf 680003) (lf 139649654702126) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 882802294390292528) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387271) (lf 3285391) (lf 8707655918795945803798) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 7084333429808762830864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 1098992668690514000) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670547) (lf 711654507528044572) (lf 9076689887159191650340) (lf 117108525670547)) (node (lf 1499191) (lf 7822239228152575868956) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130500272888872972) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 8781325793804024987656) (lf 16577798329) (lf 16577798329))) (node (node (lf 2080612369) (lf 918828887084204067) (lf 8560226095687728234544) (lf 2080612369)) (node (lf 2056363) (lf 123155906297886) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 747682760361295894) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 9445777875628221857800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79174032212100) (lf 3490125) (lf 8560027921910960783380) (lf 79174032212100)) (node (lf 59926672416805) (lf 1135023662652096579) (lf 9445795942803289505896) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 117659824472116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1130511270958104632) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3391869) (lf 8560181045397803286550) (lf 44531361898505)) (node (lf 11215908654132681342992) (lf 8265006115321614434320) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747471) (lf 9372081019704308629600) (lf 7449747471) (lf 7449747471)) (node (lf 1144045712696983726) (lf 1108015261108060268) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488019) (lf 963859940924637212) (lf 7231916401692590342182) (lf 100615985488019)) (node (lf 105015777091751) (lf 9371864809538799108124) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 1153059502712422412) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 8560036922513145774088) (lf 2072827) (lf 2072827))) (node (node (lf 794641) (lf 819754099167117364) (lf 9076680890955053170744) (lf 794641)) (node (lf 16980123837) (lf 7527136367765052981292) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1130538756467507222) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 7305649320498383061004) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p38092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd48a2824f04c2449489b820f278208ea9e7c6b50dc14f361c2823ca79711640178470a7931ad437c53c78eea45129e2d3c126314eee23093baa78709dc1f153c1a76e0b549dfd165277b140481853bb808e11f29dcc69926394ede16b9318a76b10d49d9c60903ad4ec6006801d0cea155423e53af8aae05aa151c2a305260f8a9d6c86310d94eae00680190ab20d340b753a990e24e9e9d386ac8aef16c427545738aee15cc2e053a79162233a9d2c50122c94d162319344a74701bc97953a18cea15549a346fd88c21bf29cfc68d0ac2121a1ccc05f01050e5e1cb83cf07314e7601b811b26ed1fee47887faa73700440068188a73300340c5448b88c6122a1aec069091d0d661ae83c706b14b7603792dc98db15e42454beda72e31b41fa8beca72f0fac1f383e917ed4e5601b819180fa005c062418d832200640c6531b8e8a4c6a9c9c6810cb21c0c35688c911f223b439b5391841a0104110538f828205a2373c01f01564a6a371c6e70c721b8a9c6c3cd078a1f1c3da538b920a208e4708822a713070c0a0929a904f217c413538784d60b2a1c0c679045107661e583c50c0607621bec38106fa0f8a11fc42d086208fa9c2c1e503fa269a9c1c42b07214e060a0818aa5330b2c3be9298a6ff1ad43e986dea6fb1454670537b828205ba9bcc08b01d54dde04580c4a55b06bc95685c0a6d306bc2d39368a6db057c9b6537583ca07fc5ef53738d4608fa269c42509a5245e0fe81e5179109c6075827101160aca42ac9170786217c42a537186e24dbe488884591ee21129b6c5e303894dae0f281ff03fa2f1a9b4c0eb03b14d9e0f881fd16dd071e0d681c688af07fc22b40c3836606b406153659196239647d88e4a6c708441388028a6c3006c329535f8d3e1be29aec2d70df14d6e22d805b090d4d6646f88e8a6af0f2c1ee82aaa6ab011c0b55353841e1a7c3295351829215cc29b534f894e126c697534d84de0b7a6eace97065a37529a5c53f2693240c44ac8f711294d1e2309345807a11f29a1c6530f061c2c2e0533fa67e4cb60f8932ca6831044220446f88b211ba435c8f910d52d9665881e7179d2cae5b281e716554cfe580933d83e62ada99dc107022a044c804506b833e06640d2906aa6734ce468981931a1d4ce60cf81991b5d1c1e3c18706a66f116432d84a108dd1c1e38385c0a66b05040b5533383ae10d421880ee8197182421a87b4818f031c00780ca8e971e04302874b0f654cc61fa86c70f21075e0d781d68f371e0421486010f9e1ecc34d83ff0bb61e6c35a816c8b2f180499844d384de0c0417244cd899a165c26953318f021f3c997c4290f694cb60f28b328e0b331c67e87bd19f5115e0f881fd16d905c62f2879a82db1dfc3cc879b0e0a19bc329400782da00440b84001800e0004260809e88ab083401d86770696089a043c457078a1152042c087001a0212995c05f01091f8602384788fbf002c3f087dea6531aec25b5327811e13640625325921622ca95dc30125751ff647b87fca64710cc3db53218cd611da98fc66d0d5d4c76107931c9027118c409531d870608f298dc42f0f614c66107869904754c5e2ef84f0a62b0c641c95313808e05ba988c01f03154c3e0a0818e8f6f1e043db530d88c61232985c461041a012401444e58ce2139423b53098ce2139423f48eb89be149246ec8f911b91f9e3f388ea9b4f36a46d385c0a60f19e4024847aa60b22c4434448d8af61232981c69725fd204e2bd84908fd3050c1f142d38fd2204a04ac1b301290b3e16982cf07c54c06231848ca5ff118c24752fd8d3a4bee35282e0a5e7118c97952f98a0a4bde3f6880ca52f19cc3704889a52e222297ac781047e1a7c35187b6a5e71a9424752f1841e08fa977c141031120162ee8804a5db05940af80288927118c24952eb88c61a9424952e98bce071a96ac1ad25a94b9e10786a5047d4b961fe8452a5c721943fac8f10fe94b4e0d692d29107243444148d591e2235241fc5d909d91fc63f8883ea5c3101496fc77f0f35218e47d8862a5bb1a9411e52db91aa23c4432489d921a2272962d2c511391fb63f68888903f240440f48a5917a22923f5c7eb11414b6645288bd10914b5e42288f7110d4b360d692cca5ab179c969c3fd038d4b462f284f2a50f179c94352cd8bd24b323d8c7810f614b3e0d781b301d14b3620581c6a5974afc964c6b50dbd4b1e41c88f712054b164868834a58709bc17052c18c86192437a52bf8c6e18e437a52bd921623f295dc3fb08994ae605d81c6a56f084410983e2a56b09bc15852b3896a170240ac77b102922fe20788be9003240440052b1a53a1102957c0e503b14ab60a481d6906f240441b52ab88ca119c2e052a9927a24ec01452a78a5e150a952c52f0acd4a8e05e821b05654a8618c929f84de10041f1529d91fe216a94dc1c70386100c0b748bf862e0dc240ac5d50f1d1bf633a847c8df723e440a40ef8df6190437e40ed81da005c077485d922e11043f8885c90631fc441847dd8fba22fc31a5299a5261eaa94bc8e112254a561659293922620b6470882c905324344145291828200a2947c1af03b123fe48088fe90132434404528d922a203e45e880e92172434485528b87f21132944c40105594a1e0d680bf100b101c0e347ef8fde20120e2c1ad03891b0636083dd0b81) (ReplayFast.packedGroup 6 0x83c11c44b788ca12da0e0c1ad0381070e0d681c2839306b40e44229841a08a2113c20d044d088e1068222844b08341124237841e08da23cc46108f111fe230847e8f331dfc3cc47978efe1e5a3cac77f0f290c8610983208a6f119c29b4221841a08820eac1af03a9076e0d781da83a706bc0e9479d8efe1e7240ac3f7102911ee230847a88ef118423b44918d42124283ec06b27710a561088294a063019c9f0474b885e1d2a065c781019523ee03792e6891f1184983448d89c211ea11ec48f11f641f402f848d22aa08f402a805b2062449410792dd024244dc1319145070608dc070939b01054b7647d932b20f94a8601486450475459e090932aa2cb049c03e448d88c623ec83e805f0919433606c8028856b178c0b742af855e0f2415a507da2ca23ec83e8061219a01649799154a2cb23ec83e806125e608f283ed0cd20fa44928a8c12100f9214e2d283c310a622ba83ec8fb00ae08f403188fb27d24f9a70cc121010923d600f80c0919f018c438c69d25fd08f68aa88fb091e3864438823d092e4544230803d119e44dc04293f70106049c8668019032641f42ab931308f205ac1a392e88c4f19c4313423d90e2123c8aa88fb11ea41f411e90cd27ee45443b693a722cd23d647d8039280608f6438823d11ea45528b1c42b2541233e11e824d091d21c611e92dd228908f6247915511f6449403093f30479214e45e8852847b44948b2907d22c608f443888b1119e123c8aa868327b21ab28b1d14511f641f401c806122aa50048b151698d3e1bd28b2d125091e45543419411047a21c445888cf091e503c356423d91f650348b48061041e123c8aa868308b6121c9cf855f219a0e0c11e82370d3e4ef48b2541183424512a07c8fb091e196432d916727424542a06c06111bd206e42b881aa81700e4a04c0610105501e25a84f0a80b0de41f15403873243328b1d13700fa04848b1540184c6123a9ecc8fb091e195432d93d8a7ff06dc04f53f9824203a247ac48f0d06116c3b0876d22d2459c381856111ea4e7a9fbc03d07314e9e32c868308e3116c019853d08e221a69d38868a7e7125c9ff53bd91f606340c7801100fa03849de53238c0a4c8a9e6c09301d5458e818820f22c6140411d869f22c94b76128848e9edb1d640434c9386ca158464948fb9eda123c133914504a6449447d88f30332433247dc48f22aa3db41299125041e099c8a288fb226e4f3496e90cca79b06647b653c7841e0e143518238a78b083c11e823b06f20b3a373c5e70dcd237e10788de98db1a8463653c1916a224e4808892a77f1c1c2e081490a6d4e9603792eaa6e7116423842958d720a5296ec38300d6458c11b516b80d6083c1c79372a2c70b5416b93be91e7083c47948fb9eda099424748a18b4a228447b88aa91e70e0c96e48ed811e1702474c0690925237e35193cc891f123c3ba91628d63206c31a8857118d16162a685c08923118c03685850921123e35891630d2e118c46f8063091d237e46f93f32249237e8b186b111871a5c231806f091d1ac68b186b1278d206634986ae8d63455435888e91eda0174818916311861ac44748f6d00c2449402f90cd06c24554348820700ba40c402591630eba1da48b491670ac21c0c39c88f311be20641188501056e45949ed86ae91d345549e09163093245443ba93bb228a068c83e48d391f6234a358d1630eea1ac2461c69327491ac68a2915522c61d743b4916922ce1a3438193f71eda4fe489b93e920fa0cc49fe915127f6238c47c88ed0d621a64349912522ca0d8c8b546b18ed2459c19891550eba45a4346845b278a449402d8363040e1d748b4876922ce1c0c33193fb11d2238c46f88f9118620644768635046245ac39b86b1056e45943cf86f6a78b4f148aa53f9a2c60924892869922c61d748b4876922ce1c0c107823d27d20d7c83e833127f24fec9ffd15127fb00f404153fb8cc614f438e53f9a2c61da48b393c10eba45a4381868d11c623e447684830e714fde8a293c122c612648a8866b049e449434c86af22c51fe647c87f8a7eb0a0432f84c727c54eee33593baa7e3180430f53bb8aae4eea425c90d10960f0a9e0d16327824fc43ba806f224a018c9f9cf6d049e451247ac36b11e94f669ec934722a14fc68b193c10eea4fc402f9145033643329f8d1551eda45149f8914508b6012c866875d0ed245a48b3868d0ac20d949cf870311e94fc6035824f22494fbe32486f8a783458c98193c0a7d7083c96e53c1a7823db48b1877527d54fb601c807ca7d745548a2845b0eba1da48b491670e06020c015803d0072454483e8663066214f423887e70e394fa601c8082a7cf064c83e447d88c211f29f2c5e303854f6e31c86f88c4f118402193da8c43189c31286210ac24e7c1b288f590e223d439c53d98aae15649ec9150867f0d1c19f83e2a2d71dbc3ae876922d645a48b387a10e061cda9f1c6b30d994f8616a9318a7bf19143238028a7bb0dec1f153db89d211ea273c4e709b6170214ac2d1052a024413c53d98cc6459a9ebc6b50dea4f5639e8652a7834f048b148c191f6230431a473b8d1a116c9cf856110e21cec47ac8b111e94f4e107823c8fcf1f9c43453d191f223b29e0d3d127811bbe3d086eea7a31a5c2318775092245142bd819d21994f068aa93c10d32449412793c6a783)) (q (ReplayFast.packedGroup 6 0x1a6433693d30476089c8b18224a84b19e4113542387f61134a10c3d10561500633c8224a7e7507470c906324ee50049f95415853e0892a00d4012186505493e8193222e0e6401d824722ed507e01d8220a83b04b40425415a802430c3ba81a12439500601c940124ce018c04154019c32418c042812d09f649da9ffc06326054fce8d8940309fe4a0a9cfc03d010113d6421837089df13bc2d484f4a5e30b7434f92f0a19b05048669380921b0b744864585885a0e522a9c5530b090a6e14d86b9273d4f96411884ca77f050498953bd8d4608ea9dcc2770ca54ede0a580288ab7156c23f53ab8c821b729cfc08d04f14b8e2138452a2c31a4c9e4515d8cbe0224018828101424b8c2375123897e4cda867c0330206022426093fea19710bc1f1503b88960c4a816c5db0f2940a632b93a8a0430f240e3501f8cae1ab27f7c37b031d385646586ac827f10d409ec609251d015e2ec84ea8003015c0308085010600dc0998e15047a04f402b806100024084975902f010600f481680371fde04fc81993b722c904fe02c93ad0ac240ec46f813e9c2b015c030901f010a020c01b92eb1c2a08f280fc05700c24bac11e8083005600f401b803909f602140799157229e3ffc0dd84c1011221943fa90cf013d05860b0814a837700c49dc405780ae06ec80f87752051407e00081bb00ae1fe4817813d047a02148b28693103218e495f86f908660c140e98b6489ef198c9b941bb89ee015e0dd902720661a14000902100ae04f4865902f04a240ac0c9901f27d24eac81c86590ec21ab481d88c910d622ea865c06327d2064c80f41bb847a2dcc0dd9414a0f71d8489f41bb810a03cc5b9813d000208f409384fb2196455c8918fff0d0a09448a1819320f600e49f493ab273e457432c91610a3e223c46686ac827b06ec11e93bd0eea06ec11e800120424ef43fc813d2776407c0cb902aa77b4efc9de93d980c64ff20ddc1bb00c24bac9ec823d00c2020c01b80851c2b04cc9db8e14a7b306ec03092eb047a4ff49d34901878a0e6a0ddc1bb09ef1dd45b9823d27ca2dcc000819b27e506ee5b9823d000213dc9ec808503764e9c27d9401024e240401e87730b1e4d1c23c86710bb213c4a0dc5b10c3d24069d385910aae064c48051618c22458227bd41b04a213daa0dd1230936449a814d02b20520924813541987fa0712a0bc42703a5505627d9400a8270c6c0a5541180c202028a8d151228e44841269130a81f179c0e153ad80621a0c9dc93ad090d4fce9f9823ca807018483f53f389f6432a9f3c88f10c94d4630181d4a19f3ffc0db907a9c2b13fc27d915a9c23156c37e4b7380c64c023fcc06311f116be34c86ae89fb18240ed44f789f6455a160c4b501290afe7098e170b8106ee867849b219506e633386ae8003017c0008399007200f4008818b031e10b494785af0b4e180c2c887690ab904f68178495205900061cc803d0022017c11e93e727e6062c0c78085085a00041c1813d206640bc09fd02b22ca41fc1319028827b13ec27f914322b641fc9a8400181e6072c01c8037007a00ac11e80011fde40b480f84c1251e169c2d881b7038613b45b9400189f613dc27e91571c2238547ff914f20f6448c04484592772081c029886110ca1f6c3fc87f5027e04f400080d7037606e415f82c110a550068ab9123049a44d29f3c05f27cd4fce02f9300a7cf4c049d3d3a722ae12848a753e589f6450a8b0c77322c14f8634e8492a7b3451c24d9142a77f40cc24d902ea77b40cc250902ca773130499b53a7893612548a9539f89721304261914f22b24e36338847aa7131a4c35787cb257d4d4689a826322ad4cc60518028a65f10b4994c603251d4bd63eb8086a573177420181c6a55f017c03f529b8bba070a8b2c4fb09f240da8a8d15122720924893515184a2098c88f507f85ae243634f823a920341fc24d907a91f31a5c24948f7a5564efa478c05d25fd23860d69388918f06b494d473b80b21cea310c0590c41231610792f48d831e14360448d88c2123245fc03722c922f602e91509177116c9cf48b18ef64cc23cdc79b0b2d22be2f392b88f271dec3c94219840a08620dec1a9037911b622c846c915b0e7c45f41cf8356073a118c2070461121e22d848690bf10c495747a78efa1e9a3d6c77d0f591ea63be87a88f1f1dec3c747918ef61e423d5c77d0f55201e42f880690a322f44284899917a22ea445c8bd113121fe45e888a90af22f443f483390ae20ca3f2c8b10fc91fde45887f690fb238443e487591c221d2439c8f710e520e647b8838909f240442747e392021f8a43cc90110f1229e48688a690832434420488f91e2223a3edc8f90fb518d646386349157231431a45a591561692454c8ad0b49229e45385a490a322bc2d2484f915216921e1c84f0785213642883c28fc721341e1400b8fc6002a3edc7db00151f963f2800aa643192436f531d835a4f92986c69d09150d76231835c847f083c11f4381841a0e02984c46726a14c1e300938ca5d3119499441718efe05c23f0c4610fc14aee21292baa5cf1e0499752dd80da4c32272c46109c945562309308a28b1184990513780d64c72409c06d1025449634c931e900b06b4402414b8362052a387c7830e1d09e610882788f5f1e043d747b38f021eca3dac7810f6908ee107823a8473) (q (ReplayFast.packedGroup 6 0x1f0c25892c519de327c53d8a791706054463e52c58962173481a8c7316ae321c63f846b03521dec36385f30a5e22a426450358b9a0fb481a86c70e2a1e4c482890710fa1fbc264891908d62dda81ac5cd19ae2e34235809b123251c4265491987da173404d888d82b606f23e1cc9b199e2df463c8ce319be0c5c24185f30742337438a852f045e4b142b1426d81c24ca2117c3f3042e0cda0acc7cf085217741fe81c70256114a0a8c21707421b1c2e983ed062e026c267887710f6220443e88411072209c4828335051a22c40ac8151077e09b43e1836f123208bc3ef488797ea3c6c5fe831718160e843eb8887111a51dc03d947928ea517c81a842508a651cc1e48b9b28f703841725475a57e2062a2fcf1b17fa2fd418b83a1111a51dc605807b28f2517c212845328f60f2411582e0a8bf302c03d94791e362ff4612841b0bf2148460984b10a1e2fac116947b084e2e6ca2f817728ea4bdc0e7547b981601eca398b9b0c064ca40eb812320fa3e0aa3cc125025a110c182932901de40d45cd945f1e6951de5fe8087060a2fac0779035045a463c96bc699047122362cb84290c021ecc37487310ebe4b5c04348878a42304c78d8bfd0fae2fd41d083170a1e22342cb84290c021ecc3748731110e4b5e2908c1309623c6c5fe850f024a0c149948beb1736107411685fb28be0dbc96b8508911b14846098f1b17fa1f5c5fa83a10962302c2878c25083651dc44382eb024a110c182932917d640d45cd822d28be51d4166883190622232a3bcbfd010e04b41828beb01de40d411692171f4a463c24f93eb2411221e5fe8bf507420c5c25888871736109c301928f03ae0384066817317d6105c116836d108e1fb4a3a85970f9e1ecc37485090be61d0c60d5475984a40d42fc8508910f2ff45fa83a1062e12c420c85fb28e61094214903528be2fac284822d110e21140bb836ca8e71f5c22983fd03ba2d0aa38c87d100551be01d8082a8db229448a546b90ae241aa34c6770445519e25b85c0a8cb02cc0e354638c921b72945c42307624a2aa30c04504413c6e78d9001876a4bd27facb9b01362cca793c0ef191230bc5fa8c8701aa1bb436390609e37108c2908125025a0c1c095932928b63c9c5998bcf17362f4c78d87d7076a11441fc83ff28ba1b8c8008be09e372e6ca2d8b3317a6026c21187d71e360ed422883ff0dc63fd45f04f1b80f63c6a793c7d71e4d40d65f586ed18493c9e095945b060a0c1c09681250a423c9c0ee9034a003026c3639000a8bf03545f5503f81aa3172800cf1d2002096c807503588462d0c5a68b7d01aa40fc1da845107f20ffc5ab86e3171a085c363903528bb19b4111503fa07e3cc2a2dc5dd25a540fe03d8b769e4f108c1da845107f20ff41ff8f2701aa1b8c6258beb169a317404d8ff58d8e403c1338f1c9e57026c3638ff49e4f3cac133825d04a23c94a2c8f269e573cac12f8253205640fca2cc223044218dc006823aa8af17740e3545380da4c02a23c66d007608929f9c66b0d5d4a46032929090a714bc42953ef82860c829e2c60703ad4bc697882dd030e03c293ec2cb105a213290ec6010f6513de29e84f6921b019c48651b1909620741454fe38c864fba167c2cf23624fcc7f1927d049e487293ec775278a49f2a20c679288d4f1616791b127e6094c7f142cfa8a649f41679440a3db01149e242cfa7e63f8c167826123d95156303928e8e131c241905453a7e63f8c167826523d95146022867706a2089aa1ec89f0ac545de02184789e0319e4024847e9dff023c97443798d7a09e2167c2cf05ae1a7c9ed82cf05ae1a7c11d800d04724fcc7f18f011dfe514493e826704be48748bb837f06f250f2a28d3f31fc60b3c7808eff0eea487412d9177044a089c14e829106320f8c21780eea89f1704a26c1450a6d418e16a9062a89705041a4816ea8930d2c1135447809211f22bac5750ade1702a22c5570fc1510e33c848ca85719ac2464e11808e3842246c0430919509e26788a990fa22a29e2c66d25070d24113527780da4c0a933c69706b9445e18c8394a0c7049418642cfa506418c16750c382560c4a831d0c324fa4fcc7f1906323da0984a205063a18649f400693f31fc6510c81890630a024c0c93350c3801a003c9f98fe304a6099412f91b123da45dc02290c3222e499c27c850124ee418c16a812501d5445e9f98fe304ce487412991b111e6065488b42cf859e4a0a8b1c6970d5d0b3e9f98fe3059e49f48b19177048a096ca1591b0a2c74fcc7f18f011dfe19b411393c5222e510c0359162a78b4fcc7f1819d032a48741a490c2859f4fcc7f18f011dfe094c133826504be46c490e91ed22ee509ca2293c50c6e089c112833d05220b3c1f1837f046d511614e83450441510e8d8824f28831dd490e543f8d4a08eaa1ec227044a0d14a1dc29107c550ae90e907d0332445aa13c06f00ce499c2809062a7e750ac90e93f323da509c03091b1049a1dd493e5427a84e445c9f481932185509e9f991ed073200eca139176a8574fcc8f6942b049246c2a1cc61d0a5150ae9f991ed2856098c93e54378a8650d644a85a4a86719dc113542ba7e647b47808eff285609548bb5431863210ac1ca542f8c6e4bfaa16c0b709dd50ae01d806122c550a63368224a84f0964120825524fa46c483e921ca2c7) (ReplayFast.packedGroup 6 0x4b7aa6ec2eb08a5536e0a294d98e1614da0acc5dd02b24fc2977c38300d64bbaa3fc70d27dd4dbe9b787aca51b05f43d6928d039d4fc63e793f0858b2f3c16287d703d23352561c84b103a0a1a162cac328fe302c1fe82c505d60bb4229842518890b165e781e903ca51fc1fe9035160e33540a88c951e4e177430f841902ee31142f5826b045a035416254d7876e1142a6ad0eb231a534e0358236a9a30fb418b83a1042e0cd4a59828ea99f19cc111547fa8fe2f3aa66c7450f6551fe0ee8b76909b08b420c81ab07862134422882d28fd0b1616281cf2997203c41754c987fa40d2a63c3fd08a1531611194c38cee19cc3ce54c1816a4b52a5fc28f297b52cc19d45a1867220d441e884b111616842a154bb87fe1f4c79354b98d8e174c3c954b788164b7aa5ac5d3116152ce41c8820a953207c41b94a8a9631c54a4654af829a1502a56c4b1099d52ae2ff861ea9530a2c1e08338a94f1f4411754a58cde4f3a9c1c8950a8522ae11993828fcb1f9445547a9882a1ea2a51c52128cd528648a8899293f144c309549d87e21c543c74ac395862f3aa4dd46d0acd526605780a50051525e18c8356a92b16c4278490789da226e338847c90a3214448347f186721fc444d549388824a743c85491a5b20dc2a47c4090fa2176c3cc548d87e23fdc3c7548b8d3e08e2a44c5dd038952062039480a90f14cc0a55485848a460aa41c89b0fe20ceaa40c5dd28c951fe1b681cd05892cae2fd8b2aa8fb19cc11347558852180422887550f6551e621483fb0f92114ca3bd2cd0bd20a9496f547387ee17543618790910f0fec1808886a8e302cc966436f845a0dbaa31c0b30381517e2588508a71705341ac52f980ce00a2962c63b28c54a064168846995f241c44c86129587079c0ee81e925022b0c66a92c516ed2cae06a81ce95872cac56185dd195d4bde21492c78f9a114a962c0b328b54a060f28b06977f4bdc2844af988460ed42264ac3a5022caca328ac3177e079457c4ac383ce07f4561528187f6101c595cb2b03e607745df511ba7160a1a81fc317045a213441682c690ab1df439a831710a940d621183b508a140661ff8f2684db10c41364fe78d42122a78dc5f909623fd20a8c6190fae054253cc6ed0f5505460a883fb28ca0c1c7f38f1b0a42143c7938a7908a6103480c8ce519b232b462f8be30962035481a858d19ed40d62fd817d09064be40e7501987f63f9c07780870b1a063481a81dd0ec2406281ac18d17722e945ee86ed0e6a05ec3b0911aa0332d8c3cd8b8702ee1cd488d4ff7a58e0ce27fac7ab111214227f3c4290f9e114a3e1c7d70f8505463eb81509e57059c0e24a79884e114c092932882a3163c30c81508f371bb45a6415182a20fe47938f1b0a4216343cd8c9b199e312c66e8cdf082e17cc1db8451085233943768a790e6a51b43d647c3876e021a3cdc15107f23c9c3cd87c318460edc0438451024a04ac213842928b62f8468080ef171a40fc7f3809b1fed1f0e2c685211e3605441fc8f270f361b8c1db808708a2049409584270852516c0778f2b0f86306462886c71fe91f0e3e185d30ef640d43638bfd1816306c25885f9203140d62e9877b0f8612c42fc8ff5186e314c62290198a5e228453c4ff58dda418480c80d51fe93cae5f18c2518be2e3c06a8f2a9fcf1bb462e479b87f208be394879882a33c6c29081510bb61f541ff879925be19bc370864b0c9a190435a879b045e3c9c7f38c95195a30dc3768727193e11dc235858d0916328c241922a9fcf148478d81510bb61f541ff879925be19bc370864b0c9a1e6c11786c30a1e3f9c66c84b10e4e1c4467885cd08d616342648cf710f614bc44a853e9fcf05441ff87d50bb61e6496f866f0a421b84325864d0f363c6c3248641258a16343a6848b08ee3c9c11786b50eda1da40438451025a04ac213945b25021cd47f390350dda120c628846b245d4a065ee81dd170d3f9e940922104ce3f9a962c15107fe1f542ed90498e4e1e6242ac8550f5940d63768c449e4f0c14443c42508a5220621282e4851b152c2e0422f8e22326c6678c791826339418b83a1045d054678d8521110e05441468c9b199e31e46718ce5062e0e84440822f845e20d444e858f19ba29e42c68cde94f317e424187350a5e158a440c7150b1e3372117c3ed045e0ce45be814d104f1774a0c428d82a2221c29086e31e3612c41468cab190e340418b83ed104e2e342ee83fd038e071408f812b029a220441a87d707da34042298087084a109c1ce8c5d01de2f8419a86ed01aa412413f90609103106c3be87d708a610942138c5d17c209ac0d5884a904f143c0da90350b1e33ba29dc7350f510a362588151110e143c3bd85d30d8e0fd41468c890bf2209c5ab81a90136133c43b888110fa229c4038905037a1e4c29d858f18f9209e4438151051a1b1c2e984b10a421b8c28785dd07fa071c04b811f0256133c43e890511621ee42298425084e3c9c5d8428d8962143c14690350962209c1fa86c70ba6026c2678881100e054c0de48278b1e2e0a3e1c1a903562cca146c3f50d8e174c28785dd07fa071c0e2809702560534267887b110221f441c8827120a1e4c45887b9010e1f0c1e0832b05191f0e1ce8217066905460ac84290c021f3c3d987310f3e221c2908f1b086e182c28787430b1e)))) (q (q (ReplayFast.packedGroup 6 0x4c2c022866d09e6098441995290aba092c71b8db71c9e131c29e8c0c9067092c71946c184c244943604701898e4572360c7751c150bfe1ec85bb11be4e6a169c9d7002600541e583dd056216fc2da83d30b5a0f642dd86c105a60b8460a825704ca098441982ff1c463bac3808e9090670f642dd8d551ae23584380c66d0d32237ca9742ff8b5a16fc4eb85b50b761b041ee83d305a60b8460a825704ca09846e984f305ca00ac009801507960ac414081090e02236417f84c724ce3a8217fc28115aa0bfc3ba8e7c85ff0a040d78b97035a2cec9fa88db10660bfa46cc1ad1c363aac02284c72a6e372a380c7011d56197c9fa84c70932234646c930508dd1c06344845b05021acc34c8c0f1c1639f4336865f27ea131c32988d113be1c043ee4c0f8d320f642dd907d11be303c336952f8ca64e6ea94870e981f16d424085bb0b0e383c6ed8e29098e15846074dd3802600541ec85bb0092386c9cd8e0a982b0f741e982d305c216b42da85bf0b761b044eb8013002a0f646e98c1508d22f9c12c82551a6a34949cdc6990cd6237c329876b0e1d30566e98d0705020f2c1ee82b113ae0f4c16982e5182a16fc0d685ad036606bc2798d2927ea131c46d8b3b172e20cc07482ff856e03cc0f082fe9ba70f2c1ee82b113ae0f4c16982e50b7e16b401e803b09e654ac6e981232a72304a6e9c1b3035e0f741e982d301d20b925f8c53d06662fc260ac5bf035a16b46bc8d3d050200f401c84f31d66374c263953697cf2f9c024803d1a312f9e694803b1c1d278e1c1939a85a7278c1698be7182954b670784991c25305668c953504ca08ec34c8e1a97cf0b4c4f1953504ae096411d86991a690b4e4f182d31aaa09641208d7126323562330c1b3035e54ba169c5ad0b7e275c01e84f307960f7415889e32a5a54ac01e82d31c1e131c5f382bb182a380a169c03d04b2090416984c71d564c6471b42d38482198401c86b3005606b459d86cd11b60b4c60a821902a636daa96ce2304b20904a9649e393ae0f2c1ee82b10b7e06c40d685ad03664c2c02284f313c63acc6bc8dd3098e0a04a9bc1b7167554b672593191dd5278e2d685bf036606c498584f313ae00ec1e583dd0562278c683824b1ab208ec34c82651ae1278e0d981af0502278c2638be7182a03c4aa14c1597ce16d41e9823b0d461edc3768c1493c734a41258e3704761a641328eaa93c315e41ca49d787960f74158953b2a5a0f2c1ee82b103620f4c0d989e12a7a54ac4eb82e1041e278a4ebd52b036206cc4eb95371df20aec72392a1841e4a82a9bc9d7036606bc07881b10366550c107802908c254daa95d5452a5635d2a9ec9e12a5a0f2c1ee82b10b7e06c41e985ad036613cc2308029041e0b84aa0954313ae5514a9e8d74aa8b09f41408e1eaa87550c15e82b91c95550e2df85b50b5a16ec6c382bb1b4d55060d981af01e12786a9683cb07ba0ac42df81b107a616b40d981af1cde35747398e0713c20a0c27984610052083c1708e2f13ae0b0ca9fc0f11b1554b61e583dd056216fc0d885ad036654b47378d5d2a7e381c4f084f308c200a41078e2f0c8e18fc12386af1cd527867038283036206cc4f084c71cbe1184014863f08f554fe1e583dd056254eaa9ecd591a9a355415c827f13ad54ee0d881b32a7954b6a9683cb07ba0ac40d881b32a7609fc1408d552a7b0894106863d005154ee1e583dd056206c40d989e713c727ac01449e1836206cc4f089e3005154e6a9c84c3097e3592a9ccd6d098e3a9aa9bc1af13c6267406a8d93098e3532a9ad5350482095c68e55359c06092c68c5533aa6609641268e02aa67386c1208e42aa63048c967552d836206cc6ba952d0052083470f827d07960f7415889e6aa5b0f2c1ee82b12a5a391ca9882411c3d54c631e8224aa5f048c073552d836206cc10780290c7a54b4a9782251c3d54be31e869f04b21abc773552daa5a09fc4f5552d8c7a54b414089eaaa5b08946aa49d7836206cc4eb89d5005154ae13f8d54aa530d2c11155278f0a1aec2e055258bc6024c04585c1079a071aa91d2cd007e53f2a86c181030a00a21a8c3512a195486230846509d5547e2e394ac85e309ac06982f0aa3b10b4303818703ad546e28295198fda228a178c2f12a2f107c3769298877710b40c181d2851f02ec0e44289851e0eec144523392d607e449a4fcba4663f2c24c924eaa2b12542518f9caa27178c3e8872716c954462e787150f264d249534b6588161e622b8c5710b810b161628b64aa1f1f2c3da54b78bd252daa7ec5e929f9541e1f482ef2a0d22c67b8916d04a644a2428c8511161543633b822885cf1d0c30287b285c70b9c1e882e2aa17171c65788b0aa130bb4a83c26b051521462588850aa0b00a432684b6aa0710cc3da5501816a4b32a7fc5db0c021f1c30f54fd88160712a7dc40b259a138c0b842cb81aa1bb416554f9816a070aa7bc87d1019537e2ed94dea52b1bb494a87aca9eb1a8c11c54f3812e0702a78c2ed29a153be38a8338a9db1f4c22847558f9e0ffc2ed87550f3153ae1ff92dea51b17f42108735251953a60338236a9cf44440e6905ca7074e0c48154e5884217f43d5433790720cdaa71c4290f921142a70c60525cd2466212830508992426339822490630b2c4188508900f0fcc48c8715100e2424a5c54df8faa) (q (ReplayFast.packedGroup 6 0x3aaa39dc09d07960f746b282ab0e753b7e1ee83d31de523661e583dd1aca0aac04e85bf0b5a118431e864b11b1364e27d8d929c6f13ec6a64d6592fa06cc0d8930b0b7e16b4276820d00a200ec014952f029e06bc71b8d65092a0b124e1c98703ba270a71bc1b30362083401d802926163b7c71b9537049a1dd47555537849239f276fc1ad035e3b7aa97c463035a06bc6b48ea11dbf13044bc81dd136525f671f8d6d00a2053c0d881ad0b5a16ec0d9824d0482092476a823d1d0a0834985803b23da11540148ea71b8e3b7c2ae853d036e25f29e7d3cf1ad14f7e33388188e77199c35a873b0dbd4f3e27c8d789d673acc6c9890d1c6d4e6e27c8eb29cc706546f94d878e421e626bec7751a491c3e33383d90b761ad4329876b0ebe1c3a3edc27d181101466be8051029e34d412b82611c363a241a8819f1b950d460d881ad008a0d240b4405180a2053c04e86670fb61abc69e83dd07a61a6468e82e105761dd43b783508fb70f2c1ee87db055602743338051029e398c89286af0d2e092c7258e3b0a02361a97dce81093239f2779c2e12a8139ce33383cb0b5a1abc32087690ede1e6436e4e6387960f743ed82ab00a206cc1ee83d3035e03c489282e0981f2b9c58082ef15b121be12b82611c151f6e04e86670e761b7c32086ae86a334941e583d31a92113c21d8c4082eb0f2c1ec869928ba54ec9e98729008a0ecc1ab4051813a1ad4028835102e91cee1e585ad0fb518ce37a87c529990d4633386df0d260f2c2da83d30b5a1bd43e287990ea21eca0bac09d00a235f40a781751a690bfe022835082eb1ad4125825704c2390c70d8e89041e1a7c339953b05fe00543294051813a35f40a783dd07960aac3398e631ce64bec6b881b303624c2c75580510d3e303a028c8711d86014422c8109005a1ad49cd8ef3049609847218e89121a08ec9e991371b3e0adc1af8df3011222ec436886f0ff61bd406b879f02ea1cec31987dea7371d84982c2611d114bee3ae809d0d6a16d41e9907d0ede1eca83ec6930de939ce6be809d07960f741558d350d2619cc3574e63836606c498588711cc6206469a4e639cc6126440c8ec29cc720647554d7d813a0f740d883cb03662a9c739907d1cc64c2c1558d7c9cc721c469484a5093e398a694cd2d092e34a283ecaa7029e06c40d9915d261641f46e9515da2ba12942538ea6a2bb34c42508d289ce7053c1328e731ba6053a739caa7029e0f740d883d303664c2c83e8d29092e34b473982e5049a50fc68e507d84ca053a739c3dd07a606cc0d780f125f60d72731c8711d4135f63388d7c9cbf155423b4dd384b234626bec4df279d2ffe0288486911f1ad49a9414f829e39ac4478d7d1cc6374c690803d17fe397a6e9c25f04ce094c7038e5b1c5e01146dd81af13c635626bec88f029e39ac6e98d2104be35f470380451b75374e447814f1cd600ec703824725e638ba6bec26704a6396c71788f31ab306546f14d518c821b824efc1b1035e15ec0c5488f911e053c735809d17e2397c0d981b113be00a42318e6317ff125c55349df829e277c7354bf18ce22cee26f847a911f053c73581b10366223c01489df841a083c4ebce07048e38ba447ce67029e39ac6ae85bf035a16b40d784611cbe13b42608979136606ec432888f0982128408781e30a3d23c60dc809c8fb71da43ed48d989da1b82408c1b103664f7a3fbc6410dc9053e04e814f03711f6e3b78798829f0f741e981b3035e1a4c34c86971ce60b8473185012a7d02764eb809d029e397c024803d1c0e348412f825b1cd60b4e3ba8e5a829f02746ae8e6f13ae053c1418e07008a36ec01d819f1a41086633b9528829f16b42df846909e602746ae8e6f098e275c1e583dd0562053c69084c700f630220a7c1ad167600e40db8dba813b275c1e583dd056216fc2d682d31aea23642798eaf13be34e401d952b11e23b1c04e8da32a623b64260849518110276763803b1c3e199410280391b9e1164015808901f201540db809d0fe61fdc3ed8811029e0862553c1af058923c643882d313ae277c69c803b1c3e0f741e9824104b2391c7738699047623c417249df85a60f2c1ee82b113be099477349df84ae387c336824b04c2088c7238e8d0d320ecc9e948d9809200f470f883384ae34e2360c08901f20282169c3cb07ba0ac44eb86c113be0a042df85ad11b20b4c2788d310986044441942d38d820f2c1ee82b113ae277c14085bf0b5a0b4c23484c709e606bc5cb81ad16760f2c1e981e303c230445ff861d08a50b4e1e583dd0562275c16986c111b2277c14081ad17ce34a40238d0f021a06dc5f88aa6982b095412c8d250eea34d25f8c215025e550416e953491b3277c01e803911b22f9c6e0824104aa09640c98e371cfa3aac83e8de891b316b42df803d09e60a0446c4ad5835a54da4efcd07007a00ec01c952b1aaa09646b887691aa235546b283cb0b5a0f642dd8d7d06b615745f846c18d820b4c1328d710d2635c41e583dd0562092c12b82611ab235546b093d30cda0ecc11146c185a6275c36089df15aa09946cf954105ba303e1258e4295ab099456a8eab0092303612b8e1a95ab042424c870093bf21c41328ec291b7131c252846e91b3131c6094833826e2b52360c2570d8201cca9a828113ae0f2c1ee82b10b7e06c42d685bb0366) (ReplayFast.packedGroup 6 0x1048b28e47275e4c2c27580c301920a7c73793e70236092c69c53e79d1a35d40d9804103624ebc106802908c64fe29d7d3e71d8e4ebc7468d75008206b40d995111cde047414f80c0aa23017469c91650496391a9f3c0631a7245947238e8d1aea143c9f3829f049639baa1fc3cb07b21dd41ab8226a2cb4594033806f27f34e6c6d153e7808216fc0d685ad03660324a0084eaa2cb3a346ba8041041a06c40d9802908c63b1c8b293af89f6368a8b2ce8d1aea06cc02081b1041a00a42318ec7121a457627c8ef89d1b025c8ae8da31d1a4f9c7234e8da2ca34e4115824f1dbe3a349d791ed1b9e45940cf8d38a75f459469c8e1f275e097c77353e780ce0274753c2d51d4d4ebe70f91651a7245746d182571cde40c41228e46a2cb45746d18097036606bc02e93f9013945768ae8d3909fe13ec77c88cf1d8d3bbe1068eeea2bb025c8b2915d00a201bc9cd515da2ca4ebc8ae53cf80d60e0c11b53af85ae364c9cdc4fb1d8d4596723824f1dbe1dd4746515d89fe3be2867c81125fd3bbe1238e1e9dbf391c1298ee69d9700340784ebf835e34d48ae82c49d674f9c2374ea7836606bc03380f09b2f17541fb87909b17367c24d8d969adb362c6b64e379c6e3a864b58201130938de0f98d9b83ba269a6c9c06f287d362e27f84fb1d9535c6711825f1dd535b62df85b50b5a16ec6cd8da709f2365a6aec1b1035a4eba59dcb3b1c5e09947214b3b8496094c735463384c238ca0a7c051001a34840a78d0b00ce18cc1e583dd16760ac4a149534967718cc028814f1a1601a403380651a3a34841ee83d3049234943878d3d05c20aec3af8b3a8e1f006c00e86930e1d18ce028814f1a1634843198d34982b34b424d8d2917e234c259dcd131a3a34b42da83d307b216ec6a2839b0b0e15841b58c328c67019c1268d1c86a31e64371414f80a218cc0358d13019a341c690814f079606b41e981af025e07345528c15036e34646878351089a349421c8ac095ab34a469a49f7909622ca319c0cd1a420f741e98d1d05be0ae40a781ad035e04bc55481dd1575053e028814f1aba041c07b8d2100ba362a0a7c113021a0404683805d1a99014604e80510c6619840a74963835a06bc490892703c224e2478c63d0c7e00a246cce230a023612330c671007a2cea0a7c05112c600ec33088d9029e2a9ca9992f311e1258e041805091e309646c984971c25198602888f112fa1982478c8d9029e083410795328cc323646b88051029e0f740d883cb035a06cc33088f115aa0aac70d89f704fa372c4b1803900512b560d881ad036600ec4c6802893ef54cc70d869f04aa064c74491371be523c60db93e91b95198646c8051029e027447889f707ba0f4c172866093ef18cca9880508cc32364775863300a21984a1f8d9f0a023b0a478ceeb1d560f740d883d30b5a16ec0d98e4305c20aeca9982490ce600ec1138e89005211541a48eef0aba372c29e89f691b318cc028814f013a0f741e583d30cce1abc32086930d322044170803b0cc20aacaa186df07ba0f4c1708beb07960f4c17c8c410e771f4c229463380a202742df85ad0e76083c4be84ed11b21a7c4788ad51daa18cc9e94ad580a21cec47888d90d3e053c04e93d315aa19cc01d822704c60ecc7424ad591e238dc0a749418936128475048f19ada1cec46c86e900a2083c4be822b11e23a8427d8eb291e306cc0d8873b041e2b54014814f11b2243447881110b7e16b4028897d09da1304099894095ab35b40a78ad50e76014446c890d007609646c284fb1c2535b60a78ad5013a1cec2df85ad00a2083c4be84ed11b21a7c9e98633121a23c40d881b308c600a401d80391ada06ec43287f504b236148678db29adb00ec6c94ad5813a1cec2df85ad00a2083c4be84ed11b21a7c9e98633121a053c47883dd03620f2c0d98eab098235b42318029007600e41558e1b1b9609f456a4d6d9b3e35a627d8ec28c671a7c35a85b507a618ca478c73b11b21a7c04e86b50b7e16b4028820f12fa13b42da83d327a623c46b886338cce18cc36e48f1829e1cec46c890d1a9a014410781b1036623c401d802908c613ec6b448f184b2355246cc8f100a21cec107814f036206cc46c8ed51ada118c014803b1c6f096411e4d6d91e2236476a80510e76083c4be8ea7035e3afc6b2c49705892366028873b041e25f404e81b103662364339803b044e204401493d308c64a2c6b68d6509824f3a6b2c4631ac935b62df85ad09da06b40d789791366078451948d9829e014439d88f111b2083c4be83dd07960aac97985bf0b5a13b46b64d939d5609647074d6da79e35942608c09092a12847614d65a7363a8246cc27b1ada23646b24d6d807654ea46ccd6d25e623626b6c481279e09f427c8e229acb35b413e823c93e31a640dc48f18e761a6447849d582ae544246cc5bf0b6a16b42dd8d6904fa0afa39dc14f0e763594a9985bf0b6a16b42dd930311b125f60d881b308c200f401448d99c76090415f47db8f8a1e6239dc97d0e7638dc1e983dd0e760b7c2df88d907963594155897d00a2053c2d689d513e213b46c984c10fb63b7a4f8c3d307ba0b7c4ea81b1036600f440880290c9a27c437c95429dbf13ec6c249d5836206cc24a8d93007a2044014864d0df2550c4ea827d22c91cee6b2814f1dbe1ceca994ef3892a))) (q (ReplayFast.packedGroup 6 0xafa074c70f035e03a44f882c500c2083c4be83d307b2371c495d3eb0ed74bac2bd89e081d31c3c0d981af1256363c02e876b01d124ae38789d71a7235947448e3307ba06c40d683d3036603346aa805f1b82377c1528d6101ee4f7c1748e91058624bc554892b036e00a401c8dbc9bbf199c1ee83cb07a60c3418982e926fe11426e0c12d1d0a4f7c6e04d558e1e275c69c8d651d12199c6aa812d10323a146e0c4ff1d2135563878de7039a0f641e98391019a275c0d681b31aaa03dc6b08037054a03026aac9d70e1e34e46b28e890cce38cc1ee83d3035e2afc4918927045a0dac55d8e9905d21a549eb49d79aaa018c02e89d70e1e37046c78e810a023a424ebc6b507a606bc6aa805d07ba018416f86f90d260b146aa89d70cc2018c3878dc11b8f3a2474084971cf937066aa80611b8e066c6e049d787a6355402e83dd00c20b7c031800d0e1e02140998dcf13ae377c8b08d6c9bbf38fc74282491ccd373e33982a9044922fe0d681af117d371e02f8d549b83377c12482431bc634e46ed4d819c36090c7214d659aca09741288e029acb382c1238e32917f22fc4d581f712c122fe0ef81eb12dd1dae08d812100a11c3e3b588bf1aca0174030806300be377c6f18d811bda09343874d65917e35560288037010522fe3b581b1035e34e46b28ddb00be062c0c48383117e380c6aa87751c36507411e89df0abe16fc2da85ad0b760afc24d805b27ee4eb47074d659aca1dac02e806100c6017c6c08ddf1bda091c387cdf30e1e14046fd4d658ed61dd46b28dc11b8e0e0c6f493f7035e0214162812d1b9e37dc71dcef31d8537a63b587751aca277c6e3c5b50b7637cc1238ddf11be4bcc2c34dc1836216d42dd81af031237cc1238ddf11be4fac2c34d65836206bc0c58df3048e377c975820f12fa37a40d78d651bd934e601d88108ed71dac006803700a2507401c803d035e0b140c98d38954f1dcc5534da38cce458a69ccdc11b8e128469c4d8b8ee61e623b5c76b010535a60b5835a91e306c40d988f0954f0f2c2d686e30dc219bc3cc476b80c601846d188bd154e1dac2df85b50b5a16ec0d787751ad208f415f8e1b09360b126b4c1af1b9e0b146c58d691bef091c24d8e3a9b9f38fc1238ed49b472a9c04180610eea275ea9989d71cd52a9e3398227102208941a482a91b45242634d86f88ed719840428129025a014403080630ed619cc11383491b9d1dae1e585ad26ae242433386af0ed61dc432087990dbd24260d79533058a39ac7178909092e2a9a6e7c085025204b46d1c05100c2064c6db8dbb049a34e63ba8dca954f3b0c1238e129213383c1238eaa90230a8448440c38cee512204ec09d001a030c7578aa71b9e391c4088da300d2017469c48119b9e391c55380c31d5e027400688111bee017c0368d399a723b1c24f8ee727624e6c9dd866b287d2e4e3ba8356902303346e78e4701863abc04e800d10223b641ee83cb07a606bc7468d39010a04a40968e6f05be0ac415c9401039a54ac5c94e8d9b9e05cc04e80cd00e601c40618eaf1dbe387e34b93f29b9f2a9c0618eaf013a01bc0308ec71a72127c773866b0b5d030e0d782c5013a003400e80c31a72129424c8ee71d8e4594723939b0d2e4c7a061c469013a00344088ed90b7e0f741e585ad00c6017c76384971dce030ca148dcf09e60ac409685249b9f20446ba8ed88187030c6fb4d7582520212061c1b1079606b41ec81931b9e05ac0b485590eea0d5204ece8d1dce02740618eaf154e12940428d388187030c69c809d1c3e0202061c09d01864b3c6d140c3836606c42308e1f0052083c723809d018635d47468ee707ba0f4c06680f52552127c76388711df20ba4161892a9c3f06cc0d8930b1c3e3a34773803d04be34e204ec0c3013a3a3477388111db206c40d981af025a34e416284a51d5e4c2c12f8e1e9ddf19d472f40c39d1a3b9c4088ed907ba06c41e581ad036606bc0618129025634e416284a51d5e4c2c02184e122b9030e7468ee710223b640d780c31d5e3bbc01b8d39094a0b12777ce8d1dce433c7638463036206cc8b280291dde391a867ce8d1dce06bc86782c48187010c06150cf90223b6424f84971a723abc01b80c389c2030a746c8111db23a3469c93031d8e06cc0d793af013a433c757866b0d5e1a4c77c85011b46049407450cf835e433a9d7c8111db23a3469c930328563abc0d790cf1d8d4e6e1228e1ea19f12641624e8d8b7e16b4461809d025a4e7c2798524918704a4419c037010120464088da32736230c7468d75008620cc03190ce906734e4419881127f145960d881b3041e01bc01448c39022368c9cd91650a1e16b42df84eb1d1a35d446193af106634e29d7c3dd079606b40d98037024e457615680c8906745944198e1e9187143c2d685bf09d6459470f8e8d1aea030c01b8d391067091412f8e4711863b9a408d1651c3e3a346ba850f0b7e16b40d981af106639bc08e915d00d2204407384eb05aa030c7238037048a34e28aec8331cde3a346ba811d035e457416c80eca2bb457476348119d1a35d402188331cde04748b28e1f036606bc03480e710220b5472393f3048e3b9a419d1651c3e3a346ba850f07ba0f2c17582ad275e046c41953af8b7e06b42d681b3018e030402184eaa2cb3a346ba850f0b7e06c40d685ad0366) (q (ReplayFast.packedGroup 6 0x37ce0e381c5007e4dda6b0cd6106b537b60eb928f00ca03aa19ec401067a50ea6f4c04308fd377e00f818e9ba7018411b4dcfa50e2e2a6e5cc0d1212032a6e3c33d07c5370630484350f6d368e1a482ae9b3f1bcc3294d0b8bc6342a04cc0990a2a52b26c7c0cd251d362e37480ca9b0b10b41f14d819046541a6bec43105d135c602094149adb100c6364d658802059c05f81c88e7f194c39f8235072535861eb82b28e271c4c460473f8e7e1d1c3294585863216126aec403038935660d695249aab1194a824d4980d64bc2373c00f0dcd30562138c149a8319fc80f49d587e2275269ec5132a3d0bc62fc82f08e0303e43804d35881251da698c1471fdd14ee20d853a97cf10145f349df80da277a696c5cf293934a61ff94e289ef00cc27b4d2580be4e02690c3f529713476203946498db178c79548bb88c631b202cc059117525f62139328915f06b4457485f835e217a154c67305510d0e1a1897c8ab719d42ad4d1980925002689c3ff29bd2d962f48b64870301241c04d0b838a071c04592ec8a7717d429d47a78c0210bc3d9459d8b5607221b4c90b0f561e9c2ce8369109530561838452981b182421a87b297cf1ca43cb4b3ba51e0b1256ac2e105ca022c97c4aa98bce071a0b8c6db02e113f63a093d486eb10d427e42a980820aa4114437386ea0ef41b94aa78be614bca8d856492fb050c384455b808e156a4b1c05f261d250634e86f49257019407848bf917e258a475c0b70db9236621d8a4690df00749b042d382ae055455541758cb611ba0a7c4df091d03a604e817505a603a40a7867310220144006886f044e0d2459d806b11b209947318dca91b30b4c0748b3b029e20440288673001a21bc113834900d635646dd414f829e39ac12f8e06829f099460640e985a603a40a78d211a6a20446e9486f90de099c1328e5a90df4c14735463387660632169c1b905a62044074814f0d321dd443786331c5d21be125824f1cb520460208dce85a703a41698d211a3203a412a8d7c85a70b4c703877510dd0b4e12d825705a51dae024881082eb05d404e470fa6b21c7215fc2bf0e1e344a15fcd250ed634d20bac0e907960f6415f88d90ce62044150804504460d5c3b488eb1d4e05d2475c92b1a6a34741288d2482eb16fc47585ad11b22044024804109da003415f80e920fe05d4554897d12823a141338ed492fb3a441338eea928313fc6cf82671b1d05d615081750dc5236615f80e906a22364692876b13e234d246cc0e9057e0d4446c89f11a25236607482bf06a227c4387435191b2346468e82431a490afe47580e9057e0d443ba894086a316fc1e585ad0ce6204415080412a520124276903b06a125064eb8ea7128241fc5548d7115aa13fc60a494193ae01bc4a08d311a5a13ec685494195aa250427d8c14857f2a9c006881111d603a43ba89d700de019c4be82bf17cd305611e825f1da92f9e6b68d30954f23ac0d883cb0b5a06cc5538be710220a849859529182a362c3714be78eea2f9a687c0f102612f9e47580e913ae3a9c5f381309a0f011c6ae4be781d2189c5f34aa99a62342c27f8d3c954f23ac07486370c7219c4333867311e2305455389d793ae2aa469a4c158b7e16b405884ec97cf2f9c75f4aa784760c0c553492f8eda362a3f3c7e727f523ae49788ea97cf06bc1628be704be12947074be7835e0b144eb8eab274612644a04ad59b3e097c6c2497d8d3e0b5c9e449419d86097c70948eb81d2250469a88eb0256341c0d883cb035a0f4c0d981af058a25f456a8c15042a2044150804526162f9c68781b71a5219cc111834b0eca34946a48451087a2dba694cd0f035a16b42dd8d410aba14f45c14c159a32091c9798d1c92fb0f2c0d683d91a5a34a460a849709be19c472f804700922f9c6a08d0f06b60ccc0db8b56928303a41e585ad035e199c3ba86af0ed234941628da30ede19043cc894105421b7a495c97d1255236646c825b049e380a46cce33048a382a15fc2bf04be2362689ce8904be382a387c2670e1d275e4eb8e43048a386a4ebc25304be380a495ce8904a638ca475c0e907a60f644758da3125e34d456a89d71a4a09444958d1c95ab03a4006806f10222aa668e82471a31275e6d180e91a6a0f741e98871259e342c4eb8d1d05d2091c18682a11a31275e0d681af11e6344c0e6932d159124be0d7807b058923ae0d782c501d2275c5548ad511d624bc97d825f0eea3b0c24c8eaa95ab06bc16289d701d234943ba88eb15a92aa6074867310220a84024822306262aa46be8ad495530edc97d49d787960f4c1ce894105420c4ca1c845092fb099c1278e42928303a43b5870f13e239cc26f892f0486096c68e492faa5a34623b5c25d04ce3462387cd3504b6386a074c1af13ae34e407482c5125e083c030897d13e21c3c35289408e1f275c69c870f125e01840d782c513e2083c4be80e927a61dac4a0d41d155209744a0823c955338ec76a476b80c20f4c1ec876a925f03a44eb8d390e1e16d41e98d651b02199c40c81b90d2a1edc4978e4b1ca6380c1e583d307b21dbc3b484511cae0d54727843d0f420cbc637492f87a616d44eb8d3901d21c3c6b28d810cce20640dc86950f6e0f641c983cb0486388c71483630ede1144715843d0f42324246ccd9f1d86140477542bf8b7e16d42d685bb11b2) (ReplayFast.packedGroup 6 0x212c96a809727b60e7421381af183a4f4c3be8323042e4e447bb94c9194a106c193484b81e61b8ca94937d0a4e3f32193c317042e0c8c1fe83f50bce4b540e29391029a345c68d94d1066a1e2441a8f7310960d0c725432583520c9419381bc9c47101c71155739a6a4b8a395c41b0e553abe20f8eaeaae3085c60e556fa8d2533c3cb47498e92062aaa5c4232a9555361ff84232a9955b61ff9048aad70b0c8c3433987ce0ce2ab4c3eb0f21559e02193769fef3fdc3c953438d424d0a462c5b111894a9e0ab92a6aacb09ac1f687e2a5c70ff497145098dda14223c9c3f10f25558e4058837067155861d18338aabf003c00f816eaabb53f4a91816e8657207c3f1832b050d556e67d9529aa5230720b8c40902e1361e2048d86aab310241f1555782921702484c4b31211555633986dc8e131c249b8c01f003203aa1b8c3a306e14dbe20d872b0e6a05ec9b8437788364dbc1bb55538862191c32686f52a495546323864d0de9523638a85cf02ae5232aa7c3a306691cae2fa872aaa9b1f4caa5c3b5089d41262f0904884570f0418a822a8a1312c428a8508aa9333f43768c56aa8b18dc37b43c382f6551219bc3370785551e06582d9027d50e636194eaa7cb1a5c3294803878e0e52393c7270f291ffe2169438864f0cb419393e505090c961f6832485b71f343d940ff85b603fa192c7ff1006212c411832484570e4c11582c6864b0f041928284aa8b106c39a93710a750efe1558673077d550e3368226877f00ec11342cd8dd24c6a164c2cd077e0b22aa0c66d055d54fe0ad94ee9bf71a646fd553d807205a2a12c049284954ee008801900f950ce0209432845f101411754ed808200fc1a9471f880a0de4228471b880a0edca7646258e3e189438d553987d20a1a6cfc6f11b3d3be6a988ef9018954de006816aaa6b4cd4a88553386ae01141aa5531802e00340625411806e5042a97c4312606039402f81d2aa5b544401d8352991b0ebc1d38c8caa57350c3c48d3aaa531b1c67042c184ea02ac160538b8e224e2a5edc17b02ee2f6a455c18311555496108820f05c1547e30287b6aa3746fc8988283200954461a994b904491cfe33986de8e571cd43d6472386321cac391873ea7871e149e155078c821b7aa0ac18302fe00a297cd2f900d60b7a9e9c2fb18394be617282df20131a7c9e947db8bca101439487da9fe300340754379a82a2d9207fc09106f103d697c8ff101ea03fc80453fb8bd206b4a5b93fb0d6a032aa82c7290f8a2d92147c5e708060a3a70dcd6d080606b42f388af0dce386c6ae54e38bea537e39a853b0a5e05eca4d54cd885e5332a5cc3530cee0d5aa56c42d07255276036818ea92b107c06986ed0bf2145425888309b0b0c646c252958e522d928d8c3550ce638fa42bc5f92529168e01c816a899f0a2c8d888250b46215c2674369883e20a41b4548580ca0622a3bc26b050951ae3e68ee6a55310a495454658be6220c44e94498a12167c2b3543f884e4a3aa1dc5df09d550e6303818703b550ae12e91829ecb3dec7b2825d1efd50561a694fca7e74fcc89c94851f214fce9f9825304be447a7fac5f91fe9233646a88cca803017403082dea7f71dfc60680cb0c121a6c7614c3f85fa0bd461f53f99f32461c1229140a7e73d9c1238f78a7cf191432586f4a077100410d903aa7bf0054013816aa7b7109c22853d78d3e1bda9eac607030a076a9dcc3cf08a14ec600b8236a75f0bd462b53ad84c20994125918a9efb09247be539b8e6a05ec7b0537f9fbe09647bb5361892e3ef29abc31907214c8e7cb8f990f123e4a985c1d700ca4a3a982c40102c602e40e0530380fa20cc01c81c09fe33ca47f8810b208d4bee72e8d2704c634da72ecd231cba099c73652f99e523c4c07d8f8ea5e7017c0c452f19cba38c41278d229dab0f5c155459d9daa3e1a19ec401067a0a7c1a4859c9acb178c6b252eb9d3a3bdc12e8e2ca5b73a7477b82671a954b3e02e9378a5531f34228434186820f8a138d3c904e14a7e8c98f8704b644ba8b2c22d074e3dea8b1c3190e8a0e4a8aec05f031d433e4228372a07700dc1554fef80d641fa795d48b29ea1ec277cc011031d3bce17282df0d3e3bae03093d29dcf1d146064edf88624a7a757c8290dda3aba76cc00d046d3b567bb82471fbd3abe06982cc827b182421a813c8da30c6c1aa46cf9d5e329a311c6d10c461b3a763c6930ca53b0e955816c9d7f0f441594eaf845a316253cc5f914f13aae1098e289d4f05cc1ca4e918b4e5252746c78504e60f8a744c401043a1cac1aa436986d20b1a742c05d0101388e05f8e229d03087439583589cfb127c9064e738a32120c2824e4381ca390a04cd4b528d60262147c163051d39be38187e69cd74a3c0458dec9ccf01ac11d4e63812237b272fd2db0d99396e0ae8163005102662e986c70131395ea8681d69ca710041eb83410555231625a8dec827b2314033813c9c9f18dc9ed4e4b84d20f8a723c3d707920d52721c0e3005132860eb92ad031d2ede6508179176d1f9e3f384f69c7f0d541ab8045044938ee5488a8d0ca538be3a193229c571d646e04e29863600a2711c5e7039131b62f3840318da22bc0e2885f0dce386e0ae80289c270b846fd82e49bef07146fb81c69c1f4adc9dc83e29c0f0104a144dfb80ce4f4a6fbc03f0189))))) (q (q (q (ReplayFast.packedGroup 6 0x131c23756079c8238e40a78e48ac0b1e143bf960492831e143c08940ac0b0a8439f46a18d4215e43a65603893e12947524b3186d6158459856019d7a12646a54bc79a8e3b4424c8eb896db347c71e84991c712cc615d8c3296532ca459881e703ba2db2598cbc703e62cc2affd5ff0936128475255ff9d82125c75446ff8d3a1bfaafec7850f06083423086790ca557ee34186851c7957e67628ead093234da759c65b0cb23ada28fc4bf0cbe3acc28f55cd87fe5732afbc06129dd57d60ea82c4abe72c6c3638b0aabe30ff40e055ef86621f9aaf6c3492721529e0eb82c4880b10142ed94a685b710a416d55eb8c06109c0eb55e980820a7c11286371ccd50ce1a59432abcf017c9f455e587b20f4c1c845838b063f9aaf1c0f30a494a7e94f824f04863ddaaf0c0b509dd577e1219186a7eb0a7c68c535b853e381a348c69126b52346263803111a24fd2aeec43503ad336e66d8be718e9576e3df8c88aae355c46404bef898e0a0c5f755d99eee1e247b955d788a240d4214874cabab0eb46405129a2523dc47d182431f0144a6aea825b049e44a2aead149048a4632a9bc0192a6d574e1fc959f08a157461ff87968ddf1a1c3774e57884e395aae7c7d116c957363ea8798ab970c5c1e155c987fe1f5422955c78fa653aaad0c7292b4155b63e9956cab8b10cc3d855c3842e08f2ae0c69709154e0e69687152705073e21081ceab5756ac252849f238d458e1d991628dcf06b437346d788121b5aa08c12728214f6e1fe93da94f3107c53c4c1587f63052adfc3dd01d21b0c1e582b0a07f105c81f4ad5aa4a2b52a54c3ed2951215620d8854a19b0194866519f84b209048cf55bd83d207d44b055bb83d226aaadcc3551c220d4a3c7c3f50f1d56de1e28394ab6b005c00680c89efb3df48c4824b1f353df61308f7ca2ff3e2c8bf824f236d56ce8e48f8f0932474aa1dc55728753c3e2aa8356820b01ac9c040fda96a2b4a07cc0f501fa03e40828f188223045c0888f0eab6301b424955af802e00340604de98d4a194a274c4e91bd156b67cd84971f3956ae8e5849923a956a68fc8499240935866b08478ab4f1e4447f841510b61102ad2cf911f16125c7c655a38c6e124aad0c4050f39567e1e783c506a9567600f80110189566e0a2816aab270834ac955998bd21e72acbd3f3068a39b469192fb84a638c272ed2fb1cb914ce04883e282c314cc0b04d85835e361297dd2fb04c2099474555959cb607127bccf7b1ef1564e10882acab23171c2e28cb2ab1f19cc372558d8d8603a2ac5c6690cda0d52ac4c5f12a154eb69d68478ab0f19ac23e4d6180923582ac2cf151f1204447cf55759c8e0aca9d6c40302c6010c0e0533baaea4cec08781191e253dee9d69585049a098c7bd5585a75a3dfc1248fa0ab07100c755835706aa083472d47f7816200a20b0c31b02c1154631b87f6851b1544146512785e64fca594c1e9040207d459450cb8ce211da6f4c6711bd1371e03194ee868b0d146e34f6f8f020c648654f659ede451c893824704be3d928a3cf6f04ce09447b251279ed2094c8904f6f9ede449c121825b1ec9449e8c582451f413dbe8a39127049e3dba557c60b0402115c0fa8aae9ac3100402180471ac1460e1eb83c906b53de6ac0917d2306099c7bc5581ab023e441288f88ab03094c12791bca6af190c29b4adf80ca019c9ab4acf959e2b7aabfc5c90b8e32e2abdc403035a38a695b8e2907c52f96031813495bf55ec5f282fb15bd2b3e17e8ace955302d4554436f882e0dbaabec60b26d607a41008ac0959f0bcc17c8ace9bbf005c6ef557b85ea0bb456955798bc63472393c5e10e4d55de1e287b2a90b0bb4a4254d1835e1c340ed54a596ca5294a5b4287903e0a1aa59c30725c951f6158804528f9521613582c6a8734e4427753fb8b5a50e40744b9983ba2e629bed57725c54af695e8790a53b0c5cab24eafa72251840e0427184e24dd25edd4b306692ede5ed8bb68e1b0cf41f140e781ce5212138d29d04e24b8c7574327886a06b43c0840b256e4fea138c32701e609c4a68438b886a3b9c173818e867b0e2c3864271864e3034065869b086a182494e81ad01e60ff49ed813f2616551cabb937d067a09c2abbcc0d07fa4f6c21a860903ae0e1c985813f019606b43c0870d07c603fc15181c105ce4c3aabad33b1e3204347c74115aaea043c08a8f14aaeb40340838f9eaa7726140fb8a3e9fe3003c7f85529aa764572a77c03b00f9039e00f801901cd5346aa38310a97f420c84a824720f14f4e19083e28daf1b5c3928796a75f51a4a6787948e1b051c3868320a6fb551c186529d83e22e2a193c32719f914262fc80d30a110c9e0fe8326911b0fbc4464327864e331a446c5d111194a4e0d481ab16610c9e19383ff26ea109c0f8845108a62e2c1ce837905d62d94a5b8d3529fa4b3464087110d8630740a680972ae20fb4a5f485d90ba14ea193c3271d5f07f46634e4ba53a4d02425d29305910c9e193888707f64dd421381f108a22e2c4258cfb073a109c62b93af07f60fc41da8ca5045a0c5c75788351c96071c0e085e3029a53bc6754e4b95222a3405c80a91c96395e3038e569c97315c652839d19e6345e376936e864f4dd40f88b8b07fa4f6c193884b876e3202193c1f1171633ec03b937501e64b8c18683fd2a5e) (ReplayFast.packedGroup 6 0x39841308e7e8ddf16f42d5960526b613ca375cd230492349a275c5bd0b5613b440884ea8d630f341ed872d172503ee07d80c3001257e469b94410aae067c6e640fb8012030c35594410b1e03ea355d6031a5e125c69540fb81f60024061852907351976b02844c88af0f342d983d50b56083422b81c5250e071c45780ab1d5e08940ae863d00524c2cabe936b15fe079c563445788ae2abc57f81f315690e6e9a78d33093e3b0207dc00901864d3c2d983d50736127c24b8d2b01f634ca1cdc00901864d3c2d983d51a5e3b042528ea501f73464a12848f28820e6c2908d65024a0c1c9478b28818700241ef83cd007603ecaa18221284a089c33980c31d8a57fc0428367825204b415840c381f6509401d95430012030c1b38d7500990d9e00480fb284a00ecaa1941d018503eea37805d00120d9c32e80fb0d42030c33688190d5612546ce85011db91aae6ca85011d691a86016848e818757fc06140fb86ce002407d866d0cf257fc76240fb8012197469c8ec928de018471e805d1b320d9c760803b0b7a16ac112827b053e13c46b5848f098603ec04495ff1d4a3b14018875d10321dbc0508ed11d9a3b4c3f982c30d662374377465d801251bc1b383d507be017403082df0f0203bc32e8ec11b3213fc766465d87aa0f7c16f878101de19746ce84f91b5119763c080ef0a0213ec76e4367a8de017402f806100120f7c1e68085025204b43558367092e197468c86610561197671c824d1cc10e6ea218d1886cf0024a37805d00c2017c0428129025a1aac1ea83df05be00743c287830b6616e410683671bea379433686530d2a1a4c2c387750d410d9e35587850f0608341b38e451b1219b432986930a0239321b3c6ab07aa0f7c16f87850f0616cc1ed85b9041a0d9c6d08d8d0cda194c34a86930736161c6d58b311b510d9e3c28783041a07341b382b9058639b473a866d1d8d0d9e35583d507be0b7c32e8e6d03360d9a32ec3d50b66076c2d583cd038e2c8c12483671ae619740db83491b990d9e3c083d50b66076c5d387850f060f6c2dc820d0cda194c34a839b0b0e2e745d1850106ce4dba355c5ab079a071c1ea83df05be16cc0ed8d991c7a37bc6b58e650572073459181b7033609346e28e8323da3b12350c3d507b60e6c3508dfd0a02360a350c6a11b1209246c846a18d4238d472a8e4d0ac20d9415e8c328d4314041248e928cbb39141248e8a89133b14061cead092a3b5a026c3df079a0884113867305610026004962309110026026868f01863ab424794410c621dac0168ee9001219742aa8ef08c631a3c10686790e26053eb158e44805b16f42d5876b27ea13c2004c0c30d1e01347568679091a35cc01695fd0d3a3bb40a78ee90d66346410687131c8a081c2d984630b561e142de83e126863bd4a208539091e12e433e9425064609ec2aa8ef10e061c7403c88e311ce1f743fa80090141030e02684a70d56099c12980c3274638e2061c4630f0a16f41f085b30b5608340248d190cf25094afe848f288209ec389934306461a7425c85392c0e38d472a8e4d01864f8c72888d70e061c3a317ceb12c0a3982244c04d0d1e34dc69594252882122432c872d1a8512260268d2b041a19e43898d1f288214e424784b9284a0c8c68c827b0d1e34dc350862f0c6215546a1871d11ce235436684888d4308340268d2b0cf21c4c68f95fd0d3a34fc2d984630b561e142de83e12686351c3478d37040e510429c95fd0cfa509419185551a861c0c38e88e30fba1acc244cd3b049a1dac691404d88c61e141ef85bd0f060f842d983d50b561e041ed820d08b2013432d84a50d421c4c9a186530cfa1a74b13804b00da01a403184891a2a0e6c1748d0d1a3e351c69f836b0586081c6198c3904621bac39986b0ac4f0134252820d0d421c4c25096271a3e081c3c1878508c6194c34e8d3f0b6616ac2de83e12686351c33e865b08b24b749808d150abe0dacb1482511a4e1db46a187030e7223bc46086b32c0a34eab14cd1f049a348ab13c20d08c61c4c1ef85bd07b616e401d8dc7044a0e649f4814b0052526404a81210246206e734824d1c811a8602684a50c6b19dc33986370cb611641ea83db06ba50bc025806d00de018c68a8d1f1a76350c6868685128234fc35982c30c6a351c3b083910d4118d6103870306d618d440d8230ac4b54ac6a5404d8d1e013469b962380c651ba9f2c3df0b7a0f6c2dc81230252025401493e90732052a347c20d0cda4f92026c4a308b23b5cb11876d0ec23bc477a86630e064b746fa804d2c4a4fac722836b0d1e2504b138069260258a4b15c24b1cd958a6092858d0a51589e6d08e45040e0f7c1ea87811dda0ba416182311872205c37588c0ac4b1d841ea83db27460e6ab11d2dd1d160f541ed89e12c43093c72246a18f061e0435049e1a7d627849d2561f9de23ab477a8dcd0e0657ba6f4c02f22451c4e3c2878308c637a2364c8d30e261b22b0ec7810de9586e2be961a8d8b1b1400188c09e1f51042ab8f0ea2d31e143c09168ac371e0c3c086a3071e1d32b0cc7611ca9512e022944aac2f125c27b56158cb612949e5544380920f7c1e694428dff1e143c086fea887510c5f882b0ac271d8477a56118eba351a9f2c7850f06118c9f2560f80820a7cb06c11d26ed582e15d8c4491b700b432b88daac13)) (q (ReplayFast.packedGroup 6 0x4dcc23687170d8a34ea063d3a900b100ce09695f6805700ac3b98481005600cc1e683d50efe1e042c3862f0c3a1f6422682d7018d016e02d8e348b0f00242d983d50096529a240c02b00661cc40618481001216cc1ea83db0b723bb43b98e8b0caa012c6fa8587072a324a32acd371d1645a4b10462f9a7e18861338e92818f031c68f82671c69031e128805b84a6349a015c033018600ac02d8ead1dda031c7748009079a0f543bf878119b2335c3de878919623bc43b68450818f00243c2877f102219ccb0286dd0e7e35cc73684b904f600c4310846f10ca031c3fa8e450d8224346d046218012198c778876d1d1618846fa804b1cb9031eb028e6d001221844358059049637d40258d3680b700ac019868d00121e143bf805b1d6a196c0638efb102219cc36e86ef1af5031e32d868d00120f5435688cb1192218c43580591bfa012c69f8bff005e236c132855f08de35ec73a84b9008204ac14f8313018a4e4406394c70762377a16bc7850f02087616b93d680b71a3400487850f0203bc95f86f5056e1a7c02d88c9043a38e432d86ac843b1a34004824d043a1ab2295cd3b2c0a348a10ec65b0cae18ba02dc0c3001221ac02c805b0cb6195c7598e391bd63ac43b6824d00965814ac0405b801221ac02c86fb0d1a087402d824d04a2094c11886910e6a14ac025941d1bc914ae2de85ab0efe1e046958d231a4e58146b8876d1a7613cc684952b098e339a10ec0091c7237840258d1f04ca38c4b028d711c92356c43488da809700ec1cc402b8066030c3c287811dee3c2475e802b1cf61bd434f804a805708747818781257e00240158d711afe131c0ba886110d60164700852b0caa3fbc72c465584a6352c09692ae8a571e143c1801500764d4c6a582531cb100ae0158031044a0a7c6bf421d8cb600243c2877f102219ccb0286dd0e7e35fc73d84b904f600c423788650fea1b046d6890d0097093472c40338186012c31b821d0a561a3439880090f0200cc75987770d5a232c43181a7043e3c3475e96171bb1069e022928280671204061804b0c6e087429587310dd21a9c34680090f0a1dfca28876d034e3af46ec865b00661ab446588c910c621ac23780590972380436e806b1e06131c6bf88c325b514ae3dc821d0e621ba4061848100961a9c346850f001216f42d983d50b561dfc3c0861d0eca1f643b98eb30caa1ccc35688c910d601642808cd519b2335c2e487a30c2622cc40481cf179e50fc0eb812505aa14acaf484f28e6f3a3c1338d3a8e670f341ea844c843b030c10e87730f021dfc30e87d9079a0f5422687731d16507432ec1a51a6d19561e683d50cb9087e3d08cd8843b3bdc0d3c7a100121e0466c404b809608343c187850ca6002452e404b818619dc339863d0caa1a3400483cd0b5608340258ee91d623bf435688cb1192218c435961700b214046e88df91b4a01140a080650052022c6bb803126e614e40e393348097030c33b86550d1a116c00486b300963ab475b86ad0e06232c52c88c080971acc06186770c7a195434687310a1e120422d8009079a16cc3bf878107b616e410687330abe161c0d387b90c3a1dcc2c58a5919b2335c6688cd50f46173c30988b511fe34b4639821f043a52e4a9a8c0b0d8e1e3c66786c90dce21b472d804b090d069e0b987310efe1e042c5858d0eee336466b8cd119aa0e7489b87a30f42173c3098e591dee3c3445b82530a7a1ff40d347338d6619dc31e86550d1a1cc4061850f08b600243bc877f041a1ccc6828ef10e061cdc3d187a50f423bdc30e87731d16587c02288d710da2304104820b15262a2c3c5878d13ee184a46bc73107aa0f6c02c85011bea368403281412702063c72187f384760e4a39bc7030efe1e0454d8d0111821e244778ef70e6e1dcc1d38e8a8e671acc346845b0f021ab44648a590fba334c3998cd88ddf12e4018886908dd1ac654c8aa10f7638ea061c0c30d621fcc377866d103200241ef83d50eba44941708c450f0233640398b0705ea4bc473c87710f4239641258e7a8fe7030c33688190d62002410687f31cea1bbe37785248fe71e143c18113127a092c32986991c991ac6336881901861ac4092931f0d321fcc73a824b1c991fce35880090f021fcc433c6ed19b11fce16280e118891ac62d983d500122cea061c0090b660f5406186b10dd7048c59d46b1810a030e06196051a4619b400483df07aa20648928d3f1a3e0d9e170960a81870d9c0618d3a86cf511c04280fb87be0f341b340c39a56197c3b496111a8634ac33680090e06030c68880452a860c8c3b787811a9654ac66d88190f4234fa061cd4309ee14f4af788671a4e4d643b896250e2d002600480c301f619b4358848f0eba2f1c37588190ede580446b8d3f11ba34ec3f987691a8523763c2877f0db91fce3d087f291af030c358848f0dd603ec004876f2c0219b440c875d178e1e143bf84991d6a1e8446b8eb70dba1fcc75848d78ed203ea3f9c77f0f021e24680470f8e1e127424c8ea88e1f34cc24a8d2a8dd703ec33685af01861ac4247800901f634bc5b68775049e3a0a358c0fb0dd65094a2093bb0d611bae07d866d018600241e683d50eba2f1c37788190dd63b34732870f0ede114a387c7810e1e1dbc769470f8f4210fc66546eb81f61bbc0618009224a1dd45b686eb0932) (q (ReplayFast.packedGroup 6 0x3424a198d4310d2002427b8d110c6a069a104c2eb0d52397207bc2b70576364c68f40c3800a028400486571d4a23446b5824d04ca38f4697806111850286002800901423a9476486732c0a39940618ec501ee34bc01d82270646098c741845506923b3c0158dc481ef030c7629605018f099473240c3ac0a19cc732800907be0f542d788191c7a0d9c76640a1841a118c34780a11dd219ccb0287131cda39141258d370076018c9f28dc681430284b0280c31a76002439b82531c921a9489b8662818704b46e340a1a74600242d983d5014238c4129805b0a55028600485b307aa09341328d1f00b71bac6e3404d8f0a1dfc27586c1009a3aa40028ec10d1e3b5c32d800900b63a1c0508edd1a82232c431868d1ade0a7c1318e6881430014760868f1dae016c0618e8680b70014760868f1dae016c770804d04f63aa432d8d0300121de40508e4127d601bc1af83851dc61c0c34080c71dba1ab446493d10e72157c9f040c78d021c0c32d84590d6635049c988cb11921e943d188d310c623049e893e30d960824001820b0e7212ec262878d10a64dca050c0051d820134754868f1dae196c00480a11196218c3468d6f053e093473440a18d0a1ab202dc0051d821a3c76b820d0cee1c4c3b68e4104a23a1a026c0051d821a3c76b84eb001201346b780a11db63aa432d868d10c6232c02d8e871a823b74061c26304ce09447348d3328063902050c7850efe563a02dcea90cb61a3443188cb0ec23b8c02cc6810d5901360028ec10d1e3b5c754800900824e4411283230cee3b84026834900563722026c0051d821a3c76b84eb014100ae32d84f70fce218c3158e14800b002401584eb0d8a016c0618ed70d06196c10c8ee1009a001402c8d6f272202841a484711b910286743826704c634cc3488e6880b300ac27586c500b6030c76b82191dc2013476d86830012196c434868c809b00244088673054239a41328263049a34cc7438e41007650340d3804d1dc61bbc6e4400584f61b14015805b01863b5c32d80091db6028476e86b3089e016c0158edb01863b5c0508edd0d6613ac36282191dc2196c341845b00120834020829f1cd20994131824d1a663a1c7208061281a3b8c3818d411196232443188c110d613dc002891b090e01642808dc90abe37c46ce90cd00f9028602d802b0d8a030c76b865b0d0600240508d6f053e39a41328263049a34cc7438e41281a1a7c7719137018e37c2050c05b00563b6c13d86c501863b5c32d80090f0a0f7c1e68781012e00c4263868d0562219410e87f51c82094c699873f1b3a022407b80a08433196c00487850f0219dc3448e69054235c476d8d6f098e1a3443288d5043209ec9f18edd043a3904129825104c1086633b8225043200ec74382671a651a26132826304c334cc22a8e86818700ac275866d11ba19b402d86c5005600243c28783041a3b6c0618edd0d121acc13086530d2a1a647718e410f1635bc703829f1cd2092c699886d0a0236723c5c2070cbe116c34688610fba1c0c3b48ee084c3016c0158edb01863b7435986c50cbe19b40048015285209ec1308d71089f35bc2638e5f0d19098600a942900b600ac06183df079a0ac42278ee504c21dc474342619cd200741ef83d504c209246998e4110da0b9498c444f80b600ac76d8e69002a50a41ef83cd05620f543dc878b1d0e113c46c478b80b61b1401585ab0efe16e48f694331b921574770853d0f122a02061c7850d26587202dc7850f021e2c83e86c511b612fc260805b1dd220446b9405b81861e2c36288db098222f446b881100b5235e3c580c30d8a236c26088d681871b1446d84bf098200ac27582a11aee583c06148db80561bee27586fa8deb1e141ef83d50f021bd4077869f05bd235e45e84fb0d0600246d2886f1b1a1a7c13282631a1a3644a0691371b56360c8148058917b243445e88d71c6209944368d1e91af094c126886d1a4522f66af824d1ab521be6d08d8d049a3622436c05d0ff9202625f8cce8f171b1427c802b09d6195477d84bf0df7002466746ef864639ba362c02b09d61e143bf878b1d5a19b437d802b1d521b14377878b1d5a19b40158ea909d61e143c1820d0d26194c4048d67098629c2404c78b1d5a19b43c187850d26243471c886f1ae239841258d2b0ffb046ca7746ef80561bbc75442a18f0a1dfc33982a10dc91e2e0158ea909f213ec75a8d95121a38e4129824d1a56398439fc03b11791bee36e8eb08ddf13ec6ca46c589f23ad2360d5551db51a4614f812727291a3601896088cab1e143bf9554818713ec6d2405b89f6353a025c4bf098237444088d52806704a40e3402b8d1a195401580330eb23a6c13385871a8d00ce019868d0e22195401580c300b61ddc00485b307aa099c12894a72c36012c68f405b87aa00242d98e9b294e586c025805a8d1b195401580c31d163bd42c38d370d1a586cb10468d8b0e34dc745819d1be9198e2d983d5294d00ce01580c300663bc43a98ef48067195433180331d2d198e32a802b0cc61d4c74d466384ce161c3a98d468067099c12882631a8639440198e768cab00ac3b686550ec23c2a32ac76d0056030c00487611dea3ae43418eb30b0e351c35688cb10c6585c9e58dd70a72512c2c38d47033237fa317c0090d59120632d87030d5a232c43188e52c2a) (ReplayFast.packedGroup 6 0x164b1440819a4634dc389824d1a3d01be9a9805b89f234fa02cc07307be0f841ea8e5d04ca565a026c4f91dd900ae27c8e74800b000ca20858f00060f34a208555284a0f6c2de86c30a1e123ca1d83571a3216ac27880b7076e115a001c0052746000c002868f0056053c12982651c6100be1258e44805700ac002868f00060134004820d00b23ab4722802f0cbe12fc103846f10c2093c745876d1de20204776806f0d16016a040c4630f0a1e0c3c0869d257e194a037cda109fe3bb202dcead0cbe116402d8eed0d661f74381961280b70b6437f4059800601641298e3880b301340158003001237a443188cb04a6099c71a901f0d025862025c2531c9100ae040805b1d620134002868f1dd2083402c8e490e2619dc77e806f27d61a946c9804b098235dc0208009053e088424983230af615e4a1883490055016602d80050d1e3ba412980028097013428784eb00963ac4150808080970014347804d0a1e13ac0258003005e013499b88631196196c001804d0a1e13ac004808104ce0a84747876100b20b3a040c081000a1a3c001820d1cda39c412986730e2638c2040c0050d1e000c026850f09d60994025c6551dd10016001804d0a1e13ac002804b1d8a020476482a1018d02060028ea500963b14026800300121e143c08de910c6099412988cb1cca38f410e8d411d99012e00180051d4a00bc026850f09d60024106866d00b63b2432f84bf08de219446a804b04f60202025c0051d4a013402d8ec9097e000c01780090cbe11bc430866d08b21e143c1820d28ba50a400a86530d32082c71e8ecf049e0d2c7414003809a143c275800507be0f3410680030cda1a3c7528d2f288e027c02d8ec9056212fc0258ecd10da03ea025c7850f06012a04fc003000a1a3c697944704f63a94336804d0a1e13ac004820d054235c47648d6b0cbe12fc346886511aa02063c2878327c63b34025c69314e2194a001c04d000a00240018ea51a5e3b1401d805b1d92012c0508d6b037621943fa809f000a016c76480612bf6020204fcd6b006212fc087851f00fa04846cc808903ea027a050c04b009a143c2758690810301340028ea500120282025c0051d8a39940258005001201347528ec500b63b2473280811ad6018407b8ecd0ffa03ee27f8d9881ef243437a40818cb62344380804b1d9a24346cc404b849a38f2001c04d0a1e13ac00185870caa34ea015c02b0095016e026850f09d61952001d62300b6118c02680090f0a1e0c1068d371a7e34ac32b869d08b212fc32986771a86020468480f7203e232c464886327a2448c27b846d00063444364862d01f6347c1268d23053e4e441a482511a4d03ee34e93eb00de0d7c249855f0af21ce46a340f79a6e1a143408d1f1a8e01bc83f88df1cb9020625f86570376219443188d511961ab431486850d9a347c140806f20fe348a02dc04d0012016c69b8d2b0cfe020469180f71a12028605081ba81ef013428784eb2c1e13fc6864081809a016c69584bf08b234dc33f86570dd21b0c231850f09d600241ef83d50efe0f6c2dc82eb01ee23446258d0919c6082417080411cba01a447988df15aa1db40a58d471a860d24240871518f1016e026850f09d6002401d805b0102202407d420985d61ba41ef83d505ca364c62582bd10dd03ee17580630dd20f7c1ea820901f60b946c9824d1c71082617586c307be0f341588d6709860a0460940fb823601f2040c08101f5028643180a081f7016c01d804d0dd2143c27583d50f020834389822501f60a7c73092c3097e33943768c4a81f700ec112827b0cae013400480fb1ace130c0bacd41119a4f8a07dc03b044a09ec33f8657009a002425f80c3a7c6234c050c8cb203d016e0268ead097e016a040c063285d016e026850f0df50136002804d01421b0c061817501023b1402d8d36810319b43478d2f288e206407d80811d9905d6061804d0142001400487850f0616ac3bf85b9041a05d47528ec508b2197c336820923da1db46e2855d1d9e13dc29e88610416194c54087890ee23b4a105c67d0d261a5434c8ecd1da238f43598703040e1f72104c005263e3a0c34c824f1c7905d600485b307aa4b74a5340c3818601340ba80050412161c697420980b6250469f4175818600140ba8ecd04ca094c73282d71c7905d6061804d014200240ba876d12823c1432b820904a63932104d3eb06be0e1478386810e061ab446493d10e72157c9d241758186250431040c3809a1aa406182090432397402680c30432082c104867f0142089c130886304ce028432b80090b660f5473f802f0d1a05d46b184b92c1e2cea130c67f0cae002470a42278142195c0048e151a56028432b800910c61a3468486351ae1086610582090cfe028432b80090432232c43182270eda4e8c1748d2b1a861a3427b8d0904c23442174c76d10c6028432b800904a638e4728868d09ee356c6dc8261853e57b2113cd2327464bea10cc0a10cae18ba105c2090cfe028432b800500123a947328d2f041621a4004868d1ad60a7ca1993911d9e0d2427b8dc48417099c7414209800a016c732812d010300ec374800907be16cc1ea95f71d0a020471e8d9905d2017c1618ae103b603445cf405b801216cc1ea805a818701340619623041209946954209809a030c33f80a10cae0024468820904ca)))) (q (q (ReplayFast.packedGroup 6 0x193c397876907f211441e79511060e18c21b3c49b094e3eb21afc70f1d8234bc2518ea4819f009c00e858d06be185406781af2bd64aac0c783cd2069033e06786ac86bf033c30f86030d59053e01380150b1e05aa067c64b0c7a1a0c067814f054b0d7c36e414f829e516c002876d010e0a94186414f8c9618f42128887298e1b7c3b68004819f1a0ca2d81ad08c6007400a84610046053c68986830cbe165c00e846508ce008c075897d154227f406789510dda369c30a836720b21454538414f884a221ca6380c5029e1dd4041861525561a5452e468387fa516c38e812b0c3e16cc81a83fd1e4e0074013801500464a8431e945b1ae2049c32286830d5e110c7b2471d87fa3c9c0d6801d002a008c97192e501e20f549558615010604d2389c01d002a01f47b247018b9e14bc0ab93828dff10b40eb46fb84ae090412c8f7e8deb079c4e946ef80060aaa36dd1212262092c7b446cda2fa091c8de46cb82420002364c6c9087a10e48f246c9a42610fc8dd46c583e6248210fc21f14591b068a09173049a44ba0ddc0e103751ac695e94e48cbf4f9c3c08027003a197c30086b1035e10d40eb80c707151ac61c286ad931a07744e445598f96187a174c2e9153113165b2855929f9115622a84c512c11aae0f889388cbf197c9f346a594fa26349ef81551ff518c600e801500fe254452e86310a3a29c2350c00305591a5635595f88d233c9c3b9891885430c04150468f8fa640d2346c3fd0899197e3178a90819f033c4a8462f804e007432f8609086a1a243e6862e8d17038409f46898402291a33fc3ab0a55197e32f82012b75197e3e6865f08520b9c013801d031619fc3c086888d07192c013864f00461a0a344c64b004e193c01195bd0d0706b41fe92e51e4e114418383b70d0309e49e9467f88521d141da8395078e1f3432586450e8a4c6c1da954b26ba0e5a32fc1e903fe249a237c46f0195196e51e84831459195e71580ca8c63118c23086311f96125c32ac49f1f5d18d63b7875d181918c62318461244a052c927462f8716075a316c87d117118ae2418502805b10d4173402b805a00aa314c7290fa62d92312c6e12b4116be55494710b5d120609f8481019515762ae95a91f41188e6d194228c43413490784fb240d16be37094b68b0f1da43b68fa08393102c0e4451f87f2147a2bcc5e729f11576ad6849f094a47d22aac46508c21b6c05b92d08a570fc49588d2c8a3f0c641d8835689ef0c641d88423072113ae2f785132a15130653581f512f112ee10e84c1182a12ec4c344c588aa07cc4d544c1843a07d40f881f31296305452044bf884e535a25dc20112dd00ce2318ed308c23af41e6801d002a1254b008ee5006601fa243c42f22c5120607086f888e34c94309446f8eae3702236c1f31305115e4ad81f7133111560f381dd12dd089e2ed877f08ca119c113444f83ca07f44d543e1932607dc5264385835a177404f437fa4ea499427d906086cf192c31e814f06bf4a1c36f4227835e089a1a5c95b14a2119423388bf03d6170430189d2819f272406789fc85d329c436389ea85c3007400a808285b3109ca2a42d7a3ae44d41419006854310949a64261887a10fc8db42278c06170210fca3308d628e210ed5bd1385086652387bf1541082e32586450c7a193c3584209ab3e4c520ddc431251d05d62ee898c829f1764a90414b894a4d8207dc43103ad03de182928a818f186c30b92aa81870fe422940a18a2629c204fc7810c024aaa040cf7d22fd01be1bf940480b718dc6a84059ab565692026c3fd1a15012e1578c0a805b0964016402f891e02dc68c402d805609748dd402ba41a09548ef40098d6a551436e40058bb65732001c003284a0f341ed8f0f000a000cafe867d284a00241a5802b00963b8432c86ad00960014001942506963b8401595fd005e1a8c77186590e0619e419188cb11ca1c7429c8f01268e00b469982651cd1012e01580032bfa00bc3c284610f0619e49a99425069619f4191804900122fc43b994410a72012c77d8f091e0a195c3c486ad26ca1892025c003091e12e40248bf1005657f401786a30cfa346413d800900960b3c32b80c2809700240019425069601245f88773091e12e40158d1904f61e0410f8f0d1e0619640ba402b800657f40178699005500be00280031a3200bca21804b0eea3b5a025c005000634640179443103500be001942506960bac3ba802b005e1dcc24784b90096507400195fd0cfa346413d80091a9614ac6a187890cae1ab446686228097000c3ba802b0ed6012c001942506961dcc004804d0efe3964728878919ad01363ba8253005500be35080028057000c33c81a71b9a161c0cf8d36800b000c68c80490a1e001424786a10106021402e80b7026500160028003005600bc02680590d1e18c43b58ee880b3000cafe8ec91d8a1dac34c8e65049638f2026c02f000600ac002804d1d921dac063404d8a1e000c350820d000619e438986a900b200be001802b000a19e41068d3b1a5e1dac34780808057143c00186a100b61e1400184610f0619e401793532bfa1a6401582650099016e3c2800308c21e0c33c806f005f000cafe809f005e39b4349802a805f000cafe809f00b60284349802e8143092c050405b9a6e1a4c02d405980b25092050c4f91c99027e3548003284a) (q (ReplayFast.packedGroup 6 0x1bb467b444f90ce31121f0c461089e3b4c1f080031c5a16cc1ea8259048e097c73d8e591a9638640428061025a020c772928f13c6126ca53444f800638b422b8ef7048e113a230cef708af1dd41f0444fa74639621f0ce9d000638b41f0825b1a950f8674e80031c5a0f8412a8e7a87c30f840968e9d000638b41ef85bd079a16ac1ed844f25d6090c6ec83531cb20cb4a08806113e235fc9cf8f03056613cc5f78ebc88ab00e495743e180064bac22a8e9d000638b422b941113e20f8222ace9d000638b422a84578486396222acee507aa0f6ca0184551dee126c2508ed31d7a4fdc4f044559e123b9481884ff1b59113e0018e2d08aa3a7412d8243089d11560018e2d08aa39ec22b8d4b04be1dd477b4457a7d2018ca0e805d1da63b9427d8dac88ab000c71682570482113e6a5940b1cb10f867818ee5000638b41ef85bd079a16ac2788d7f0566130c1418c08870b0514956834b878a0712113c4292a3d08761eb83c906a508669d3823c8417005405387f6840b0054056933083ef41ac79e81931ea505d67ce8fa109363e7a063c0150ce6223a04fc011273100d628b8cce806707a40fa8b20804f081433280350fc9008e23591f4803b225443d40158046007400a8a910c5e086200ac01d0f72031c0118463004e005423088bf006605d430c86150c9e027c95583db079a000c2c78a5d0d2a1da43ba835502de07140fb84570d8a1ef41f041f7818e008c45f81750c32185495583cd002a009c2c784630c9e118452e86950ed20f6c001877506aa05bc0e286ab12dd05d6063802302ea07dc49c81e5135507de011817508aa177400e87b9019e031c1c2834b00661ef42604175803a1ee406780c7004622fc30192ab02ea07cc3554033804600743dc8027002a089c22a94fd098a10140b7401d84162a440fb85dd035a031c011801d002a087449c81e7124e180c955807f006624f210ec20b152207dc2ee81ad004607f422786032556082c54881f70bba031c011801d002a01fc5168033843a187401941f7804611b40fb81fd12dd07de063802303ee1aaa236c0c700461b1449c435f921629e2174c26f06060b9204fc65f013e0f4c3da421f886251ea063c0c71522082e100820a829f181c0dd40c7843e031c0f98174818f12ec0a7821f05d2197c06386570c0609b40d7858d08c64aac23683d52652120c6e28ecd06be35ac0db89990dda259225dc0c70c0606bc174858f004e00542ee88c725560f54994835f823e046c10e421f818e089c30181af0b1e008c325863d004e00542308a4d06be1774a4088c72556276c05a8a33043e1b943638eb086bf163c0118a390c0606bc2c68463029e25bc0aa835f043e1764955865b1b890d7e011846308c2196c84e40c78046115401180c70b1a28f44d58179004e00740c5858f0c9618f400a84610bba520446389db016a28cc10f835f0dca43dc3638a4c818f0ba42c780230c9618f4013801508c211540d685dd2902231c05a835f0dca130425d81e7137226cc4ce846b0d8e3ac4063924a8977163c01184550bba009c00a88c7016a0d7c2608385097513060f389ce89771ef437a44678c021eba1afc0271a3a0d7caae42e980460ba43448a9086bf192c31e862485d3008c325863d004e00542c78a2d058a07cc0d7826d0c06089c4ba817513e6520446392ab13ba02d41ea82ef08ce1b94994960d1ce10876231846106bd082e0118a46819f16ac2d9861e814310bc3da4023819e2a443178023019e2a442f780a080470ba401180cf0cbe134c0708785043902862e582e90046033c54884610f0a12ec3dc820b121e245447f88990c26143c260898d0aaa50b4a3980a08f0b008c17483070c9618f405994c128e257c436e9423034e0aba2e5c2e90046033c54885c30b9634744c647838c121b323bcc5a71bd91dae3e981708eaf1f4cab9473f8d8634f22f0c4230bc11cde1d893148e3b412cab591f08e27109418092c28e1f02cc15544c19522144c26046cd8f924b9a356c7bb2969008e011898d019e07d454846a58fa62f9a2f0c3b1222d0ba606782e91521008e2f094c10046033c29446a18b3a091412f91ac8d0734c41f1464f803a005403f4645a2a2191412a82590482462a322c6cd048650aa318c4290f61178601180cf0a45008e0678a9100460ba60ff89508047008c0678a91298207d44c6420b83ea266453c8964814307d44c940238c7a00540508023044a08f2011c64b0c7a1b8405080150046082c17494b7019217848098a7113d6026c4c645e185d2082c325863d0dc253ac2f08015004652dc06480a113d60a0c35242e98fa6082e318864b0c7a1b8405080cf05d2082c935877304ba483a105c64b0c7a1b841058a908c631dbc325863d0dc202840678a910c62082e17492790c5e082a318c64b0c7a1b843b495d08143033c0508a9088cf294c4ee86c714c1119612f8d3e819f1f5c06742e187be1a82067c0cf0b1a1774013801d05c20ed40c795eb0d590b8606782e10c8a18f4013801d002a008c0438465084e11441fd822508ce09b495086af1ec9119e4be84270c8a18f400e802326d20b54357871288cb191431e86af0b1a009c00e818b08ca033c04386190bb2197c2cb86450c9e1ddc3a695d708460f1c1c8823b060a18c2232c0cf010e17740a786190bb2176c2eb863d002a) (ReplayFast.packedGroup 6 0x32ac3de8cad0b1a163c3008ca3193e1e8c0f38c9b17721b1caee89d510da318a011c7b929020564647840b259a52dc5b284c5155213a402d8c9f19361db4394858d18c6328c64a848b0756120c011415986f22ee417f87d705460de45dc83fd03ca07a457b8ca502b2054479385dd195a187c61b881b0bfe328c0c686ed02f2447217fc1e919490a8e39f82ff194a10143dc873f16ca17a41fe82ff194a07141a1814d28b6025c38894b70d861dfc0d68c630676114422983e305460e74175826917fa0fb4145821729790cee3dc873f16ca0cec3b68086867710943dc873f296e0bfc652945b0552110c39f87b91a6a0c3439f87b905fe329469a945b16ca52dca60812700b61da411c8f6485ff1ee439f8b650e2252dc36185e907fa53f4966814d012e21a457b8f2728e230dc5fe82ff045e318c1f682172a12208441c833b073a021c0958611047921a61bc81ed177105b60b687b28e7f0de45dc873f03ca2bda39fccab07fa530464d873f085232b445e87bb194a5204a2b81510b1e2ff4371803f193e325423c86c70a2211ac91a473f8f720ff47938c372982326c65583791772114c1838bfd0dc61b1c39f8ca502b2515c65680ef023a1bb406a90608e7f0de40f48bb886f30ff451284270f2632944478af72982326c289873f0f724f6c2298c1511822ff4a9192cd06f204ac63182212b851cfe4478af72982326c5128793194a21bc64f842707fa21a445a887911fe232c65592cd0fa6025c39f94b69197289469694b518c62ff468e80b3260a169c0e0928f03ae232606c8014918332ac3dd8cad097e4df23c9c3fd0bba515c3c981c4917b53f40e28cab0bba1eec652488f87fa289444781ff194a1774af594570fee0712447c97d03fe3292437c42707fa289445f8603194a22f44478a2507fa109c45f8609195a180c652886f10d222d447f94c12af2326c5fe94b50fa632aa447ca2507fa109c45f8609195a180c652886f10d222cc4858a79186e3c9c45e486f8f721eec8248caa90d3109c1fe8a25111e327c45f85eb10d221ba45fd28f261618f2447c88f1936530445ec1ff15ed223e2f785c5293d21be30981ff15ee53042898c9a90db100c2ee94571aba1fdc09f486b803e00643914793abd61fdc4be432b86561e4a434c5c92ada32aa063c26f05be4ad406382aa90cf120c2b248658c021f3c21487b290c7180c994801503ad218636195c690a718042ed87b302da1ed2153c3831ba50a6614c82a707c5206e30080ee86cb0d941b091849013438c1b190d28ffb1e642d385ad0f664adc27e47f7811600fc00a47f5a51e1f9e1e281c68fcb0fe448c47dd8812361c36b92df0da6118a0b6c69b25be1ad40b647a78e8a1e9a3d8c06926011e963c0843525591e8e2ec85210c3d1cee1ff873a8f1b010c274847f0cea1e723c5c6b7011e12da00ac0152521013600a804c8f0b005472b4733802a5652391c0152b051bd600a8eaa8dd7005471446c5802a55ea355c0151cb51a5600a94148ccb00543914663802a367a32fc0151c35196e00a8c6c8ca70054721464f802a383a31ec0151a1513f600a84fc8b7b00544474555802a54322a8c01525d912ee00a9498891300548664465802a4d8a0b6c01502d9118e00a865280530054014404b88c61554025863c87c3155c9df439b913613c423c43318eca0cc2025c5550d52118c1f08e5d07c20e6c33285b307aa529c03085b307aa08ec1cc808527ee00dc37583df079a000c15585bd0b561dfc276855108c2012a1f0c39b0cca118c1ea83db07c20184327916709750f862318489073619941f085550eca000c1ed83cd06a60cc4614878118ea198c035907f0dda1192244d40b08c6155400184891c1a099c68d448984ba097c693439b8cca118c2aa93a30d520e6c244865f093e196a32fc0031a360974693448987aa0f6c030864f27ee5074244439b873601841f0855527461aa432f861d27fa122232fc3cd08c60f54226865e87370f84231855527461dfc3c0839b0c3a1ccc3ec466587c215549d1820f0d520f7c2de83cd0efe1e041ed85b90cca0b54355806128224fa404a86c50d2a122425d46c5802a4fdc01e93b68d5719941f0855527460b542d983cd07aa1dfc3c0869507362cea34ac61d0fb21a44294466588c6155435486651cb91a2629785cf270519961ea8463079a11341ed83e10aaa4e8c35483df0b661dfc3c080610cca0b943bf87810fb218740418085007a038424482c48ccb1d6434f890d1dd64a3c1ca8399013e16343ec465f87c21dfc3c087d88cbb00f423c465b80063a0c12e8e168c9f4ef41ca82368c970d7c47e463d8006192c31e8e0c8c97000c12e82511c0918f612e82471c6918be6438bf50d8e31e22aac5550ede0f82312c03900be05040c7858902dd0cc600186251c1a389c1988db48c4b375419783331b7d172e33386de88c3000c2308e091abe0a0c738455588c615540018e1d1d160954736455588c63a2c32e84630b660f542aa85cb22ce5024a0e93a3007a122459d45cb8006387474582431c8915562318df503363a2a269d32d1592130e0ee8ab6806700cc5cc8b408983000c12c824d1c0912ee2d983d51675119600184651c491226aff848888db09641208e4488c3000c23684611c4111b613f827d1aed118e3b983e088c30a046ab445798a6))) (q (ReplayFast.packedGroup 6 0xd5410787630c890d9649083651012435a1b2c36b06ca45f2490d1c306ca438a48dc20f041a4504aef91c4898311b421384c11389239e176822d042e447a46fc6ed01aa4a32260c1eb0c9a191c31f865103d238ea15dc6e90e3a0af415d904088db237c1e684530982237c3b8846c8983237c1e6844c88db083c106846d1cda38241238e3088db083c10684c108da3872471c8f313cd237e47189e711be239c108821307c60edc10681ad1236006c0d78025076a0624490827f1b66064c6ed49219b76064c6f1491b802600940b448df889a0ff4043864d0c8e18fc32887d711bd23ce54a86c714d923ae07082de91cf03a495b88e387fa0fe40f5864d0c8e18fc32888df9c7607d44c446c1841e083436048dda29246fc13e900e8db71b6c7c4824522f9236e108821307f6564cac683e291b3109c1ff92b691af1934323863f0ca238ea46ac6470c7e1aba465c8cb040207d44b548cb930a07cc51f41eb8026006c041858f002600940b7858d03d61dd43ae88cb06c341ac0fb819b03423cda0f5c01b0c8e07ac31f858f002600940b7847d0b1a124c107820d11aa063caf582c500f63d943b0886511ae0d844ff8a172736282a46bca1f15064e6c53b48d583d6083c10688d3876a3d92468c94d03ca2712466d59311d60aaa465c20f00360094109818b295a063a0f5c88f03d6193400980250ca2008446081ad0bba290c0f3858f0b1a05bc29b81c5079a232c4a989cb0af22332465c5dd002600942c7816f038a101c2c689e7142225342ee81c5079a19440128537035a19340108579119623363019466919726d44d789bb0d8e2752460c98903e6290a45ec3cd0389223e0fe8a4290df075c21880ea86e3193432387b306e21eba1b1ca4306c62a52436c64d0c7e4a1c20386dd2b2521a63e5802c8e5b1cd418e437188661be21b1c7bd153907ae2c7858d03d60d8c396801b0c8e124c31f801308fa1944012853702de176c3bf886900e65574436833106e2370c3a448698e5a18fc009847d004a05bcaae886910db05540ab896690d3006c3238493002621a40418f408e931934010874890d3006c009886901063cfa434c01b0c8e124c009846b10d21484041833090d3120c53347498c2a528a396c0252aba25c416281f30d1228aa1b1c58f004a55741b1893b03e225c21b8c49f093242840d28775211d0d8e012858f2aba004c00d807f03d6191c2c684930c7e11f40b78361126207c44b3436180f6055c1d68f411e7e3cf424b87751e890cc619883612152128c84e43618932127484f43319e823cfc24a8f4283d7163c32880250b1a14dc3e885db0efe07ac4da81af0c061a242e08a35066207f44a143318c9a008429684b683d7295453b8a070036191c2498013004a05bc0e58179031655744bd8153090641ba0efc1df03c207ac48e41df92d6077c49a432d87220cc44b3832d03e62802196c3910662259c1b08025002605a4196821104260d8c1b883e286c736fc0aa8a0703ea163c507433193120cc41b0802500260e440b4832d0c7e084410981531b7e0f8c0fa81f103e60d8c2138a3f126a14b42c7847f145e28d4847846b14550d8e009801b004a062404181f686630d840128013072205a4196821104260cc41f1836303e607d40ee8a430fae109c4df436386c61cb44ca436388520d8a396c7b9062e1cb44bd948d131e1f4c3e88ea08e5b1ee4ae5858b12fd0d8e21a87cb16510d860128391065a006c1b08189031e1cb421392b706c60e8c4b381550b16281a1b1c025002605a41078db906c615f46eb472d87460e945004361804a004c1c88169065a083c108821303420d841f183a112ce0e945008371884e07744cf43619b720d846d8432d802600940d781ad072205a4396832d133e07744b3432d804a006c0d783710312083c106832d1c66382c6f38dbd06d60ccc74c87531d290cb6107820d0e920cb46ed83611c051d266db83611b5d1cb60d78371035a268c0ee896886e30f4c0d783708723004c0128213041a0d541a9872d02d50dc6107801b004a084c1c8874907250c7618b8370822310ac13782e5035a101c1f1831d063e031c05480b9005103e628b8b0681eb03d407c81111e5e04247f94821abe62b6240dc81b1eb243a40d190709037206c7a1819d2125206e0cb81951f3d1cfe2898b148de70b94a9286528d13109c301930b2bd625f40d7877f07fe344c3ea95c908a20a5434145598ef6173c427452d8c061e8a274c43126510566241850a8047008c65281590402323a238c47114f1110e21880e103a50de63a086f32b890cee21888628047008c57b815903fa323a17fc6010ab10a8e17793408047008c15185791552053420584031956318c2c6858f19461a2464f42a399360a8c64a82ff0b1e327a17fc02329022ff465594b51206225436385d30bba11ac2c68ca313aa14bc6318541029a3572151c7d1054617740ac8c8f0c3e180c0f38bb88547008ca4085dd02b2323c0d6850f0a42187430a8c950096326c25882ff195a1df42fc82a319564b34a5b84c5012e1b0c274878b193e17042e6846b0a5a3aeca1342a399362ff4a5a88fd1216079c53c82a317710bfe29080230096185430e85dd02b2323c0f38bb9086a04fc60680cb2bba4c2c06c92e90afa3282151c26d186d008e3dc948117fa05646478a250046) (q (ReplayFast.packedGroup 6 0x840f587690eea1c8a222c1e713390dc62018aa886a311141b8835111990dc6222888f0ece0c144fc864d0c8e1be41b88993132a1bb43188a9c888b223c3b383070c7e193437b86df13ce0c144fc86470df20dc4106812d0242049c4798965088a25c427f9285050645ea222c88f024e04b43b383070c7e193437b86df08921114466894d0b7e03a427888e292e34194141903c919b223c3b3830513f2193432386f9041e112c224844511b64adc54e86ed11992596447812702421d9c1b889651ff2353c6a68449088a4ada4b2c64d0c8e223c3b383050df227e418389e70c7e1bdc36f812d0242049c479837101aa13fc4e2901b1af635e42138449256d23ce107820d047a23cc1418ff3202a0b0c80148f3a4ea468416190568def1bdc3b3ca43111e1934323863f0026084400d8651004223cc3c087671c762504a40830b0866263a3b3c8f31486223c30581ef0ece27144b2898491e7290c4c68767131a2a34aa88a43111e259418588f312e126365219551111e2504a40830b11e6079c4e2471388161c4a4c2c88f12f71a2c185496592b62612479c20f042203846be437186e2191c31f820f0036084c10687490902235c0f589870d5e0fe41a993e91ec9202621b8749901225941b1437189020dc21c8c3d30b6a1ed21b8c7b9111e1934323801b041a00841b88305060e1be42cb92e70196279c2da860501e2236c1fc8447072204b44bd8000872318fc32686df041e083447943718f72009432889530c020dc43a1858f0a6e26343c0888f0c320e440d68748931b180430f85dd0721202632686470c7e19444048e3a91af263446b49538c9a191c31f865112a638ea4c2c211041a02cc4c242b5856a07024cfc13f0fb126764d381e9147d0d46107820d06a21dc44eb48f391e644a24ccd29f232645341228faa932b083410789898eba1672479c9e7151a23cc4e281ef03c6290ca6089889327083c10691b522f609147f446a187ea52d4363911a8b3b1a842ce912f04a645ca4a9c9531485263654a87bb153925362d585ad256d23462e48caf1a59223e4a6888f129a07fc546898d11a1263e36281ea931b1f5c25f81ea92df10cc4b74987876e07aa466c8cd1d26090c7264985880e0aca4c1c7d1205925fe10d86f487130e341c483e28a675674aae40e780ca14cc07349798cf2069a4bac03d281114ce07581d10a6525ae006930092bb023c26c92e892af102cacc494b83aa074c2d387e692930044006818e927b00eca04493b87f63c9a015c02b047919961d9866487230e440f5429980060a623d2c6090f4900d62898034897f0fe425f491d835e3b7a0a5c4a1029523ae1d195ca90d70044435473788461cda0e7c5fd039d1e9e0118b628f171f2c3d344dd89ba1e2a170c3cd05c123360018e2487e7000c6ee432587e60c92464d30b19410ef63bf8ec284570ef411543698efa0da2460cddf1df11996215866490ab17d442a486da1963582399c4030e650fde1fb953e90af17cc7394853883e215a3cecd6d27590d1600183448d9b0e748a3416d8f9205b436647138f8a4122260c4290f9a0b9a196d3b3119204fa17bc7c710a5077e17589e7065a0bdc4f382eb10da23343ce81df0e2627e20efc8c103be1304aa948cd85d621b41fd840111822334175886d03d625d44a4893503f62472466c86d11d607ac71b48c1928227ba17bc9e704220834175893b05ee1c3c460432d8812252c19642f792760bdc52141df83be25044d3432d8422084c19688cc92770fec17595930d8603a446d86f70f3a21b454a89891b2e23f448582f514f2255a15dc2eb0576419c15c91b491b70844109878108520f8a17bc2f7129923363bf95588e27083c38988db0f025542465c43307c51c3e203870e8f3b193431f8211041a23323b3ca8d03f626222d7c93d03e62572196c3c50dee0cb42d788ca8d83083c3608767230e091c8f54767848209648d6432d878a24ec326863f065a25ac2f4947115521b843b3879c92d71bdc465c965119525760f3895c927b366c4b542f394860bcc4fc432d8dee24ec3bf820f041a19143b18965127a38dc1e983c5065924f62f4947112791bde3e983ff0efe084410986f727f60f8a37bc93b2032193432384290dee108c4fc8a9d144a08b4240820f0dda46d2240c48111b325e452188d903d227124bdc2171421120632686470c7e194424089651c75120621b87b9101224ec240897183de2712240c64d0c8e12022d7c93b0c9a18fc2d7493b929a25c44b280f312750ce61cf8317067125c64b88a4292f3259446b4975aa7603cc101923292e3259446c88d703da271246dc4250602236a404c809148525be30087b492d314dca3349678a924c224b2c40503d523660d7877f11b125863b98f6492b7193431f9471250e1b724a9c7c1152925462ff837087231f2c30089512aee0e424a8c013004a08342c7816b12a10e461c88013004a084c106858f0eda35a21adc35b0eda0d4a4a8c7610ea60d624a5d58d2b25250e30181d6928307cc4c4493d8c9a18fc205879d15521b8249dc1fd0402252249cc317291913060d784c0926305cc2b248eb841e084421888ea924f17c43d549218ec23032404c7bf153913063c08435256d07262f481c8865b084410983e3085a0cb4512446d89820edc043846d078a1304109820d076e) (ReplayFast.packedGroup 6 0x116422f845b13262654a0c83fd029a40d42a08891113a26342b181ab0e6a26924cac95f130f06ac4c3499392da1df422c845f08ba06a44ce49478bfa16344de85190a22251c53494c103ba26022d2c5a50bba17644c985db0bfa26542f9851114ea29cc432877b0e62197a4cac58d0a2229a22d2c5dd0bb2264c2fc877d0bfa25b42c6845908be11742d288950a8226540b995eb134626040bc895e934725b422f845908ba1df44cec5a5112a05542a0499592da16344b281551301264e0d4851112ed261637487311309263e0b980cd154d263622f845d0efa17d4453498782f21fda4c2c45f08b611742f985032a32158a32fc45f08b6197a4b8c6150bba5064a2d81ad0f02165c4ae855292db163c53d49658efa17d43fb46e58dca2a5a00ec5cd099600742a0495b94e653044aa46df8bf61b7a4a9c4df1dde1e524a8c4b302cd253604b84ca8bfb17f452249418bfa1f5c52247f788be116c3fb4935a9fe1f1ca7d492381b207ac2bc479d8a32253a2fec5fd0f3923663e5852c8bfb23642c78a7b0bfa079c4e345fd924616342fe878511b61ee43b98935150e29a42e78aa911c6100c50649358c0617742fe845908b6157c53780b50af22aa437387f5078a120406e804700724c048fa81a51f59248e2fe852114dd246e3e88170895321d4254447b89164c0431b800d08f523ce20388050152071405c833a91c7116422f8d2d0e2a4d2a2fec8e30bfa2a7a32fc65f2879238e46c87cb0bba18043c0858d097253340f389c70cae10d4439d3b51192377c97444a988b2116c03c84a88bfb16342fe479d83fa253a2fec58f14f617f446c88db03fa1e7c25c845910e61e143dc8a5b150a2a5c4a7870104da144450980ef13f61e74376923690e717f42c788d911b617742e686030efa12e422c845f08b61174287861d10e621ec26580972536515c0a687e1078a15040eb889125ba48c474f87bd114e17d4543487388b2117c22d8873112a15040a68157033e35742548a0491b71774301858f0efe4b34a7e95230fa210140b794b709ba0e1246cc1f3131517f62c788d90bfa079c0f9895e8bfb17343be845f08ba236c4488897113a21d447181ab0bfa229a471c2c508b2117c22d89bd0bea15940cc85110951236e2ee85cd08b2117c2a0814d1aba079c0ab89a091b3079c4db48d7a86a150246ac06300fd22fe3e580ca915325ac23c486388660bda404c5dd080e201425d81c48fef197c44f85648fbb241443e84d08f27224c2a0478f93a2118c4cb47858c06177430f4767913a22423a4c7ed0a051d0e45484ca8e6717dc0d5845f08ba1564399456d88be116c39a856c8e67227c33246e5a96a27a236fc45b08ba1414068894e8d8328c449b950112d91aae22c80050e2215140a6882713151a562fb81e7112606ac22c845f0cbe1dec53f8a4b0a8207740a688271321199622f845b02f215922cac7110009151eab689448a8b15142ca854681a7034c0688ba4852f0a5c1a246638e221e3a32fc45d08be213a32dc06911f1194e102902101291946301836503ad137e26f90ca870b06b41c285c08c9b1b0c3dc94b6802710a41ff85e50025191e4a483988c7f101c0e3463d862e52c22d7d4712a02016ca5b45558f96119a2a8c55102a6055c5ba455196a2055463844fd823620ca0b6c66f0d6e059a009c01302d90cb6009832c8977004c3fb448980261f7219dc01306751206009886285ef004c17b411180260442236c013117d118e0098792840b004c102420b8026082a00ac01300290136009804c8893004c3c2444580261cca1dec0130d550d96009869486c7004c33243538026198a1a8c0130cbd0d1e009865a85e7004c329421380260ef2108c0130c79083e00984fc841b004c2aa41eb802615420efc01309750626009848882cf004c23140298052004e0098773089100962d381d68027009400988f305f2077a009c4810025009646c80128043095c7c3401b84963dda009c01b06a2004c23683fb2b261b0c07488db11ae004c4c38351010e004a00dc351002611b413d81df11e5004e5218167004a0be40ef895303d6250440480130422006c010878108661b120b3c2f3004b1124012816706a6254c3a1895082cf11241a88363042500961b280251376079c51d4025804a194422281eb03120d94224834d07660d4c319820f1282059c29b85dd035a0d1c323801b09260d44326863f0026084410680210ece2aa43878d550dca238c1a886470ca239c486f91d70b821584300874d059d083e00d83510c9a18fc1078013041a29244d38a1902fa432486990e1048a1e247a890df00fa16bc4ad86de888b0d94222444986a2083c10688d50c890d961a883651236254c0c4836506a2083c1068645002600942c7844902d50d961b28353276a0d8a1b2c02500360e2c3a4835386a2084e3ba86c0831323cc4a9836511e6006c01281eb04260ecc0c4838b0e91084e0f588f306a2083c109820d0c8a0d4c1ac83c50ea248743a4436586ca0834107835127e6004c00d808286cb23cc1a8820f041a1dd43b4875d06b20e5c1b281eb1432289c3e08a2291e70d443608775123523363a18dc0911f107c94c4767a70a24d40f38922888b11144ce46f7916216fe2df91a7048a3f5a2dfc25f048e3e0227fc8590dda0da2222c201088a26fa224c0130036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75a2e2c0a3041900760268a9f0b8a00741008a8e8ba352d41778e4a8a6b14d40c0815d2825171654284c11489132e289845908ba184ca8588b5125221e420394f3099516962a3894a8adb14fc9a48d2089a3116422e86c709a221f448294b50d5a1f04527454781ba0364014450d88620bcc0e945058b9e238a254c45908be11742e288d688b70a5421685e303a64a3c0bf85b1040a194c34a429581ba0eea026c98b06e617b428285d102f205ec026820102e628dc4d48a1b276a10b452781d3052a116c52581ff126e55e406e80d90cbe27640f58a310952542a22dc40b29fa0844034805d08b50a5630787bb149501361fe817902e601340e285e30b2626da026c17302f20a542f6845908ba18b42b694c1009a26dc4d885e30b8e4b4c04b850d0b4a184a026c17302f218b42b683fd02f6109ca0b81d70a8e169c02692d314421b0608e8af88c5b0ff40b2803f136e071c21380248adb05cc0bc817b0ada505c4e345a58c5a132a2b6c547009a07fc4a2454782e60064034806700ba116c0b784f71441116e0cc845908b6155c7d642958f72271c21392e303a64ed40eb85a70b665064969803f023a050c0ff89550f7625620a1d2e3084e0ff40d694b72ae60a5418683e302860bca282c3730bda174422f845b0aca227c0f4898b0a8e1ee428289c7084e4f6c971839d05d615b45b294b72ae61c7ca7e92cd0e221b0c0a68097098a2824a5489e48adb262c3dc81e9138e1b0454f87bb14fe16946b6856d14291b063dc84c88a0b151c1b9898b03d2116c22f85ed0aca228c3f6889f10f21412307c7b9098914163dc81ff0402183c30889a90d82292c3dd8a4f1b161412360c45908ba4b344a686c08a8f17441b9898b03d2116c22f85ed0aca1fac45b8911113e23fc43c81ff04021b9452286df2982151a36fc45b08be17b42b287eb12221e3c53289b1127e4b34a7e80a303d6034406e83bb0dbd1e3e96680970bd2116c22f85ed0aca227c43c845908ba171c43084d08dcb116422e86e5136e27344d489250bc61724a60957925a626c44cd80970e671b1c26846e58bda1b9451b8a4b126e35b42e495791406184c4ec83f10a1e52d43c88a310d862aa405a865f078a3a4494746e58bda1ccc30986e5128a53042898a648e67171c2e4895a8dcb156c30485e325a60ff49b6894f2af2530410280dd07761b9436fca750a762872355c65f027d004e30480128d2b07ac98e456d8bea106c39a817b0ada0e8c18b94908cbf0374491455b87fa109c236447f881617a43c681c9008e156c23f867112ad17f61b289628ba314e42af801d0b21165603195a32689164e2138025283115162e2845908be4b34af889cd029a1eec2a093c10c25143600e85131381141609f80cd08b611742f6850c899312fc9be44a98a36144c49b857914610dce00e8a8e82b708b41b940d1a76a4b34a7e84bb027d00762fe858d1282056c264801d1512260443284290a090076264815b0a8a17f44b6845b08ba12a44cb878f0bba516ca0c83fd012e053400e8a75155225640688179154d007622c845f08ba0072254c545095217f2282c761298d1326282896d0ba2116422f8793099114160aa896c89931414264858d0bfa056c54485970dd21514442845b08ba141c2fd80cd027e26f2282c4c90b1a17f40ad8a890eaa2a1c2cb86e9035215144b6845f08b611742ac88850a0513260ad84c90bee14140bc896d0ba206a42fe845908be116c2b287f7113e1dec4498aa30b2a14fa282c5f712da17442fe853908be116c3aa88650e62158c34a889e8993056c2a285fd099215142fe896d08b611744be898f2bd513264e884a98b2e2614432415b8bfa25b422c845f0efa164c2fa84a9035217444c688910992259432f85410a7e05cc39a814d02b61c44af589a50a3e2682264c1dd0953164c2fa877d1282141426484a9130e25cc2fe845d12be24c44be852d1146033448f87ed10ad12a626485d90a0a15142fe896d08b2117c23194192982053435589ad124a150425488968d5717f426485d928320534282859312da116422f81ab131a22442a044c98a0a164c2a285fd12da132435586df12ee118c39989b08dbf14142c985f50bfa25b422c845f0f3a06ac36f887710f6227444a89310bba52bca0c49318bfa117c22d895f126257aa36fc5450bfa116422e86de8f3b14142c985450bfa116422e898d10ee1b7e265809728b6262a355c5fd08b21174539899128b6118c04b89cd099606ac4c688768993164c2a285fd000a1c4468986c30bea25b422c845f08b6117429f8891112e22744c6887d0aca06ac26481732bd626c2332c26b106114164b685cd0b2617d42a285fd08b61174332889111061414066897d1316271c53794c10dbd19964b685cf0bfa1aac54b45a59322532451445938b1a2a122a2c5fd0fae25b42d285cf0ba217342fe85451322297c539945b016a14644aa45458b4a25b42e8898b0bfa0014388850f0b4a170c30f860312da17342c9858d08b250640a68545112222743ce8a690cca26c23ced5010f3a296a2d2c5fd0fae143c2c685a514ae251c53189950b1a295c2fa85dd132625ca4a3c58d0b4a295c28785fd0eaa21949f88a5f0e6217743bd8973035217cc32f45a58a1e17f42d293f1153e143c2d2861f0c06251c4cac77d0c3e180c2f585fd12da) (ReplayFast.packedGroup 6 0x14ca227c40302c607021bac6070efe52dc2f492cd2a4613741c28458832307a45e040f583fe03d44b28ff126ee2abc9668190845325941008afb16062c14ac48ad283934a3c1e8899d0fe906463058527061e26944e540f5955e55f44b2899f0816064407a4185a4a649b424b923681eb267c3e2818512ca07242c5860b0a4e0c3c07a85e908161f1401a878d159e03bc8f195b3089d072607780350c16149c4b2830f181e3e3c8e991e30ede113c24f91de830b181c0d787b9009600d4305852712ca0c3c47d81850fb2102c2f481c9045203d40ea8df70afe23b2114c99b11a90726077860b0a4e0c3c60790472302478c1618ae6830b0dd4466818510e101061148045008207220c8c5e92a4606440e3499b806e266a4cfc60b133d273629992cc93971b8c607882123c11ffea7487fe843b00ec01c821d2075271612f91408e5f1cbc3bb49c1938a08f23ffc7ff276227024e4c26504ae45ca339ce23017e19ca38ec2bb0e39271e2f7945e938b467c8c0824723bd044618082a1046604421a2c3450555270e33395408aef169c2bb49c18ffe3b6425449bfa6da25324deccd70f7633624ddc7bb19c526e631b93aa936f18ec4dac6430d5d1fa60d887e88ce70aac0d382b1856219cc15549b3862e054cab049b196021f0458d49ad935a1efc3e08d00935f07d45b749ad99961eec664486d88024a8a33ac4770cea21b24d5c415081e2ef24d4d441055d269e3e2802c85a70b4c559815315d926962898b0a91971e0413788ca93471aec04984b68dab1b6436a81668eb71d3c3ad83568683000c1a046559f96052c32a9224934302a44d0472f8c6e1cba4d0c0b9041926762d48094933700e40e4494d815225324cbc07f255e01740ea499587a24c2c23249938c0e10c494781d703020bca0f1c1e3156d0db6116836c844f522ca7a822692cb25944c5896512e126464b8898a931f2f8c4c6c7bb17c1262e0f48ac8930f07a455d498583d22b124c0c1e915791cfe305873e92e3182c9ba496d8bde144c4684965835e181ca8e895b080e4a1c4b2843104de4a3c0eb80e30d5a083405c9305038218fc02285ab05660f8c96293ee92cb256c20389650c5a109c0ff89710f7211444b6937d12ef2c744b9c7bb163525c64b884c1163925c616c80cd250e2b9c58585c5883e17124b6c607084e075c0c0930b035e4c142328e6b25a657c42d5833e92cb07fc1008b0092bf1ba44664939874624e2425c6ed109629e2010c021225d256e0ff895983ea2ada4abc019001a05ba0a1d5230bd250643bf87d32ada18a40a1955d0282505a4aac409209115162a282de929f1b5c107494d817200a24a5c94b198512263e286d70196253460643538f8a1b5c2448d8706a61d04ae2494d8e7a0d4a385c70b029214da4a5c7bf19ed251e8678910928b18ec990491f882a247a49fc45f25a90c8649f832092830a4414e83e2927f190c32486f91b8124de0428f6491e717744794923924607f458940278f7a33da00ec01d004d002e00e800a8fbf00743ef4931880e1e3a491c923126123d647a818a926710941fd826f27ba4aea498cb1303e22e1a496c15302aa31ea491c923162607945ee4929a2ee1f8494d492588061e3a491c85708c6330a48fc41118a9238e20b831c91af1f04661436f862e0dba42bc85719e51426284888914f1221e4438773257522de21392e3111f1dcc346487ba5aa22bc9b680ab06ca143243bc1f5170d215e0ff8b128fef1eec67b431f8f9a221a14cc4290f9a535a063d2b50556031c18f82988fbb1eec67a44c98f9a13223dad4e9046e01aca0b479d81aa214a3cbc82728b617740d687810c02165c43293f112ba25c4a6d85c0820b178408287368f1f1774a2b81c5007e1b96216865101164ca2356d4fd09764b32307c3fd258d171637685131e3515160a3806b031d14c63eb903482e310240b88477219619d43cb43738cea11da00ec01d03ea0dca282c547251d0e461ff87c90f31084e3c087b507220f1410985c10d6e4b7a268c4270c0e183c16c44cb86ca074a254c607041a076a22fc0ab017600a2196c43506590d7e30385310bc606b40ea928f0fea08341ea88ec809b0334135888e803b01344c5801d06e60d7c254445d880e518a22cc6070a8e07542e287f486bf2a1426887bb03d217c40ff8459124a181c21382d90ab6075c4a281810a0a24cc22e814d02c6117c179889106be24b222ec607084e4c2c2ad89450a0a24cc1a8893f0b92132a22cc5c908b21174a6085452be2025c05980ad0d591516a6085c908b211742a28097007e02cc356c0a3089226c44cd86c70fba1ab22a2c14d29821eec96985a70bc615144d88a65084e0b640a786e5261603641de4545a5a6178c2f8878f136e144c2a2478f8bc6169c0a687bb08ba547421382d9029e4c2c06680d9077a1b9451089f508361bb42898ff48dcb141422f89ed06be2242268c7bb03d22a143cf878f0a0a08040ff89a9140624dc30384030a6a2aa451884d1038e07042d481630dc913462e48097016613444ec478f8f1e080451b478f8b162a12254c04d150a00741b9898b0f1e2a5c31689c72ada06ac2f8877d14f618a4254815714251e3e1b9820114891b962a385a5251e08341e8809488bf116422f85cf0a811b7ea5b876512ad18b630382d9084e4b34a7e860f8976)) (q (ReplayFast.packedGroup 6 0x171c39f8613110e22cc4858a7915cd21e61fe8af88d1f0ffc3474861818e256a348c1ff156d188e1da92ba818f188c0638ccb006a20c4348893319ee17b42e38c250a2613ac3098d01116a17a49668879012e218469e4691937a0ff461284eb0d1e3402063c623006a17c434880c70046330c29d873511d605ec4888c6b0fd635b49528cbe818f1a44311853311a20a542f889931882038422180c702fe3014102950b259a3322348c623006a269c3484933884e02cc68e95f10b4e4c2c98781d68d2317c42e3802312660ff434889d8934f07a431189bd134e273c1fe89cd206a1f4c4f384eb18b9279e2f88992939b17c44e649a787fa269c2f88993174927662f8899318a5273e18280e112c926f61fe89ce8c47188c0fa8b8e8c4726f44f289af03ea188c2f685c70f4e24cea50853a8c4717b40d78993169a0c140dd84430b6624cc311954d171927364c98bea937b00d443b49b3aada1b8a4d5c305084e09bc4c649a7860a2be24b2c42d251e074c2d389649327171c2898470931b038497c8442930f13ac59f4965852a116c0bf8205118e04bc01c81c286eb548c9bd94fc806b00d40ff898716150ba63e9822e81fb07d40ff8ab0806b182c17480fd006a20844c387b906ea2aba410c7b9005a1c1201ac03505d2181c0dd88210c5a256a410c4c1006a0ba430381bb01fa1eae0ff897681fb20841748035130e259426089a71c5e1ba410081ff027e03f406687aa9043144c1748035132607fc0fa898712ca182c2938ab72a461b8c41092790fb20ff4a978fcd034a1dcc907498785d2181c0dd803485d30ba44c8498583fe2b22114c40b0bd24b34a9194fd209208a23dfcb010f7e2c724b9cb9b0d8e2f824b6d56d0e36273207ec0fd1605223e0f4896c85d308040f4888e818f10ac0d6840704de02cc18180c705d125b65e487bf17c5253e0a69496911f2f2401a8425060a279444792e4906307a45f1423783d22cca01ac035098208da3ffc1f503d22cb23d5c9ab11f9188e2758b428b8b105c3114237806a08dc3d585c503ea07a40ff8b4b17422b8c316857f0c0e54746268c2b13b2156c6188939188d1eae11b8ce48b8b08dc2e281ff1615192e0ff89848b8b171411b803503ea192c3dd8ce30c5a2df2325c1f50b8a00d416c80cd2a3a107c2f8823716fa1bb43d58913105a192c45b82eb05924e1c1168bf88c97109c183888f1829188e11694848b8b08dc152c1e917a508de11b8c5f046e0a94267c1ff15cd0aee0ff8986854b08dc01a81f503d22d345d286070c5a54742ad857f13b2317461b8c51127230ba11bc03510620ff40ff8237084e181c316930b03ae0b642ad8181054a1ee4308897725c64f6c4a784bf040a0484af893130af61dd432a89bc854b00d44188237054a18b40ff82bb12ca2c7c2758adc8577181c2ad862d0afe3404678896d19110a96a8e862d084e07fc1fe85c50f7218443dd8973129e32ac07787ff0dda08b48d1423783d22f8c0ff81e9006a20c41fe82370f722634a5b8b6529fa4b344c586c30e5240d40a6809728e22ec401194f1173508de0ff898b10620a9496680a3006a51c404b94fd0bd2107c3be81e907fa171c5cd826b0fa655b431495c7206a2ec44ab80ef01e21b0c11b802307da0c5c28982bb099d0a960ff898b03d20a9432589b2854b07a45f0803510620ff41838d1d016655e457c95f117b2008c49c8bb1260a0edc3118e5322aa3a24152864104720e9c116918908d62f3a418c8310069171616c80cd0b8920c60fa81ff156e07d44188b8f03ea07a459982d9019a109c1ff89e70fa61c6c4a7956f0b8a184411e8b43042e2d5a4f3c427060e1cea418c1ff03ea279416c80cd156e07d44f38b8f0be21714308883093cf30543dc85c5171d27960f489e183ea2cca418c41f0f762d1413582ed09621bb441849dd90fa34f24edcc5f13b31eec62e49d78d8e3402387c3d10e1d17862f080068e1f0ff4059870f28fa57c24e9c41f0efa4a724e8c3fb139f0c1c57c49cb963652d456c49c7a6f607024dfc6ed17c526ce5f094b5173526ae44188fa934b0e541e38450933f1a7c733499d879e46c24cdcb4d0dda2e3a4a7c453024a0b62339c4070ce523ee28989c691db101c4df40f98a3603e21a7c3ef13650d061a783408ffb1f144a74651885a1942379c41b0de51c164d687048827104c4d5429987f20a6227ec05d09f90d1695d826f084a0c04adf83fb06891cb63e287fc8de705ec396434788621bca07ac1ad068d00d601a80f491ab1f0467148d18a2632da45cc15518cd03d610080f48ba308340eb42a387d20a8a22cc3eb0ba108a6117959d02dd03d629989af08b2182ca8e82290f7203d445c87d886bf178c303835f015a1fd245cc57f2a3a181cabf88cd086a04fc9da86e92616033406c8181040a1a543c68c8b1972319449c8cb28f1b17bc4e387ed1172184a114c459135e00b40ff957f11aa08a4016878d0b1615fc2f888ed188630f44688c2691db17c423848d588b226b23c6c1ff2a3a2c146488ccd0afe26b463789390b1633022bfc6070a6a15fc05680a30a8e08340ea45a18ef61c541d1831702ae16822bfc6070a6a113c2d2820d0a8e072222cc4590a6707a45e444598efe181ca8e89af0bd24b34a91837501ea11641c284dd0dbd0dd6966840b0bd20dd4117904912ca) (q (ReplayFast.packedGroup 6 0x370235cc683018e1ae2341c0fd0c1b0a640e440fd8c1a031c07e864b840207fc57d40fd81fa0724264860d018e192a07ec0c701fa18360e480c7006a1c2434180d10f8a183435cc20103ea2d9a341c7090392031c35c868303211c2633181c90f02031c01a82a5086a1824244813f0402132438485e31192268c32b4489818e1222396c17b02f22ed235cc0c70ffd198e0e48781018e198c152820103fe04fc396840306323614370809115f6269c1d886b88e5b0724152866301a207fc1008609018e00d4305872d10ae2bac57d8b0d0e02156c584472d83920a9433180d10402031c01a845b28d61c2665a8cb918ca1c0465946e1a76a0a5409f817f040a113c2a346b9a9da113a0c8c2010321198e0e480c7040207d43ff946b16cd07260638ce5018e07241008cb686eb116c1ba84428393072406382a5084e1224a7e92cd2a4655b43ab86290e7625b49bd811d03a5171e3e984be8393031c1008cb7018e26ec2f880350392122466f8c9b0a7623ac0bd8735122231e43f58d6d254a33720e4c035018e0a9424481ff1376337c6718b0b0b92116c4de8295139e33746098c4b0e0229e463c890f07620c640e488ff0cc512260fa8b7c86f7031c5e942a5818e0a921a1c53b02f6264a1a0c9110fd64a92143c7b9097d09ce1a082750051031e10080c70f7200d43c68273050e0d0c193840b296e2d944a590490d861c44a7e92cd029a025c2e38cbf06ef14bc45985428687031c3c68273050e23443dc860b0e0a303439880cb0dd200d43fb8ee70c1210d43c081b50b8e33243d3817b03fe04fc9da930b136203344d180d9129213ac46480ff0bc651943628cbf1122144c6354287935e09ce3c681af018e1ee421382870efe0ffc13992e327b655cca5b8b6529fa4b34a91866f2c1a1b840e986b907c60dec1a14273806a031c14383770f1a183c3dc860d0196303434d860907fe1dfc21381af1dce1cb43fe8489279209cc74695d10e125342306cc150c1d0dde14383ff0f1a109c06387b9006a07d40ff8451170e0e741db83b5156e3c9c5c78b570f4e220c5a642878f1a031c01a87f103fe183426487b927b61f744bb84bf076a3054418802302f60a1c6808c8718ba1cd418b822d0dda0dda143c7bb18be32241438c248fe31e3406381f503fe1ee448e8b8d156e4ed43458c15097e3b9c0b98b4d16862d5c3d382878d8e0a1a3c6c0c70f72171c01a878d13ca223c20594b716ca1c4433788d703d255f4a7e8bc528e205345ca86e10d6a5414824931b17562f0c5d983ed254e0e8c18b87f091af031c3dc84290e3e51e44b6471f88521c7c341488f8f1a27942998429006a031c0f487b907fa11441da818d076e2f745f089911762008ca59817b0dc62e6c75786c7042e4342418c3fd1e4d1fde46b8cc48f1b20c406389e5111e031c01a87f70f1a171c3dc8b650e22102c0f486292ada2ec45ec92a71122210481a86f31771159e44f8566925b0fe481a47f78fee031a48ecb8f0f762e323fbc1e9131d1f763ee87f719f10db618b836c900710a43a29035076a200a47dc17b02f22eca391c2ed28ed0726201953310d61c8c1028547038e169c0e4469582f61cd4952428784d60c5c1f6821706da0bb4143884288b70a5422d80d904221a540f583c7015a08141b2948691c74b6495248b393ba225a441c3171a2d1a964ce86a48a271c5495340c78402031a17cc2f9173513ae20380b313b10b2630484351cc604fa114c0cd0591039e0bd88e2818f07fc06380e703ea08a428984eb01a22dba275c035018e039c114851309d617b409f80cd0b8e234430988b3110623ec374865689d730042758cc48a27247406385ed276a05cc09f80cd0c12171c289861311661f3416d80cb0e621ba4a32491d818e00d430781f50992261c5c4422981ce14cc0638299018e279448e87c90d0608a248ec0350f1a07a45cd85130bda07a4a858be08f1b07a45ee478382f605e455f468387fa10a40d687810f9252dca7e92cd203234a42d793c9053618c41f1837d28fd183e304843526164ed409f81af0f020ffc3c18d2901fe1a0a236c92d16a6055c5c040e781ce11b458080c7135e4c1420081e9016607041968bc888db039c0f480c7006a26bc203860f12462ba456084350c1203442368b030e022bf2307c0c70b8e00d4abc94710c1e271c09f80cd11a21d146e086e90f19183e5d58bc517861c045e540e7818e00d448e83fb08521e044e681ad0c1e2644304813f276a4c2c0c781471196039a4e6c1f5156e0c1c4e6491d818e279c48e84c91321279e06381e903ea2474a358aa4923b247406349d9a76a04fc4a4818903810db620b836c8e5b10043c087c50e522f9c36b86d30e5924863b98920938f02cc20393b52af225244e349cd87f64bda307c429060e183a4e5c3070d19269e1b293b4923b0fec18387cd2a95031e10080c68e7f17a43bf84030e7d194e07081bb052a110c2d385b102fe194c22248b58166101c982863f03820a542d5815d08cb11946c246ef880209bc377891c8e7f1ca439f95a087830f9c17c82172a720f0419a473f9b0a0ecc35c92971c8d031e063873f110f07fc580473f818e1cfc430436d874e0db2430c1ff16391cfe063886103fe1cfc0f4814315911cfe0ff88870be2171c39f8613116a23fc4e549938e6a526a443c1ff0be2) (ReplayFast.packedGroup 6 0xbac0268c1d19f655c45ef8c5717160fb43bd826b083a03542ea82290d861e243659039053640fc9c38ca510561d2c40f828b012e1c8a14dc23d060a0c1c37484f90c62538481787510d4a364c8198f2504a6409a114c26b0ef60fb41148ac310560c5c9c382cd194907860f08cc685171a94098422987e21dec47f832a83c332040268cfb075201bc0f0887305360c0c175822905150a6e43981e105d60c2c1d5814f0d160f9c67e8cf3082a1f142958ca519d6116c145422987ce315c20893410a562164675890b0d5629e467e41e19902013438287b900de0bac1d4847303c24ed439486810196303477381730dd21cc43a0873d0536307c6538303115a31643678847105a08a409f429b983a329436a8317115a0a6c4218ceb106e4a1c1fb8b8a83c311cc0378c1d17be07846e74473809a1c1413d830b0d16218a1afc65f06bd0a6e277931708e62542113c2271ee645bc129912c80df16fc0378307183901be64088550b7e157403782eb009a0a6c181955b183e30446108c0307e21af214dc30b0aba01bc1758855198e0f9c14d885b11fe1be40268cfa8df334b467581f32af22e2a2dfc55d00de0bac2df8c81060a0134175821719f63384350826b18ad16fe026827b2ab61b8c3ec8855243e0ee42df9179042e320c63b8c69190a2fb435ec5d32b4d16fea30945d283e431493f8fe5032a094c88c838323651576037804d0e0a0c1c18286e32ab603bcaa4855d2ae245d22aed45d283e516493d8fe104a646ba19ecfc31fb2125c7da4321878e240213cc279034206947a342799f46067c84b406f8d7a01bc1be93b5009a0c84183868b0dc6556c09f827928ba40c4894427984ce09e4733863704450c86037863500de16fc18186bd276a0c840c1833d22d641fc6e0433d80de4ed41be86bd0b7e0c840c1818710aa10d40d787811eca50944a0833d1b824f842ae8cd486430c0c1be93b5086a06bc3c0813d1eca25040a3833d06411af6490806e8d03049409f4447a76a10d40d787810896111c09f8c0d019603fc38645bf92f601ba1bec121027d089e113824704be3e12113d1a9048a3f6a037c873060e01bca0f8121025a55c4113406f90e60c1c1be945d00de0134371955b060a44a434c82391cce1f34401437d90e61f341be4267910616fc12882671f0116fe8d3824f1fad09e613c85bf04b609747eb45bf9f46097c90a437d80de013443983072ab61b8c182957104f2088c11094610c6e18e400686f904764b9c44185a728320eb439f4279a29245b41338f7080df1dd4037422789820002037c04d10e60c1c182844b2ae2111caad86e300de507c090812d00021d2c11384c1031a2edc00090d5048e4442037c09d08521e042df806f0dee088c11086370c72003c37c827906fa18c2037c781278e01bc31886bd26bd16fe04e87811e5616fc4588223044218ec31c800f00221a02444c065262224aa441d2151f46094c8c64873998e218e0f38bde90bb003c0068d0e90af003c7654855875a0ebc634483b82824d523fec69528da1caa394c11d027d013602687fd28e21f4c60a872917151ff63fe8cc68567432c15947fd8ffa0a2a41ac637257e384a3fed47100991a562fa86948fe31bb43fe46f387da09ac3f846cb870250e2352d41f0d95183e2fa86f30e6a05ec47142cb883e0b2a026c60f009a1a94663460f809a331c3e9956d19d6307464083ed0c1e33f40ab95712baa1a3c6528317066a20d4414901918ae1bb42e2460f809a331c2b38b8b0c1e1ca60ee8bde8e374e44a0f812e8d4b0edc1ff871b0e521a923ffc7ff034a066c7af47ff9f4a0664876473f975e07745aa46df98b608b4654460f8982183a265c42d09950dd62f282e8809b0134670950105150ce61c094cf09e50a6e2209341082a316a026c04d051707cc5c5404d983a0fa42f4840b03ce2f7ca7e92cd2a46053404b829b194a0e9402687b916ca08bc824871119024dec19c84430516315a026c29b194a079c5ef80d119fa0134679873511d605ec2fa853b190224446b687eb254a33aa026d2cd0146548c60e814f0c0e083462b81d50bf21bb43ff804c8537079c5ef92cd2a4653f420584b90efe1cfc216845b06ea05bc3f4829b0dbd010620585e9298601023ffc2ef18391ff639588890c551fc637688548c9b0ce4145c26b05de20ec41b882310b60a2c32682a28fab03bc94247c5882a21723dbc43f087a46fa1a9c4330f8a0d4a217c42f262a445c4cf87b68de34f2498d435386a6169ca8187b30de21ff23e4c5db0faa187a3adc7d70eb6021a3cbc26b05de545a3c6c6c70f1a52d2332c6ed01aa19923c6cd8112091ae621a921d0e8a1ae238fc78b0d711a6e20588630f96180438f83c5260e1ecc34d87532792260a38fc5db0f964b7c3cc805b0ea64f242aa462b8be612c4288862a8ba3181c2e845678f921c7a2acc5590acd1c26384848a840b100c6ae815d040a071a3adc5db125d1d5e2c6868885673c04159473ba5fe0d745f247098f621a749d182e28ae3219430085970f0206b42ee945b0f2e4fc44ae85708d731f2c06588690bba182421a878110e5198e46a8cb68c971ee47734191a502171207ec0c701fa1a0c32540fd81fa198c0e480c7006a1a0c35c81910d8b100c3c084350c1213ac9da930b027e377c4a486f50d8a0ef407f80cb0eb6)))) (q (q (ReplayFast.packedGroup 6 0x157c07e84710f02182421a8013171a1c045c185df040211d45b7401388e207d407e801304022dba238c1f5169a2e3c31e85c908e118f614381f504022e3c5c68b6f11d61a3c3d34475a8d6232425987cd1b95025631e8305037616c42d38443012a0a5457c817f06ca0f241058475043e4b2c27940a78c162ca40538b2482bf2aa41e28579016a057a32fd50101f918f64e889aa8c6326fc5d2460d8dda3102139c73504e50ace8bb82b2868717d41a145fd8b9e18f21f2c3fd07c9144e00189408973173c289433987fa0ce2117c22f18590aa619182a8818f12e406345a187e21682109c2130f5d17c60918ef28b8f073486e43c19a7a53dc0ac43a987520f022dfc317074221322aec21716b112d63638cc888e311c45bb43bb8dda2b9a14dc29b16990a3e05384b501fa2abc6b68323055255f407a855d051e17ac30480e50776248c10081ff160a2bcca6f8afc896b03f4053837106c708044d740a786460aa428f80a684e7251c29d40a785320c8c15480a707f2256c1f285ef124635b413981ff163a2c44a6f802284e70edc0d7842507f20c649e1836310d609ca053c32305520fe44c883b71231025613a80db096a029c04a4583a802020a2aec5e70dce111228fc3b70fc909ce1fc8431035e0c64455851f06aa54cc1394545896e555a160c2c107c514d697e88e88a571da41ac451b8a3627249bf451ba3d627147cc44a9ab1638fa13bc27705c90b061eb8544851f10c429a828f05e60b0425442a9850e07a44f082a9053207240f494c113090aa610081e90c1655f415480c71781145e31d86370e9913d63768d0082fb05f401144cf83d207d459744718be2145c2384489a9961712239c13702660c9602e808285772f243e08be08517146c564422f985e0a2c11782bb0532276a15dc62906ea1222145c22f050e1a0c15d8371064908be239828b045e0722145cc41051654143ed848888e703f4143860b055255f2192c1e903ea2c8a154c37116510a1e1008287064a30bc239860d055111ce1b8841d83ea2d32192c287099d0aa60638c3a850f1074192828709921222143c325055253041438446883b0c9414382a9083a111e0fa8b5682bf116c32f815f03a645740984325850e080463542a985520a1c1008325099231aa154c28705520c9494381c887ef07e45ab42c999121eec64342a9850e0c9414381c9040231ac30583fd07ca4b542f388af055202aca0c842f07ee0ed43da830d25c61dc416493f2885f17f41c0d2cf282d0aa61c0842725aa39ac15485290aed0fde100828718d60c3419283b1884e1a32192c1f503fe2aaa164c2ed05ea2b42143c28704020b2414c83b1064a26ba1d8c2990afe26ba164c2c905320a1a164c2870c1210d40d7813f276a4c2c16493710762063c7b78403155d0ec601a8351155d0b1e1d98745085d08be11789ac850f08040fa83b107ee0a1c2238b8f03920fdc22385ef083e109c1fc85c7076e11343768a79121e244c48a88ff105a22645c6830716861724175826b07ea4e1c1638791019a1b0c116943f282e184c3d385a70b62060c0bf850f041613c2223c3f7083b53040e443f783920dc45b743b183ea08041d887b9097e08040fa83b103920fdc117c5e5045d0fde10081f5135a0ec644383f901fa21843488d6d06720d4449183b114f207fc48887eb0f4e1a5458843e5867200d21d8c42707622b7c1dd43398bce506426881c6845f1ee411789ac86570e9461b43258dc21b1214dc2ef16850a2e3e08c5c84534e3c01f8039025d07863dc8ee70e09073e18b84172aca13d20acc41d165501be64081e100de0c1414d406f9902073c0f0830500de0c1c026815906fa1a04223813f0f9a032c48682cd0d9626620acc04d03c233ec03794c1171617540d48305060e073c5ef8159024a048408e8c57083a0bac3e680cd18ae55c460e842904521b0c3658e9125ce1ecc486898882b307845ef806f29822e2c0d48305060e0bac026828b02561f340ac428b83c20c1462b841d01aa01340f08cfb00de53045c585d50ef60c1462b8307183a09acab881cf05d60a2c04b9391064a40f4225902a85170784183957109820a2a0e7cc8103c20c140e7829b80de530418382eb009a55240778c1d19f655c462b8b8b07da09ac3bd81a9207e32941da95d52296054ca309098839f320403781cf03c20c1c18287b9084e111c22883e52982032c37482eb009a307467d8c57171609ac3bd81a9207e3b9c65241cf83c20c1403794c1060e0bac026829b019a0cac64092932a92307467d8bdf18ae33f41f6826b0ef6107442982cb207e49f4398882f194a0c544078423076a3a9c0e7432b99020a6c08e812500de0784a608305060e0bac0268429019a4a4c3dc8c1d19f655c45ef8c5717160fb4135877b0baa107411486c31d224b9c3d986e9207e1d14652429b83c20c1403794c1060e0bac026829b19024a4c3dc954901de307467d957117be315c67e83ed04d61dec06a8853207e40dc3988ca528d251741da87768537320403781e129824a4c3dc8305060e0bac026829b025605662878c1d19f62f7c62b8cd507da09ac3bd841d01aa17ec19586e9207e4e1c652882f0e9621fc0ac8cf286573354ab8863129c24b9c2c18cf30b4e16c42418339205d0b369e4863725910a6e03781e129824a4c3dc8305060e) (q (ReplayFast.packedGroup 6 0x2e0a009c03503d2004c14380a680272d3411b81ed002600d453c890f11fe34b45c3858b170503e65b780d381da03e40698142838701ac15040d3838600d40f781ff051e2bc401681c903860f9449181ff006a1c0406988eb162209ec011414381f214cc443814f198600d41478c6b01da221c29981e3006a1c044758cbf08b6323a07cc0ed0286070c0f783e5124617b40ff80d301f207ec57340f98b9200d448a889901f2184a0f7c1c31321050e0f188870a660aa40768c41006a03f455483c50af202d414383f10b92107c3768927121e23fc3c886c30286143caf08e9107c2075a0a1c035083e1bb44938915113217bc2e4861281db07fc0768b8d01da050c55b94bb006a07bc34789e5050e004c3d38b4d170e29e4063891102e621141b6414396de03b6076814303862c6a0a1ccc901db03b4164814301da2642164c0ed160107be0ff802d059a0b24166802d01da2dc40f782db806a0a3a0f7c02d01da00d41ff80fd0bca2d643b5956d0fa6001c0f794c508e24202166c02d163e2ae458281e902862b32164cccd03862e42145c26f08021bbc4bf82aa84f70ff443d41fb806a29e20afc35f02bd07be0ab81531709004e01a801283db00b45c741e3805a332a069cb1d005b00d4147802d03c6034c345828681a7080401680d303d22eaa0f1c201005a034c0ff8ae8805b00b40698362805b0804191803503c603f40f786050b1607b406881bb276a04fc01688cd250e15e437381810a8e35241669313008a57843b986810c6a19120f7c03503c603f430581ed0d5616420f6c0d30a65078e0698886832305140b740ed806a197a069c7cd006a03b407e94c10d8a034a076c0ed032213240f18035051e064457840ed832200d414780ec83c700d414783f68323034c18f8035132204fc9da86090646034c3e684c11dce0b6caa3808712921d7c74282210a35034e06980350d0617941c8876d1a51034e15480d3050e07a45d840d3806a1a0c06994c1032207d42608b86832300d434180d3298210a43c0855f03ea078c38081ed0c121f3477382db019630546e587310dd21aec46485df169a2d7c0c88b3c83db00d40fa868301a6530411b41e3806a07d434180d329822e32069c1ff01a613244ac40ed930207b45d840d393161f340f480350c1603b4069828b0a52416a0e1c035298203f201ac7b903f600d40f789ad063a4a5435240358f7209ec0e1803506ea12fc1bd403583da00d413d81c30c52078a0e1c27b0f72070c16484bf131d0b2601a81c303da25da13dc327006a09ec164814303f6111a164c1fb176109ee13d832703f60b245d884c907ed0c9e0f6827b83f600d457841fb83fe07ec0f780350f7d07ee0f7803503f60c7413d81c90ed6050c0f48b9a84f70c8c18e81fb04f60104ab680350f72085c30892cd2aba08f4a7d959c8407055c5c141fb83de00d43d541f9ab5e20ca0f7c1ef03da080c1b781c303f203445e441f983de07e410181c316dd07be1b780350f720e840f781fb15920c9c55b43a1838600d4580436f838600d40ff89b08387070c264831d83fe00d44ac41c392e2070a173c05f0315070e01a898a832306440e142bb89163f9c321872e83870e841b7417da72251840e140c7884e4f1201ac2bb0f7205f41ff80c7006a17943cc94c10eda1ee4228842713c905f617382bb02fa530434a417d806a031e15d817d05ce1f743dc831d018e5304267431d87fe109c228841d03910b9e15d82e7298213040be887685cf0aec26080c782fa031c66f42bb84020b9c0e482bb03ea54045b742e78cde1ee4305802d05ce0f1418e80348cdf08040be8cc28577182c0be866f10420aea337c7f70f8233d218ecaa9165105f63dc831d0cde05f436246bd884a0c1435e46c5860a10944f286bd9e4e021c1e483b513191a96aed8c6a863b0aa40be84470cde1a941ff87b9206a19bc352956d063a05f40fa8b8f0f4e183c5c146a582fa0c7434ac1f512390c760be866f063a51ac4f2431d863a0aa40be8446883b1794497431d863a05f44f2431d82fa1ee460680cb027e4ed439886e9019a05cc20e831d03ea1e9a18ec4170bda184418e433785da085c135877b082e0c5c1d08ac30f120cda337c17d06c518ae1e395b68abb14bc315846b0f26221218ec55d0639193e2b388b883a74c04a29806903a5193675187428acf054c0ab8b688abb211c42487ed114a51221e0cb39042e2d3a1bbd565101605621a9cb7326020a96034812e82fb0a940be94c10ace07220bec2a50aba0a94a8082a50e260d4c15487b928e216bca7e814d0f7252dc96680970d862d9438883270de205f401181ef174a2e6c5d8839f0c9905f6ac88bc9196e0ddc0be83c086ef0ddc61e464d87ce4b34a7e8097029a1932152c2a52982182c382864f0d560aea327c2a52982182c38283530552157c3dc864f057707a415d466383ce3322327d3b51dce15e431ec94926f50a960e4863d06a60aa43dc937d054918f606386628adb1dec38a943688eb1c542b643798b4e071a1a9c63d08ea54043dc94b716ca19bc20584330f0206b4a82837906a61c8432794a52b8a4c6ca3f94fc88eb1ee423a88310d2a07bc15d46958f7211d441885328b3f167c281463d8f7220c44d6855daa02072223ac60b0d16072434587b91062540438244718aba2d1a009c28703ea) (ReplayFast.packedGroup 6 0x234012837f036a50fc2d39419028216cc09f839d1246118c0d683e3062a0444009803526de17920dac08d084e0ff40da826f004a02e405481470a1a253417981c2836b02341bf8923084e118c1fe81b5076254bc23284510f720b442c980350f4e23ac39a83a700ee07247d483c30a2e1d3c18a8e3e8b270dfc265c46301a50b46046813f276a019407182d11292051c0c7446586fe118c225865e804b071c01285a726150ec61d883b708c913263fe856288cb4b8c3dc808d06fe248c23181b5099200d40e488eb0f4d0d962f2850911d60e82046c427011a4ed41bf846307fa0d94943846509961ee401a80a703da0bc406944cb861a114a232c08d282e109c0eb85a725a6022c2c9803f07fa0bcc0a382d115f10d9604681d3a82e109c0eb85a725a6022c2c9803f06fe0ff46f9818305e609bc0a3418388c6109c0eb83fd282e169c6f992d326e2044406941039f9e0664885408d86fe060c232943f0b4e4b4c41983fd03061194a1f85b30b4e4b4ca0c803f06ca02346c2937b02fe253449f89b302fe060c49f846308ca0ff4a1f85a725a625342d99419007e0d940468d8526f6040cab6860482070ff4213837f030606b4232943f0b66169c9699419007e0d9404683e31a6205fc49f84630a4e040c0d281d30c41040e2938f331f9a040c069446582fe060c49f84630d5a1194af8894d273a0ed430286e304f111961da83fd09761a44232846306fe060c9f684cb01a6184408a4465838e16ac0c1817f089e1192348c4cb09760dfc231869100e6069408a80d28d23118c1bf817f030624fc35684cb0dc61814348851501a51a461fe93031f99132e0c1837f02fe24fc231852686ff0ff41bf84cb0d22071c2d3943f024a2be21bfc37f0d4a505a1bfc69512665304231804d0d4a50fc09f85a7283205044b1949d031e01ac1bf812b07624b8c3b883b70e36181437186f686ff013409a830501de004c30286e306fd1a9634a811d116d1a5621383fd0382071c2d3943f03ae03644a480148d23109c23183fd052a132c0e081c70b4e50fc0eb80d903120ef401c806f026d132e1fe80ad01461b0426540258382071c987802481fb03f42f2442f884e50fc00a81d6858303cc05484270ef250620a3c42707fa06b4160943f03ae051c00a83e30b565062160c42707fa169c2d987e92831044605f80f303de02a421380b90ba20ff40d6894d2616169c2d986092832149c28a86910d2a112c217826f01ca0444160850c885f109c2e880f301de004c21791e302263f3a34ad2bb01de004c9084691884e17441ce81a5257603bc009842f1f9d145628a83fe8d070c5c0a9954e8cdf1ee432fc1ef01a518fe4dc81b887d70f1c76a436f87d6524a164cc5111be1e9a0e4c1c906de2ec41648c870c6a1d5c635463583920b24643836f1762236c0f98b5686eb03342fc8796859307242c7837518fe31f41648c890bea14bc1b78bb1039218d42318c6b0f7a0d0c631842d0f1e4ca420380cd17ea18fc578826d0f2e30ba31fc63503920dbc5d8846303fa31aa31acc7d16ae001c0aa863503e22bc231ac2c919120dd463f81c906de2ec4301826d185e18d4631842d03ae03bc37692dd18e6120c857463586de2ec40e4826d185e0b24644837518fe1bb43fe42c986ea31fc2e781c906de2ec43018781086a1f2c06586e9276a4c2c31f838b15e20504296863518f231cc1648b568c7f0dbc5d881c90f96032c21a87810c064ed4985838b028218d40f88b568c6b180c2ee8785070a257494d436f86de07745ab4629860e0fec3ad401380265522309c0130dbd01be009806e809b004c026461180265752305c0132ae11816009955a8bdf004c64645ed802630fa2f2c01315e9177e0098ae48b93004c5f4459f802631622c8c0131869162e0098ca88ac7004c587455d8026313a29fc01319d914ce0098cf28a53004c5d7451b80262fca284c01315dd133e0098c8488e3004c56b444780262fea219c013182d10a60098b548843004c58b441d802631221ffc01319c10fde0098ca487cb004c67f43a180262c621c8c01318b50dee0098cd486df004c1bd8bf5190217740f381e518d62bc42b883fd02a23224210836f0c3e3c9c2ff8c2f18fe035446f86ed02f2318c0ac8423101a4b9441682eb270d0dbe0098c8103ce0dba1bdc013190252040f28af086eb004c2c68c8086df1f5c635436d83ce2cda121d1a922de090c90c42b5801a006415a863e86c7427c85a849721510d7e0f981dd17910c9e5b781e716650c7e66b8cb10f7a336218eccc903ce07cc59a42db8be61eb448889130fd61fb42cf8562859b180c9948d5909010b260aa855c857715049c5853e855311e48bb803d1e310a8639a83a721dd0a3e219921c850f0f14a10427b8be614bc43340fd802603f461a427185d6237413f82811ff908de2ee8d5c8403004c5c541ff9826302c5fe87f117d507ee270917682173e248dd810b200907d611386f70f1216720f7c01304e107b60098c1c83d3122c34b82ba83c7004c67d41c9802632020a1d35103ae0f146f940fd802632a42848c9881f31ef45f140ed80262f7a069c0131629029e0098c56812b004c6754035802633f2016ccc7002708040fa80ed01a603e400982db16ad004e3488013046e053c5c380350e0207b447587a7005a00d407e8787012a))) (q (ReplayFast.packedGroup 6 0x7240f880d302a24fc42be85d719be33742f984b90ece4a921a7c3ff067a32dc2b88b7d03ba2f4a1a1c33d053232da19ec33d068307f4069433d83e60cf219fc58d07fd0cf65be833d19ca0ffc160833e867b0cf419fc1e717a50cf619e81f316f90cf61ff826d18965204609833f067a326c216837526510cfe1ff87bd11b6338a19ec3a507fe09b46259481182609ac17783e9082a13fc220427b8a5e17ec25888a104f5080ea9384b6836b080c0e44183809a078a069c0d3036a2b240c18b1b0526236c55b429381a606d4564818316360a4c2af868903e62c02149c33d162509ce3e890488307034c0da8ac903062c0413987bd163a21a458984350f161e04301858f027e4ed458880cd02e60a4c2ec82ff160e23242878483095e2a9a149c0d3036a2b240c18b0104e61ef458e87b90d724cf2139c18316024cf419e8b1301a609cc0e48701067d09ce19e8b1303062c040da8ac901a624941498d6d15ee2c74588873502f609ca0c1c341039206d456480d32bd605cc2c78b1103062bdca8e8b130972224444e834283070d040e480d3036a2b242c78b110e2a005455b834f107a222c25c8182868306d4564822f01a506d61a080d3036a2c742b884c2836b130c19e8b13036a034c1fe83650f7240d457b860f067d0d9606988eb15ee0d161fe8530836b06d40e4434384f62c1a0dac1b50683079c58041b581a60fe43eb83b7053224b42288b1d15ee10940ee8ab71ada16340da8b10867f163c588433d8b1a034a16dc2db005a1f4c0f142db8fae1f44664420b824604fa0ddc73505b504ce22180e1052a05fc0998135041604ba099c295037616c42d380e1084e2be41e4808311020b7c01b803d257e4b042de813309e6148a19cc14703710c5619e8315093e12649204315a4ba1294915420b8416148a17bd3b5027e10d41368603035e176c17b94ff0f8e4c1c2908c0d1b96268c2be86b52a4e1e9439394d886033f640cf90be85e3432c4d442d9884e25f430195c9024a1f22168c6030bb61f4430f42938c0210d438f930b06a107fe60d81ed05262e6c0ee8b4303ca079c56c8c0529821f5c1fe8571106240d40ff8c24852707b460d8293168607c40f98ad9050a3012149c1ed0b1e3064297801511b6301461181fd15b20b0461287bd06861c0414942c191b21c7a149c1c9124a008a142c97d019a57ac0b987d70b1e163430187a31836302c60984b1090614445538c1884e717d41a087a8845f1f5c25f41d3829a17f20e1c0130d6106d61dd87fd1625060e2c68b12828f18dca834111a20e48340cb90b4813330944eb8ce4812325cc5e9408d82f205ec5dc407d87da09ac176821717b60a12012c3a3062e1c547fb4015802a118c012857f00de22da012c4cb002a1304231807d03de1ee41fe8427002a181c0eb89a1038e16ac0e0802501e6156c98582d90c5a54742c583e50a7e24e42678091260601dc1a287b522ca0e4203ec46303de005419c80f305b2109c303930b0c5a118c3dc8099056e18143718e6b1fe201f4046410fa116067c7c94099821e005423183390c5a0b6404c844901fa03cc30286e30a4e145485b819f1f99043e00a8463067218b416c8099089203f426886050dc60232012c0f3084e0054303930b07fa4c0c00a83390c5a118c01288b7021e1814371827909a2023607985270a2a023408390128133038c20e859f01321722087c44b03dd02460d683bd01220cfa012c0f3002a109c30381d70672118c4d080250a4e4cea012c02508c60c0405340fd807200dcaf8408d9e3a043c7e64025856e1e7c079801505b20334213860703ae156c19c951d08c60ff40d68ff11bda39ac04881c1038e4dec2d5833f089a114417587b901fa08b44254015836a02341bf892308c6044400a85e50bbe1cd4376872b0ffa24442b188451ada039c28440158222109c0da837f124602340128ddf1bda17ac0b98463028e1ee400a81c30b2100560a387b902220054046837f1246118c37682f1088e23ac3fe851b1ada08ba088c463084e06d41bf808d004a377c6f68609006900960da808d06fe248c2138463282e075c9da85a725a64de41c08067004a060c2c5817b0221060e23181b5002a00940c192e30f7202340e9859105e2111a0c1c427036a0dfc0eb85a725a60e049da84630306112c07780130ffd074e0e9837f124605ec012842703ae17ac00a84630e6a23ac29d89110fd64a941178d6d05e2146a117c2f10865074e1bf892302f6109c0eb85eb276a06d4231839103871cd4475853b045e24446b687eb254a15720c1c025028f118c0f741118c2601dc7a74025884e505c06693b5002a06d4046837f1246118c1fe85e508e2177c1d082d104d61cd43dc94dd10a50056046842707fa00544a480b906f2075a00ac37f12464a1c0da808d084e118c1fe802508a21ee43da81d31bbe54a408881730bca177c1d39165045a09cc1d0819f027e0054841411188c60ff40a38141085e04441bc4147858257c2012c37f250e06d40c183fd084e023401280a906fe06d423181c309761ab40329419058210844a688ed0b8617942ef81470ac6105c13485a1076e14220e1c3fd084e0234012837f250e06d4231943f027e169ca0c814103860a4c97187b901fa0444168c1b5011a0dfc49184630bbe0d941d086ed1ada13220e1c3fd084e) (q (ReplayFast.packedGroup 6 0x2bc18180ef0092520418381f5020648ac24d87752481040e2c68b72815f0c0c0779481060e02bc096810302c207d4250849502e2485c9ff920882e306840cd81712bce42fc9ff90ae82e3444c9ff910082c348440d0819b2172579c8854103815e04b418180ef0092520418381030b1a07d45b987750309040e057830301de520418381f50942125408193ff16e6018c9f4857b217e064c88941038eea4972057c30301de520418380af020607d425084a30eea3f62081c7ff0206128c24a92dd1f85040ea40830703e902be18180ef0092520418380af020607d43ff81710eba49dc0b08fa503423d243b4858f0b1a05040b580072a6e063c10d820882c3069424c920882070c0ca4080ef060e05847e7810303ea126496e925282c30c0c077804929020c1c092c12502c205d40facb7703e632c20bac77502e34b7418a416183aa0b1403d8f5f1e6a07341af8b32815f364c0578315263201ac3ba87fe815f02bc9e78103024a57d2057c7ff29a60e340578fcf034a4842057c125167502963068cca8093163c05280af024e00f423c827b27424d1c3358083290254dca2094090242058402483070b1a1dcc3ac80011d020e5c1c08243066652fa057c161014a0124a4083030b1e02bc05b85d9068604c442b847d113618dc727940706ba03c4a9b877302e90586052804906064fdc0b0861b0b1e02bc05b813110ae24ac44d940682c34fdc05280490606163c1a180af88f245dc42e40a58a423bbc30c861d091e04b4024948106060c1c2c784df08ee11e48a289530c6e003411d81f48093180c024812b024a148499481d503b2123c1e8833f085a0acc9c68589129101260528773014a180c2c7816100925204181830702e20e843ba876d08ee432c23c8637001a08ec11386f70b3a1e2466481f3171902960b080490b1e11dc33880af014a036419f9328815f012418186370cd602bc14a8651047600f47b240af8ce201243018291015e0cfc0eb829d8b1a2522148c58f08f205860248603060602dc29683a10ede04c406e81610c6e08ec4b041f78aae20ea0b0c0b70c060e8409880dd0a5a1dbc02494810b1a163c3b9876508fa4c04023835902c105d60fb881b0ffe41ac0cd84f91ead05860ba8161052209740e841758aa206840ba429182c206947a241d1834a3ce20b0d0951e7a097c83c40498c0606bc001829f05220a7433c8049284a0e8409880d901ba151c37581d102c211f21d0c12127ee07520bac1750742450c12f92048743127473e43678b1e4d1c42e847c848746441238242867f0f1475f431d813e0e620a5c33f0caa052c1b341f583ea0c721c8c9df26710e2679f8f4309423d121c0c3af074e2ecc0ee8b5a864f0d7c193437f833606947ae43798e5a05dc5e84333866607221bacb7f16f62de43fe8b5c86cb25fc289434f81f22f821a1c521016e14b4098885704f50cfe32a833f094612547df433f9f621274913433d98822f246618ccb11be323a174c54726a1035606a8bbf02b10b262d4941a84f717643d18e910b62241a0adc38929a500260ee81e703ca034c004815b040200b40268831125a029c3d3822d02ee0e9c164415b82b609ec0f280d303ce05440e1c58d1985056e13d81dd02b608042c68b8682b7077400481e704f6070c49687a702ee079406983f91e4e056c2998c530ae2520422b8c1b091205620adc1dd0012079c13d81c3125a1e9c0bb81e501a60fe4793815b0bd2177405383a7045a0b261db8087060e1b8c30294d482b70b649698d1d012e52ac0268183014e18140f683f5074e542440e88231052210448285c502b652d426087a10069070e5b7802d19861774a55400984f6079c0048cc303ce1634016400984f6079406981dd0fae1ee42998201009a0fe41db84c11232029c0e189d113960c1c05987a7050e26e40048239074e0aee1168013231d070e260803507f20edc48c82d90306174c026860503da0fd40e1427b83ca034c0f381dd03560b642fb827b0f720b241fc82e9040201340c18d6d0ef6174c04a852f076e0a6448c8035014e538c1fb928b137a0bac30281ed07ea52d413588fd1206241435088a7112a208c10a9509097a0aea174c7d705931ee42fb81ab16de00b46b69481197e301429785cd05b61dec428427b83ca034c0f381dd067a0b2413d818305d2101466442e983060fe44968f270f4e0cfc2b885dd05d2340446f8c5c867f2e342ed82e8867b35b41008b6f02a2175c1fc892d1e4e4fc43d38b4d11be2e3a164c095197e2e0c2b883f9125a3c9c1648cf084f70b642e9877b02f2079c0d5833d04f632c219ec1790abe079406981dd039624b40c6892d0f4e1e1c16c83b7010e0c1c0ff86e30d8e0e9c87542d987fe0cf465b834319ca0b641fc833f19be0d3c5e983b70fae40d42288c9b084a237c625434f85b20cf465b822f07fd0b6619e8cb707fe1f5c16c8bd303920d3c1b281e501a50d9619e8cb7068633940ee8b7d07fa06ac1ff81510c3e17fc66f94811062304c62586f3206a326a1a7c3ff0bba07745be42d983920d0c672833d196e0ffc301801516fa054c16c8ce3069e034c0a8826d0c3e03bc62585d70dda33740038715218e1db41d69098869f0cf465b801503e22df216cc6030f920b642924343867a32dc1ff875510ca15c4671873116fa0d3caf581730686) (ReplayFast.packedGroup 6 0xe8c059406f806a03b400980ff064607bc069806f03ba080438792e4806b004c01a81ef018e034c60a81ec806b00d43e68012818f00d40098015040206a401983f701fe0e8c0f78c0d01a61cc40c180c70d161dec0e780a6806b03fc009801504020fbc0d4803307ee00d43dc81ef01a6060c60a81ed0d7a0cdc053403580660fdc01a841b0efa03fc009801504020fbc0d48427062e0c8c47585330c0e03440538a79121e20dc3f189d30d0609a40f6821507f606140eb930b01a606040ef806f0555034601a80ff00660fdc4758533029e039a009c0ff00660fdc00980a7030a034c0b880d1006a05d4475814f0a65034600980a7030a034c3458170802700b400981e701da03440ba80e700660fdc07f83a302590346009803307ee00b407f83a301a20614069804d104204b60f9815281a30344073c18501a5034601984eb0259004e019802d01fe0c8c0f681e701da034400980e70f7207bc069804d104207cc10093b50af21aac31e40e7805a00cc1fb80ff03da0bbc0f380ed002610d4304840f07460a8c42c88291082061c29980e70e6237043748160830f2164414802d00660fdc0f682ef03ce03b400984350c12103c4af81619b1e4e1a009c02d00660fdc07f82ef04d60adc1f383a3006a05d4151885900260da2068c1ed05b2034401a816102eb19bc026870482c300b401983f701fe0bbc13583a308b2060ca4a80d281a30b64016803307ee03fc0f682ef03ce03b41d1816108b207cc0f180d10401058607f83230f7207bc069804d0c0a1b8c410817481ff00cc1fb81c9030a034c0c18161005a0e940f981e7040203b40d6840306e215fc16c81870f021a2c30493b5027e10d427580a7261625246ef81ed0dd6116407f87b90195061e0e48161005a07cc100818501a6079c076857f0a6635b404a804d00660fdc01a870529c5058601983f703920614069816101da0e9c1db82990a3e03bc05387b50575031e01983f702e605dc0bd80ed018e14ca0a9c2010167060c01983f7016655e420381c103a6025209ec0d305b607ba070c0930aa500ce0c280d3009a060c07081c9006600b40f981e7040203b4a8e845b0a6602540f0870080670614069818301c207241f8806f0ef604f4211808713a21f34019868d0f7207b401a80a70402107c0d481530baa03bc0098a79121e200447f9565037a365c40a8281065247020c2c1f103fa4dd41008015005903860268187005a07cc0f3820101da1b841b880e1116a1c140c2418783061dec09e842304e224b494589d10f9a029c3dc82eb03da00d420f826b07ea058407680150026080453c81a9121e244c3f1882d0eb208aa0b0c1dd00125304100413d82c2061c1da802d027a01340c18705076607240f9820108b6547404a87010a65061e1da8170827b04f41da802c827b04f40b0c0d30ee607ba09ec161276a192c0c1804d086e0e1c0c38383181a14cc09e81c90e02025422d812c85671f5c06142638a42155c2774223a5fa4bfa10cc199033e41ba061c425060a114c1e4808704e2030c10c82230a421d842c78865106a11da114c58f08f1088e212830508a60f2404382710ec2163c4328137008620d423e4219807a160a061c305010e109422983c904e2030c41a87612439030e49d8425060a021c22983c9018609b413882230b1a1dd438482c5045217c4131821884cb0de43968c9684c7072410b81fe845305440a540f783323d1a019c30510f2188c01987b90d7a08a41004033860a03dc13183b500661d743ac91c52436099412c8fab283e4532138c033076a0c147b64263860a0e740438759006500862ed804c803700849fc82410035087e0ee8bd880670ed4182842b0d1a021c01987d7040100ce18280870fae0c1401989190792087c114c1dd01d900ce1828033010d04ce138951a80670c14215868d01ee24641e383fb07260e5416e871b0fae08a4019868b026500ce0198263042e0eb483c81530401098e29481dd0851095615982552276098c8b6425584ba09548f342b3a37e485412c9148853f2bf40f98ab28523193c2b38b4e848b46ec0d09088836b07240a981b484874d9c069421b8bba20246fb4209a3ee480c24c8f9e804300848c341858c0a1b8c3ec80130fa905d603793b502ea422c196803912923e4c32581a523de1dcc8df417580de068449091be81c30384329806f12c904f624387d880930124183813d02e300b40b0c1e701d904f60b0813f009201bc20080dd035e10d49da8303027a372c1c5831b1d1904f61818161009201bc304813f01ba06bc21a80d906ca100439482c7027a0df40b8846f22c21dc43b1957482e324847b2416182c20124183804d0e0a0c0c00980ef0fb23c240d7806f08024c1468e80b308ba05742bf88b50b4a169c4ca85ef02b6457491191b51fd20d24122917a82c30124183802d025b07cc100404986060c1ca4080490dd20c9c45f80a503e6266a057c61d1176119a024c307290207d4057812d0606393c40c804902c21634986814b06fa0c9a0b0d481060e1a04193412d815e520418387cb01960c9a092ce4f103102be0578603060e040ea408326815f0c0c077804929020c1c057816123fa040c91b812d024905860d0819b034a429487c95e71f69040e057830301de0124a40830702063ed40cc90f903ea127496e922a8207))))) (q (q (q (ReplayFast.packedGroup 6 0x44cc9dd819f20ed01f69ff8f67002616343ba93a52262093c88f407196e61ec409a402f8542004c182804905d61f5c14681510b1a0b242c781ff005e14b40a794c106f20d9c04b812701620ce402b86fd08fa18dc335807103920edcae940718fae01c41da87771eca45ac1f680ef042e1c8c41287ef0ffe266c446821e80e303bc13587d702b208e437b859d044e085c116878909ea44aa017c049002605442c681ff0b1e0a84182802f07fa515c41383450046028c4948169012e0474093814d06ee01c40e48317074601f2038c3450bba15c441383fd0fae0edc22294c700e20f3cae0838728a23d92017c01302a201242c681ff0fae163c01781210106168c08283f9076e4ee4a964105a83e072410b8000805f004c0a8858f0b1a012408291772b6a4c04017814b070204b2082c01302a201242c7858d060a04c40828d1908ee11e48a28637001a215c11d95eb11a62522082c013060a05443eb858d051a012409881250f62163c150814b020a12fc06e812c820b1b8c0488104824b1ec42c781cb10ae222423c814b024a1dd40ee859713361ffa082c1250eea1d742cb8279137e04143ff4339828e0ce444d838c86cf1764290883f09e219c41b343b1863a0e521d0c769095106ee0fa81ba851b004c00287110d1e163416b87570eaa163c150804905d607fc0e4826b02b20a346748bd919e21cd43ce4159994632b45dc817902b10a361f683a1051a2f8a1d0c3ed04d61df430785bf17b90a860098305054231742c6858f0eaa0b5c3478c5318a2317c0e4860f186d0e36245814a870f0e1c3bb42a180260c140248beb0b1a163c6298c510712072414c82a087130fd410b83ad02ae1c54a4184b88543317c62987d707f224b41db822f031a30dc22882a1079e1d4c1c3c5171c7d0e063eb83b70ed2574a1becc8f02ee2f22013c02719850b2e2c7889a82b30564a6582ca86f7027cad788f486f3346402b8811107d0dde6c992d71ba6052a1b4c33124690d9601089350d350a1e1e883bf050d0d8e18a830b24710d7e1a78bc8868747548cc824122ad0d068ca91cb0482454a0a9c4ab02a50cde2568152866b12940a9407580ea054a199c51d02a50cc62888152865b128c0a943298942054a18fc49f02a50c6e24e8152862b126c0a943118932054a185c49702a50c1e24a8152860712140a942f1894e054a150c17b05410b362e68474858f17ec1634201a5fa08020e9c31903a503562fd80d482cb059416642b5880e0ad216fd17705e10b762c0870a85b719ac9a342d7880a004a163c41f0cc90b160c981a121d10aee2ee929b0072231a013c02719e90a8e041953c8527142c2cd8506851b0c5c1d1817702ae558c0ac401f90ae007c0b542858616012418842818b1e186430a944e84fb09bc1fd842507c509de1a080a482d300542c683450319041604f8141031a0d14082816880f301e40a9426d8a32054a085c5d90025042608581092b09031e17e80c684d306b40d7933e820703bc0528f95018f0bd46204021809a008413481028043008420480c7009a187496f86d30c2a14841368049025256fc091877f26520754216858d04e2377c2a2427180be4574997818a84db09c4136804d018e1484010804908121dfc30e861525be1e6436186d301d2024c2e0828d0e0e4c2429b814506c109c62c6804c84db0084204892e8127137425b8093025d09a6314804c8107004400c808283c307840a940f18c6205e422b401f803e006407840c788120084497804d080a1f444aa891b0b1a523c36b87690092520423b80c7274a2dcc7bc40c7800e054c0da80c6825b001c0da812c84572f240bc8cc284473e540cf908c825b054c09688f9066106f6a5b81bc80b301640a942098ce24d1a100d3a511d20b7a0fac48302a507be21892fd04461c241ae93d483db426c0cf8fa683c74a3c0eb88c9018212ec45e40c19bbe2524060411785ae045c7ff827f2021045e13e828122b1042608b81092019078610495151f3612748fa41df9a3256e20e9c3b32b7101ee03d8152805f00bc703814b8296054a016c1fd0059073e2358152838315ac2cc8568830714bc25885f30ab1054e0c18152837b4b84003418386f61f5c16281bd02a21d5c301861f182a14b42eb822f050a335c0c18b7719a207244038cce837b060c5bb81f10525061e3e18012830b1f5c009415382a632c20c1c153058a005465841758b1e004a0b8c31111e60c4a0b0c58d0025054e0098437058a054c0fa88db0582335c66c831f0b1e16346688cd329c61c0464a89250c69054e0fe8b06829f18043e787a2827b122c321864101fd04b61c4812d213e129c850412d894a128c85a40ffa602005c00c896881db0e9c63040c786c6031c85584952141031e24d80c681cf41c483784fb203903465e281dd16d5031e250909c81674cec06940a7896e1aec13b409584da004a037c5dd25360714419805d03b100d689d8789227900ce9da8065027d004e00984370066060c09e403380de07b401983f7006a03b40bb84190356004c07f83170ef602540f780d303ba08044188377014d025607f806f03da0fb401983f7006a03b400983a3062e0c8c3dc8939012a06140ee80d3040253041fe85e3038a0b640a694b5120620e4305833480df039c01a80ed00de0774100406f80de1ee401983f701fe) (q (ReplayFast.packedGroup 6 0x48d205fc311017e2b6c0839006817b00d408b831101790bae7c7831123a50136026861d20590b0692883111f990ace88481991f990a36233828f1c9d0a2e145830706363eca145d229065a3f02139c341060e0d0a024c1cf066248f421f91c8804b09cc5ee88db0bba347460d827317ba0054661809518a60bbc012891f0b1e33a467a8027009219fc0e44049804a09cc5ee8015004e33d466185dd1a3a306c02492b884e709cc0f38cc284e7177468e8c1b005e5064a6082b302a21f0c8008c5302fa51140e48ca306ee239a024c097016a0b643c68c5303ce02545ee402585822f7401281c906e20022012c5711986177468e8c1b07d20d9467a858f05fe1e2c67485211946055c2e782d90d8e0092017c04902c200bc66181e702c201241398bdc81a303440f381f3165d0a267a283151e8108161448205065a0ca47d04289a3ee3e7c19a920c84c70c9c10ad2cd0dc508167cd82f123f1059e883832d21e904ae0cc911081f317741024049809204ac00480f8828f122c31b896b08f904ae024837102550436277883f028e2514259848b021a059a093c7750a55012607c801303ce163c0e48049005e03e40938663042a004c38089d50f72044c1454049809200bc07c81270cc605d40f381dd16862d3c1c48b68825709cc146412782ea04ac2af812700261f4407c802f0522001c00985db02f2157c1398049275e07741e0807b20d20c7479c4215805e32fa095c1e701f30c1407c821504c609cc2af8be1024f004c3e895132a024b34ae794fd0b5e11fc095812712ae124c3b4814a84c709cc5994215860a09cc599804904e61e1c07c8215012207244ea817517b1085600985dd04e6148417f8be3002615e40a681130f7202d4024878705fa4e5c2af827305d610540ff81c907561c042208bd910b6098c40f88370d860ea207cc273005e2f2416b830504e6004c192833906321e2c1a380f916660b5c139804900260bac1b88d6d046e100c95c809117b2053404b852f0b9e55a44818905112a208c2a185410e220d5410a8289039e2e5a1a3c27317c10ce619282d70abe09cc024818d06722cd45dd8371074a05ec04886e321d50ce62af8273031a0b5c024801305d62ccc2ee83711ada4ae404886e317b204ac09385cf05fe104c07c837f06dd0c96192802f050a0ecc1ce82d704e6012400982eb0b1e1dcc3b08bd9051e173c20980f906de02445dc837129c60db2192c27305ae2f82191c1cf21ed0c5e18890fc860b07cc17e41138a4215e405a811285fb09cc0178bc885f74144798831120a50bd687a90ff06223d6a179c2f3060e0c6c7dd42f39f920cb4918412d825a49547e8831124710b8619483351fa10b6e935832d1fad0aa619483351f9904c67e38335245d03fe011839f0c5d03267f292690622492a00bc96b26021ec424580170262190c32080c9035a03fa096c12d245a0c6c7db412d865a04b2150cc8f014a32fc66187fd199509ce0178095050905b630181af0bb61f4413992df0f32016c390816d11ed0a5e0a08270851b00bc193428b805e012413ac275180903de07b819f03263d7207bc0f720e909d625a82d884df45dc32e813684d713dc2488736849f0c447d541c183ea0702116d20d23ee0c2c901421f86163e7210dc30b23ad07be042933a83b747448ee83111f3104967ea831124b1046680080128227176430f82c91d2220fc02382ca821b199c0a54101922e034a072d02520460c4479140e382c207fa05fd1db23ae1e248ee40bd9e260a0c7c9402d817a03cc01685ed159e24c40fe81f1024900b601681fd03e204744798b6e817b072c10f80e3017e0ee400981750396038c08080bd00f203cc175810d023207f499d81f105523ebc04580e50806163410d8109124623ec7ac41098ee61e12072cb69039e2d9a071d5e3017b02f400940bf822604647cf40bd817a0474943932c817b0474063826f043e072c175860303b6038c07280bf017a04220edc43125f2076a05fc0c705d6047410f81cb01c6039405f810985160ee4089810d1e2902fe06382f3017e0bac08e84310c06176426c84e305c24ab205fc11d018e09bc10f81cb01e60bac08080bf265a06bc071843101ca07bc084822d02c2248c13681f5240508b605e826f07720a5c20092890dea1b64465822d044d0426084828b077108b6a3a8dfb2585089e0a5858f08f902fe33980bf0211087e17e83a7191d03b61d680ec839703cc04241018226040408c8f2e82b33ee41838fc6829f48ec92b83111fa504160478104825b3f141838fd0824b0bd45a44121806e00ec1f5411d85fa0bec602410589b212da058c589002501f60a093f300d60e0c9e792ef201200a413a8346806b00d403e93f300fa44e401a8f67063e041201ac07d227200d488f8975023a44ca01ac16100fa44e45b99135061644cc9d0913d0cb202c43308685024244c404193f7219204943b08773227e45043818561006a1ce447788e50e2e1c6429c832302ae4c4c83b4125824244c41b5907a816301f489c80b1047904860cd81a12192579c83b411d861604169d1913481630ca418a913327b244d203ec07d226a02c47b38013020a08f4183913305b600f42c48325000104160588f670eea44c4009819b0342432483b805f028200e422a88c3024609c42c482bb266902c603e91350622) (ReplayFast.packedGroup 6 0xcc484f407d887210f40ed4077a41610fc036d1b9087a4772033c1cf059900b69d2826a802f004c00b801b250e179c05c802d115e515c0e280ab09020f3c03b835100ce1e1408481df00da4d44034815a80db01b40ad4067802e4a1c00d80771ada00542f3802d038a22bca2b80ab06762b3c1848481079e040c05c8603035a4c9c2e0806726a2083447b93090c76190c71f81a70d5e01f2033c0170bce4a1c00d80b9005a22bca2b80ab038a120403b8351002a0cec5678309079e1e3c03380bc80ef005c2f3802d00360714457945701560cec0a1935101d6163c4ab402d802e006c05c92870c06179c1e283c9079a076498581d7005a117c05d937103020e143c284db015a08040ad402d802e006c00a8077005a034a03bc017078a100ca07860303ae050403b930b0166086c1c540778806005ca0783c50c06075c0a08165081607641e4801b01724a1c2f380150b1a03fa00dc02f0a4202d4554815f0af204dc1e286e70072120200bc013002e100c00a8603046e05740b18077005e03e42bf94810a8e0ba4985827100d60f3c062807b01ba0d341a488db0ee61b8c00d87750df61bdc21f95d9199103761d08f7a818b005c03b823702c605742a3802f0afe0ba4138860301f24c2c1e7806b0806520449280bd84920e847bc4077802e08dc0b189250806515c2ee81ad00ee02f46f980c511824ca404783d50ae502b600a817081530ebc076401780ee004c30185dd02fa02a40178017259a515c94d87f5078a033406e80d9128612040f58173007204dc28786e3053a5474012835305b212c40fa8aa7022e306200bc0a90026177405686e5002e13f40ec93510c4a071200bc107037e004c054802f015a028c08185dd0c0601dc0f180dd023e08443c2858d0ede005c137814a83c74d440a1c58f26f5041e00980a9015a028c08186e50bba180c0e283c503b2174408f88c90f0a12dc31c864111d21dbc11341038bba0f541e68481038902a6009871f015102fe14581068153005403b80bf015103860fa8f9c817f047406940a980ee004c05e80bf016617746f981bf017202a43ba801300ee005408190c30ede1e1205fc077002602f42ee860303b21fd43c781c51bee54c4ace818f0b12557a054c077002602f405c801500ca02ccab380bf015201ec1898f8a817f01dc00985dd017e02e40be86cc817f01dc00980bd0172005405981e3034a16342c788c1274a24a4216825501c24ca205ec5dd0c06050a054c0b3002602a405c807708d202fc05d80bc83c7078ca8e83b927d6534c12682d509d1078e46093a5085a0e0c994824d01c30b5418440bb8bba180c05d845f09b21b940a081810696078a05fc7850ee6081205ec0a90a4902ce0548077002a02cc10d831300264a6c0a085dd0c060384a2b83c502ca0f1c3fa92cd015202e403b817d006a0a34933858d0eea1d743b4894907261a640dc80bf04b63e2c99182ef017a2fda05fcf89236e04cc05f428d8026177403b817d006a4a6c0a080e128ae0f140b280a901724b742c6894904aa096c126838327e509567c58f8d06163e42126d1b91f120c7c8de40e1a8ae0f341e286030bba1fd494d81af09020384463421b8c3a004a0b2d3130a9e0592059c013015202e403b80150165056e3b7814a81670c4c05940ff89de13b425985cb118a052c1898534817302e402f845510664a6a05cc60326a2075c02e83c5260502a600985dd01521e3ca2b81c5017213f431293508173005400980a90f1e0ee42ee81c528ae00bc05c8135097603fc7c4819921ad03fe0d2819b1ea102e6009802f0bba02a40e29457014602b424083d507a200543c783b91552025403b817d035e047c9a8815b0172086c46d80fe843700bc36d40b981de0ee407680a5238102a604a802f0026177403b817d002a0f140ec894304360ee4a7480a9017203b409186da8437076406c83c51286102c017845b0ca205fc05682bb253604dc98985210dc601ec7898f8b1f26131c16c40a9881600bc2ee817d077253a405480b902461b6c07fc6e3034a03fc7c940b9805e02e409b81bf0207040c0d281a11e75040e7c4819f210d02e627e8625253502a60178521016a15e4312813680ef004c1268805015202e420385dd038a120421a9481002a180c10d88f303fa01dc1428102849b52040694249802a0ee41a4877527e5086e27e845503a9002e00580558d26004c357947527121d7414640318f16004a005c00b00620d0401788cf01ae015402f946f049a09048b640d78436479a02ad1a70616466a029c521002500c6005802f0d3e24f489b82548017233c0058053006244440c9940b217900c6185803080a743dc0c9940b214500c601791d7127a09648ac400b8252048c1a0802f0062002c1a1802f23ce469c1248241242a4fa48b683490e360ad4151403180620c2c02a905c80634154029919a801700bc07983410686479c80b905d234e444485e803101120ae4103813b00161feca7380d686870c2c8eb824d23350d0601791cd232e093491f4339805e04da197c32f0672496c183926a86730ca41859250865f48fc914831524690c9619982d886333cf48488311211d0c1678a831120150bae17591c8824b049491e42fda40e0c448fd42ef806a0bbc1978f89062246e2177d1db06223e5a160cf2920860c4482241078582))) (q (ReplayFast.packedGroup 6 0xa540f18181023e0762033cb8f29fa15e411b824f005e05840c6809902ea019c1518bd917ae01245e6409983c653f42bc82010252064404c80f680cf0584012820102ea079c660852f03ce332465d8c0700ce31ba145c73104d6303414583c503020c9a17bc17b02ee2cba179c1cf17690bbe0c990bb21620c1c85342eda1f60c1c88742e983423d0a01ccd2512c600e40bfc42d02fe141210ac21505d20ca4183925e85d348b418a924285c347248e58315238d0b5617490b4858b0c5487a42b19eb23d541948f5a850f3f6c1708fb6843b474c18591c8842b49bc1b19254837f495c938830b2475064610094fd0dc501a60d781ff03ae01a43d88431279a15d2090cbd903ce32fa088c201042903a6074808501d204240df89b9043605d43b9876f2196052c1028813034a066c7ac40e9843606fc01789b90e760b5401781bf0dc608044dc818502c21dcc3b781db0eb2052c0748011001a00dc10e8121022206441738949012a1fca0c8c1d7064d04461e2828681d30b543b7814b03b606443b98175005e06fc3718201030a1ee402580e90dba0c9c1cc82a503fe0f141e8811b056103a636180e90c921adc2e093092b36057408882c505d342a4185909e85ab03fc9c642d1805e1fe432d8134812302440f382748587469c82e82c324f508c63ef881704610b3608581b325650b2e878816d997e073c16c401382da004a164d02d002500960128012821b043400941138226004a163c2cb002505a60b4801285770aec00942818502004a02bc057002508a6114801280df01bc00940c38186004a057c0af002508be1178012857352ac00942b5868a004a13dc27b00250aae1648012854b250c0094237846e004a147c28f00250a8e4948012854315c4009429d8aaa004a14bc2ff00250a563c280128527119c009428d9306004a145d21d002509c64b7801284d72194009425f8676004a12dc4810025095e296801284ab13a4009424f904e004a124d5eb002500160028012848b573c009422792fa004a10bd48f00250846a2b8012841b516c0094203a652004a0a8c15100250806a40801283ff4d4400941eba5ea004a0f1d29b002507660ec801283bf165c00941db8c2e004a0e5c6150025071e2eb8012838b180400941c38c06004a0dfc7d1002506a63e58012834f187c00941918c36004a0c4c6190025060e2ee801282bb0cc416c40b981be06e2036c0b900da0c2c13040f98d52095418f8335238d037e02d80211371024e35b809281b7004c1ce802f034a066c1228f8f21b600e40c4829681b31a5c9d1835d05c5011618a831f1fa5006e009801b0f16036200dc1750026070c0098ccb0bf202540528cbf0abe14bc150842d12864ca40b980cd003607d4664856511461fb4168850f0525006e00d801316de330c65f8095005e055406d8295085a03bc052930112864ca40fa817f23b242bc2a385a3008a3f0c12b915a81b70254150401b8026330c65f852f012a520400d8c0505b2073c16681c9124a0a8206cc0db1992058406c40db85ee004a06cc013117e004c09f80d900664ed43c08603035e25240c4818f01b605245b785dd0af2080c1c240db80264ed40b981a90c06330c3e5858f181a1e8c65f873103060b62062c013012a2f242fd81ab0a420b64258815d01be047c06d80f925364b340f581c9029a332465f85d3018a1634012415d80265204602852105b200bc0ae8129259a515c25a86e3078a0f24172819100150576009852102ba06462c7892882bb004c017812f012e02545e485fb0356148416c850f022f004c258858d0b1e1c246618cbf03ea14bc2e681cf0c99040e0098601078a543a00ac11701a5000e00983d50c3a0054001810301a600bc091845326520c9a081c1cb0007004c00180150b1e001c03d81b51a21000e00980150c3a000c1ef85b307aa1dfc1ed858d0b1e535c1ad9537048600bc3d194452602057408188c305561b8c23081fe820701ec081415d80060f6c3ba876906a90056009861d07aa0054a6b80130b5607140ae858d034e012c3bf878103220d7c5548008834f004c2d983d50f1e075c985818e8323012c3bf87810147034c0f2835e802b004c2c780130b5607144ab858d260216ac0e381fb038a00fc051937b12ae4fb40c8801501a506460c8810303320fcc12f82f483230f541ed875d0eea0e5405481a6820734bc69b830b1a55028e00985ab038e071401f861d07aa1dfc3c0802f1552028c09492e5288a040c025858d06be163c013895726f605e49808d151bde0c446f5411d8b82154c0c840cf8026012c3dc80ce806b034c08e81ff0392085c01a41a79d06349c1888e7e82bf057c0694181a912004a0bec07901a505c60fe88fa82cb07d49124163a1e643f4185910682bf07f40f28bb306be2f344758baa82b71a74031d2ff005e018c1524143ab0e03fe017803d01fd03ce1838f56802b0794009816101e6248c2b88079002a02141a28169028504963ba8124828702340118be3074e4e6c3b08f52824b3d8c0cd8faa822f07943184109864a034a083c2f3024903fe021813681db06940d0819b1f9242cc22a910481d712c417682c681bb06b43c0818d0afa15cc3d787b31dfe1f9a062c52f0ad902f690d92010616482a05dc1f51f8502e68ee830b23a102ce905824f240102b601780868157) (q (ReplayFast.packedGroup 6 0xb640a884b100362f242fd81ab00261ba4287804b009a058466181f50a0622140ba82d9197e05b42e6852f1d46213a026c03f02b5012e02981510036018a009c1610026014c01f802f02ea0132013c1cf04c1004e01780810096004c013808f00b2048c0368411039606243dc8151007e024c06582030fea10b40f987a702c206ea049c02f0102012c0098027011e01640918151007e014c21f832702224b3402f814901ad023e0a8801b064e014c0a8801b00da0adc0098027010200fc1008111259a084413a81030132029a036c013004e012c0408151005e01b404a808f00b2024c19340bd82ea05b2052c151064d024e0a880c4811f01b4017812305c602540a8803f2816078c193406d8026009c025808102a2014c16c802f18820164091805f039e05d4628405f887e410c8e38501239d016621f80588097014c025848f002602040a8802f00be01b404a801b03e64ff400b823b224e2d32036c05302a2018e01f8327288a078a02fc053001a08a2026c47708f218ec31c80110a6e0362025c0810026009c10d8151007e014c025832704020444966809124fe49a4185924a8097020400980270436032409181cb0312054401f802f012a006c0ff87f503e6017c5a6806b0e39009e01f80628027009c0178053007e054406a821b010205841a980c90246004c35187610e8e1c7417180bd06563102009c02f00a600fc0a8818903960354013821b010205841a980c90246037c02581750d4e24f41578013009a025400d81ff04061fd40f9829b007210b403391f2809b054402982d9024205240e7924a802752dc009402780a6054410d80df004e52dc02683270ea60372013c6370c82086c049815100a6037c0ba816101020354047802700da1a9c06e8149014a029c11a809881bb02040a8863700a6023c35386410436024c0c48161005e00fc0e580d5012a006c0f9843f087a016409181ff04061fd401c82a7085a266c033922080db00bc029815101aa086c06f87610e8e029400d843f087a01b48de40a582a2014c16c81210292063404683228127083c149408f807e00bc0b083528103029404786990d2e0544029802f01aa05d43ba809302da020206cc1cb0312003c00684b700a20ab206ac637017305d423b408f811e06a43ae8292811f023c017803f0d5e270c05c8053014a04bc93380928173054402982d90a1e006c5e48ccb188203ac60240a5824602940e181d5040610b40b08646814b054401f817501060aec19340a19882079c5d2409b82c208aa049c2d9043605840ba8775228a01f4059807704c20c440e780e119d1023e047802f01b200fc357866b0cda270c049802f05c61d7401f8095025e3bac21582e507ae1dd40b083b08127014c05c803f005e048c10d877501c601f4099408f805e02540a8805305b200fc2878bc9018a06ac2fd8b6f0d5e19ac4e18c050136045a01fc1cb031200fc0828641011e0584245408f807e04143208639005e04a411186af00b200fc0948223043600bc0298093020a18e432086af0192023c05082cb02e612bc2878151087e029400d8bc901aa3102064c19124c648c419a8fc8814b014c01f8eff020a190410d80a102a216dc047843f014a006c109814881430544094803f043600bc02980930446032477f81050c72190435780a701f210fc047811f014a006c620832701420af406e837d01c903e607c91e6814f49ec932830b2491023e017812900a6024c77f81050c721904357821b0d7e023c111811f012a220413880a7078a10ac96f835f02c205d40c681cc807f0b7c01f81290eea26dc1a0406b847e080a01fc16104360bfc16f811f007e043c3ca815100d6052409f8203081a10b400d81f30f4e005c0ddc01b03e602542878b8f170e266c0dd414980a6047619d8090821f16ec2dc832480d704a410d82ff04460b0406482df007e052408f806b040610b40ba8949021e005c0b5410f825200bc087843f003501ae094821b05fe088c16080c905be00fc0a4818d013e062c035803106be07740f3817516de4c24100863b044a1bda01fc2c104360bfc16f85bb0b72088c094811f00a600bc0ff82cb019203dc01f854d037a051408e94d90a6e061c14781cd06bd0b2e08f81ff00a605441938201296e0242160c2df09164c04321801902ea14da147c293051e3f8a0e6c1cd087e0b0407c85c6839b0bec0e682f506860b2a17dc2fb068605b4827434381f20c2c18f843f1e5a3d540e68bc883230644185831f1f750bfe0a882fe868305d40b085bb0b720a04984836085ff014c16f811f05fe0084962834103aa05d4984434185fe0cee100832685ff014c07482df0b761b8c17f94fd098a2d940a2870702c214da192c54b11ed0bfe16f85b900a61b8c08f805302c2004e19381d90026075216fc2ad079600bc1e9821b08a606b40d783268447014c017848d22ee123c02186270c72071c08281cb0a92088c156c5c100070f340014223835a0f2c1ee88f1055a56d20c8cfdf0622491a04cc0a503ce18c2033c067013205440ba879f012a03bc12b802f16de05841458191039e1e6c16f82230cba473a16fc29b05be10fc926409980ce05d404a8257005e0584137828b0322073c198809885172e0439a8b5e83231e7c1ba86ed169502660b0909f0326067c87986471f5d019e1458067171e) (ReplayFast.packedGroup 6 0x4b7406a803b00be012401780d71382278c01540d7834202641c180a7814e09cc1948315229d017e02f82d481ab4cac065d2dd029503161588167066a0bc487940c381e63d5205fc21f1f3502e618d831f220d016605f805901720c6c7ef40bfa4e6496418f8fd481730c5402c40b79f3e3e7418a8fa08163027c057c1c3034d026604c822c8157002c017808b81160baa024c00b005e0124170830706524752053c25904e50296005802f08e5026604c830706524812050c35706b21004a23409d801603fc23e4099a3f20c548fa40938aee024608581a68117022c183832d1f19022e7c5831b238d02061748f9e80db067c0d29092809707b40d08f4a807f01b4025803f017e05d48a2810b2b0e010c74881a70ede01b601f804b00da3f047e683151fad01b603682f10636496a036d26b063e494201fc04b00da0204045803e80c706240e58062811706240e5809d033e022c031d4450aae138426a80630559022e85e831f21590206040804b00da06943ba82fc81034eec3ba827880db002c0258fc102c201b203ac189039611e423b800f0c7618e44b384b7055901b60fa892280c7011c0a288c72b35013e005852501a64cb4270820d122d012e04e804b00fa013c00581cb0312018c69d92dd117601a416780f700da0624438930d00320034058857502d62574463406d84363f9400580af1fc21e8406981e517c5018e96e83350255013e03e804b05520b6a025c04b00da4e8c0318081234e081c027824b00ea1bdc13391e7288225e49fa80b1217a405c24594530f624c347f3867d2222417416182cf06d604ec04482308103387c031407d82c25702025c04b00db3ecc035c16100d5012e178806300da11ec04e804b028e155c85b819525ba4422036c2f1013a15ec036804b056501b6a2280f680d705d40a3404b8312072c26a804b055a15bc033d301091600649ab4063a5ba018a01fc03f247e3ecc18f9228807f00fc19a830b1f81018e87b81991f65017e02f83150652427202fd0ab060e428202bc07b036a014e1448f42809b013402b8053037e0ca418a922e80a70104029405780a6013402f8057288225d48af82472339015e029805f2882015c0268315047a25d412391a480bf013402b855700be014c0c98063062a4fdc8814063807a0e64886405fa1620c5485d405780a600f40058189255e05d401e800b1d0a07fc03f801903f6231c2694053809a0114029813106160c7c7dc4045808a3f1c178925680a705d4005805302fa3f1a029c4df059e51040fd821b063e351c6a28f1f1eea0a0c02980471e9a078c0c981b71ec22d0c02b86750369015e02381cb031213542e08573036a043c8c1886c80a7137c1679441063e3dd40fd8f1f05063fb400586fd08f23fac164878901a6308c0f8816103ea4a1c5c3404da4c201347ee83110636491493881890332067c88a90c103ee155c023814103f6231a026d261008249c41839245007a013474284fb20bd0136930804124e20c1c922803d005e47a402690c10aae51048b89409048246aa026c04d03264452026c04124e20c1c9fb92448083002c042401b87a60f2c22882688013053c0ac832d063648ba000c00b005e0584038804100ae0574029804d0eea1d840a581bf000200241d980830036080414a82f91791006e0ba83270b46006c0f9806680af095c089832680a70104005802f02c201c40ba815d0d92330c0b681648083002c0ba802f008209ba026c161001600bc06d80490eea46ea024c00b005e08748ef40418016042c14b802f02c201c40ba80ff058e11f4013827a8003002c0ba802f00020c9c00381b504ae006c16c826f03e62e0c0e780aa800307240b08b73001605d4017820102260a5401280e305b209bc090852f0b9a073c0ab8541112e21f40248097023601345b280410ed20004170815d04fe1332026c2d901221b8c1b4404985b24b34131809106d100de08d8227006e002c01781610232061c18e808302de093c0da80e7011a014c0ee8bdc804f01f401387250591009e005801f006e046c013817522ee0cbc01780490cee01343b68644809b18dc030806b02390126005801f006e046c013817522ee0cbc16c92bf005e19ec10a804d127a002c0ba802f05c61c746288049188101363c48cef1992073c02f4027a57e00bc3ae86690eea0e640b082c903d607fca0482e3072e028419e871d03ce0d3a00fc00b02ea0aac017801f0cd619a43ba8107017e015c164812d03d60b643c48cef004e332200fc00b02ea01b4017813501164afc0a5826f009a095c05b80b505720204061892b003e038c0c381b50126023c10c806281270c040789072811f0c7c18a8f428103002c0a5802f02ea09bc03ec0b504ae0c9a036d4410cda052a031cf8d1f8209fc7b54059a4c60bc47e4405385ee2d82026c1c7021645da025c1c703961524156403fa4b60c447eb4021800e0d82009d3090559002e029800b0026008472780b8804300fc029800b288a078c036400b802600bc01f805305b2012c031821b009a01640058095041603ba005c01300c600bc01f805305b2012c10d804d00b2002c0a88149064e0084a52405980fa1dd402c80c880fb01f405987b704c2131c18240638026014c06f93c900c61b8c07494a500db0254052406380a6004c06f93c9012a054419d404b80a6)))) (q (q (ReplayFast.packedGroup 6 0x70c0cd81d503c201ac02e93e880db005404d406184ca2f5401887bd17ad00860b18021016243c2028c00f01b6026401c819b02ba058a01cc0db0071012e00181890396086c0b0817501ae0ab201cc04b010a012c0b080511a4a070c01c4051801e00540308051013101ae849908f060e4242030c00f002a068402f80518ede0002025c04b001e052c3b4805080b705d416b8245000d0146333863f0d5e085c02d404b801e052c3b781070ed204b40f0828d007e1e2400a843d1991010e0e48cc9097232fa01ec0811ead007605c90ff05e243f2007c01d002a05d4021800b03f6018c0f1800f267d00ce00c807f06c1003e02180030312072c10d801d02c205d4007842d03ae00cc03a84d501b100ce0018189039605d48a2866b09aa17044da9308801f010c0e5800b02c205d4007806d2b0d003e021800b039600f400e806302ea07ec0f184df00d6510400a8161009600cc007800d129221ba019c0430312086c0b0817508fa1bf423c877709aa145c3d293b500660e2a025d28f03fe076412a83cf067e2524a9a8acf061202a4126403d807a265a021c161008601440e1804b00c201b64a481d503ae10c47f8406182ea058400e804300da01440e180610096033c0359441002a11f437e889b08f20d6403e80892616217c19f830f03de034a044c07f0152023a03ec10b0c76070c26d84e711924c2429b843126e20752036c1c3019e51040238e110fc211f444d863b00da5134273406d8216501c12d83c52b3e084400340518086070c028806182ea1dbc048914480a3070c216803503ad012e02181c301fe012c216817f03ad012e021802f02ea51040a1809d0c6e025411c8644808705d402582a30086014405a80a480a3005408040438086011c0f1404b802a0c9a00ec01502c206bc0d981ad0362341c00e818d00964cfc00580ff0052018499c404b8b6a16b400a802d00961dbc0d3404b835a06bc0ba9441002a4cfc0178644805b06b40d7800b267d00760d881af02ea51040b0801d013e0b9cac382be803b06c40d683d307b206cc0d7801502ea57941ca875d003a00a40218051005e4cfa00ed44100c20afa00ac16102ea012c0a3806d030a02b4042801d002a00b4062406d80fa012a016c04b030a02b4042801d002a05840ba802d000a0b5c3b48205032e0674036881b1e7e0ca47a2406d92ae4c02016c185015a00741248161124602340b0804b030a05d401681e8809706140568085003a092400a816102ea01b40a5875d0012248c0258087011a0ad42f04087810e43cc18b8f58810f030c18d832d21e1012e0f0881b0096021c0d180c280970674025406d830a02b4042801d049200540b08175288201b43ae93bb024e093c40d8923036a021c04684231349021e837831b1e6d01b60ba9441030a02b4042801d002a058403680471c2211f43bb8087056a0a8428b4087800e4d541fc86d0809715840cb8f4080930bb4882402186520c1c87f401d830a0074043802f010900760b48015030a05840ba82ab010e0084017800700ae042c0d381c3031a1a3c81a83fb06f6043402484f0802b06140b081750016021c00a81690082008400380dd078e0f141e583fb12460c3400e825520c614940da92dd000606240e5816100960e4c46484d5063206940fa8f40809706240e581750eba0b7405b84d5055900760b08015031a027c06e83fb078a0f1c010800b044200741c9875d126d007606e83fb002a00840b0809f0442002c0c28087061a05a41bd818d124605d4003804125ba0e3c831823320fe062c09c80a70ed2561c4f8803f036a0c640e881a51e42012c7a48f411e223d3479f87030d0e1acc18180890039029e00a8161031a0e3c0b481750042001c0c2804125ba1ddc05380be81bb00540c2816108a240d4213818c817f02dc0d0819f017e161a06dc00b0a4900860c28161045e24b40c64015830a05d400a800b084a531c228808507f2008200ac00b0a4a06240ba80db002a0a8414c81df0e824aa400393c91c9e24241fd8361268e07e427940158492002c00a40db8492002c1358015810a03bc00a87fe816f0d8496e8319034a3d1479f830b1e8102c6162816280db01b402940a7813e06341c786fd0eed023e05b808f24060bc4902408f863e0c6c906406d80da206c0ca81a30636439a040cf5b062a3d62036c053016e206c0cb8f5b062a3d5a01ac1610069014e029808f21560c6c85a403582ea00ac05380dd288200d406d83730eca1bf408580b080af04240368080806b00d40ba802b25ba029c06e93f700ad012616384e5016100d60ba802b014e037402494410546093c9438237062600d206ed44103ee0f8420181d281b70ecc1ac40d98b82035e47b82dd0eed023e029808f05e242a2022c04524e23f7418d926081ab0a2c5c240a782c2035c06a82ab0eca035c06a82ab014e012401593f702ea51040c680170ee606140fb83590152045406940d7805605d4085894908f10356053802b02ea25241cd40a7805605d4021917708fa18ec98480cf02c2029c27381c30319029e0d7818c809300ac9fb81750672010c23e863b261245dc024802f026a033c03288f109ce07140ed801f8c4e007a024c57b2b6218dc04e402b8196035401783992bce00ec015809525ba012402f81a101324f3c05389c08057020c97995e70732) (q (ReplayFast.packedGroup 6 0x4400d80030eda05840ba83b504d6248c0118013043200540c98f408047002c491818d044e01940c78d3126e209f406081f5004500967a2830b1e7d008e03d8fc51e823eb478b853d036e035200dc00902c206bc0d6933f076a063499c401180121d843ba81610022013400589230046004c00d8014804700240b0817500460ecc319930f002e54da011c00712ae005c9c0401b82c200243b6805b0eea1dcc00880c90016248c0ba817900360ed401883b3000e005c1af401b8012002c0b0892302f6006c1db80230485006e0058161124605ec0ba8023000d005687f8f57066a43c2009c56105ea0c7c1858f548023341c031400f8312072c4a4818d08fa11e40d7863b09aa004a004c015004a072c007802d00124ccc48b40098066009410d800b00360044004810b02c205d402584d911c2005c04f4033805a07f40f880250436002c00d800f0dd2004400a81611246072c2878175267e2da499985f303ea14bc0b9804b0aca12bc3a488a2805b009400580d2801f0584012800b124607d40ba8161002a00240128039006600b4020800f1f3900b6012800b002a034c48b81fd0cae332a007c025001605d40b08015001200e40078011005a072c3cf827701a607c448b81fd00762dba020c161001e0094005821b001200440ba8015007200b402087a10f3e09dc49181cb087a066c0e080d303e2227c48b8b6f112603d4a7d8042808303b4905403b81f61154037403382c2003c0128009002205d400a8039034a481419a91f4805b00cc01640398006072c005810b25ba01a4980848b267e00640068643035a231c29b84d9055900ce92e8335245500b6016925d1f8648240cd9101255e00ec12e915a805b4e945b98f831fb209447d24011802a0584012800b12461d74ae08055053a0044016827701760054012800b0eba015414e801104ee0584ae0892303ea0694904402d80820092008c9b7002205cc012800902c2005401c8033005a12bc00589230a1e042c0ba804904aa033400b805700a20a7a02bc1f103fa2da4028c1f5154d012604f88e1267d00463b480250012005401c8033005a135c14681cb002203ec3ae8055053a05840048025002a002c491810b02ea4cfc10888c7089e18ac0af40118ed2009400480150eba015401684d7051a000c0e582cd053a002c008801900fe0d8412f80a302c20094ae0821b001e04940d280b2806705840128003001605d42db85bb261214dc1408011006500e60b08009004a000c005801502ea136401c802d8396042c01682ac807316ec9848537050200644198360804b00943b780490012042c012876f02c200e402880af0319014601280510d32003c3b780090372024a028c00f02c20094ae0808503c21d7400a8051262a0ebc1d68c6a80a3003c042801508560a1406980c7011500e601c8085004a1dbc024c015000100e60b080252b82003c043819b03c1009600780250056015c062402582c2003c5b98025006a0082012c00f02c22dcc0cd80988013003c0b0800900920094028818900722dcc02bc19b0409014600481611fce0144024802502c200249d2817500ae06bc0e1813c80af0e5c0468ca302ee2f72028c003019d012696e80088073058400488f90ff205d40c181892a6e0b4402b402582c20094ae08008804b0024007816102ea0094062800b0436072c0c48003003604f2012c00902c22dca004c025001e00e4004804903ea43c2024c05101b600e400780090ede0124030843d002a02f2012c00f0072036c004806100a21dbc02480870eba00540b0817512460094017805d00da01ac1d2843b072e327464b81cf21b101b60128cb5197a2dac0e7815520d9018687490e7060e439202ec161004a05d4a9b93e88013014406d8039002a058402e806100da002403980d080d7003c3b78161124601d40ba893d2816049c23683af00d501d60f08107087602aa039c76f0eba1da4007817902f601e402d81f3166a2c9c0188397166e502c3de8106801301b403080510eba00e4007817500e601e40048585000d01ce3b7801502c201ca036c0510ede00540b0806d00e70004491406d82ea05e40bd806d00120bcc5ec400980a2003c06d875d0ede017403981e1020e00240ce843b0ac202ac0848fbc80e70144030805d0ede1d743b480db0072003c00a8175010a020c01782a50b460bbc1e78561014202a403b406d82f2018402e803900da070c37f406d82ea2f640e781f31659018602e80510ede1d743b480db0072003c0b08175052a2d94012817917b201b40e7826517aa01841cb862b020e1c04a059497175901b6028876f01b60a540ba8161004a05e45ec876916ca1d7401c800f00e609945ea85cf00d901ce007875d02c2009403c814d0ede0a540ba817917b214bc35485cd0a82225c43a807500e60cc419b407980f215848fa8197213901e68ff8197214d01b629786a9072e18ac0368541112e21d403a940b030101d60f08009033a15840a9406d829a060202ec0510ede1d743b486a901b600e400a816102ea017414a8b65004a05e447d8bd917822f2c315852f039e17340368897097215044a78baa80db21d443e806d15820ccc03c833680db08041088b95012e12c43994025804a248a02ec05101b600e4007806d00ba1da4007801502ea05340cb829103c202841e782a480bb) (ReplayFast.packedGroup 4 0x840c9805e800b000c004877502c2052c00c807100121dd43b68003002a0a1c00980c502c205d400b83b7076a0014124892302f205ec5ec8bbb0e2a2ea200bc0090eea000c00980c502c2052c9d2801b002e4c0200dc00300121dcc14a82428033002400187750296004c062802f02c24e9400493010f6207fc00b83b5011a248a00bc0090ec205840ba8923267e005c1d9832112ae060200bc1710f05005600180090eea004c0cc80c48027000c00487750195004600180090eea002c00180090eea1d8402681611246158403d8fbc801f000c00487750069002e00e803c8007003c0b0930102ea003400c81890396000c5b9801100ce004c15684d9118e002c96e806909a5004e0ba800f02c24c045b9800b035a54dc00d4011a602003409e81b3035a06c41c895370051003e00580850022004c027800f02ea07ec0f1800b0485003e004816102ea0ed400782488027002c0088013049e005c08040138022072c00580090eda1d843ba816102ea0134009933f124200541d9842d03ae0e0c0118025210a42ac1298f4080470a440fe82d2802b248c00a8023004a055401681fd16e21cd45ad402d95721cd45564025804a0c4418f90a08047008c8558f41066a4272011c19f1f8a14f47d64015853e07c406a401380121d843ba804d0016))) (q (ReplayFast.packedGroup 2 0x2c0cc81790ac23f143c4826d1595003600680472602004e02981930015001e0178137013a01c400f40058002000c0048773055605840ba859504124d1c32e810b09e20a5c0428037004d00060028085000e00243b98000800f001400180090eea05840ba83b70106001c07e816f049d001e015800716e6) (q (ReplayFast.packedGroup 1 0x1400388a90fc2003c0094007800a000400180090ee61db43b0877502c205d408581a7052e070c0078007001a226c146803f028e248c0088059008a) (ReplayFast.packedGroup 0 0x1000600243ba816102ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38092 : (runProg 6 (evenMask 217) (s38092,get4 s38092 0) p38092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h76 h80 h100 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z6954,(R u1 Z5 1)⟩,⟨(R u16 (R u12 Z796 12) 16),Z4426,Z7696,(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6292,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3679,Z7214,(R (R Z190 u84 84) u100 100)⟩,⟨Z1111,Z4668,Z7838,Z1111⟩,⟨Z1765,(R (R Z5643 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6498,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3875,Z7366,(R u16 Z361 16)⟩,⟨Z1229,(R (R Z4855 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u39 Z1996 39),(R (R Z5871 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2893,Z6684,Z2893,Z2893⟩⟩,⟨⟨Z551,Z4167,Z7570,Z551⟩,⟨Z1393,Z5172,Z1393,Z1393⟩,⟨Z2231,Z6106,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6813,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,Z7054,(R u65 Z29 65)⟩,⟨(R Z930 u84 84),Z4487,Z7728,(R Z930 u84 84)⟩,⟨(R u29 Z1569 29),Z5502,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6384,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z3719,Z7251,Z270⟩,⟨Z1134,(R (R Z4720 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6534,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z385,Z3980,Z7490,Z385⟩,⟨Z1304,Z5058,Z1304,Z1304⟩,⟨Z2071,Z5982,Z2071,Z2071⟩,⟨(R u124 Z2973 124),Z6731,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4203,Z7607,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u20 Z1415 20),Z5226,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2308 45),Z6148,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3216,Z6833,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7106,(R u65 Z67 65)⟩,⟨(R u20 Z990 20),Z4536,Z7755,(R u20 Z990 20)⟩,⟨Z1628,(R (R Z5538 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u113 Z2511 113),Z6420,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z294,Z3767,Z7281,Z294⟩,⟨Z1165,Z4773,Z1165,Z1165⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨Z2731,Z6572,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4016,Z7511,(R u65 Z434 65)⟩,⟨Z1341,Z5097,Z1341,Z1341⟩,⟨(R Z2158 u44 44),Z6018,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3030 124),Z6755,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4235,Z7639,(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),Z5259,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6194,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3280,Z6851,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z7163,(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),(R Z4584 u100 100),Z7785,(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6456,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z334,Z3830,Z7340,Z334⟩,⟨Z1196,(R Z4816 u100 100),Z1196,Z1196⟩,⟨Z1963,(R (R Z5807 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z6620,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z495,Z4124,Z7538,Z495⟩,⟨Z1368,Z5132,Z1368,Z1368⟩,⟨Z2209,Z6058,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6777,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4334,Z7662,(R u16 Z780 16)⟩,⟨(R u93 Z1498 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6244,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,Z6874,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3460,Z6974,(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4443,Z7701,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5464 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z6356,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,Z7230,(R u1 Z195 1)⟩,⟨Z1118,Z4691,Z1118,Z1118⟩,⟨Z1811,(R (R Z5649 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2587 49),Z6510,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z365,Z3879,Z7372,Z365⟩,⟨(R Z1248 u84 84),Z4869,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u39 Z2001 39),Z5956,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2928 113),Z6700,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4174 u56 56) u120 120),Z7578,(R Z559 u76 76)⟩,⟨Z1400,Z5181,Z1400,Z1400⟩,⟨(R u108 Z2269 108),Z6120,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3169,Z6818,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7083,(R u65 Z34 65)⟩,⟨Z934,Z4507,Z7736,Z934⟩,⟨(R u93 Z1583 93),(R Z5511 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z6394,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z281,Z3735,Z7257,Z281⟩,⟨Z1140,Z4754,Z1140,Z1140⟩,⟨(R Z1840 u44 44),Z5701,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,Z6540,Z2628,Z2628⟩⟩,⟨⟨Z392,Z3991,Z7496,Z392⟩,⟨Z1311,Z5062,Z1311,Z1311⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5990,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2985 124),Z6736,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4211,Z7620,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1424 20),Z5235,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3234,Z6837,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,Z7114,(R u65 Z71 65)⟩,⟨(R u20 Z994 20),Z4546,Z7759,(R u20 Z994 20)⟩,⟨Z1647,Z5554,Z1647,Z1647⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z298,Z3793,Z7308,Z298⟩,⟨Z1171,(R (R Z4780 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1945,(R (R Z5748 u56 56) u120 120),Z1945,Z1945⟩,⟨(R Z2755 u56 56),Z6584,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4030,Z7517,(R u65 Z447 65)⟩,⟨Z1347,Z5104,Z1347,Z1347⟩,⟨(R u108 Z2164 108),Z6026,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3035 124),Z6760,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z722,(R (R Z4240 u56 56) u120 120),Z7644,Z722⟩,⟨(R u93 Z1486 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6204,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3294,Z6855,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7174,(R u65 Z127 65)⟩,⟨Z1042,Z4599,Z7790,Z1042⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6464,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3847,Z7345,(R Z348 u103 103)⟩,⟨Z1200,Z4827,Z1200,Z1200⟩,⟨Z1969,(R (R Z5839 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2787,Z6656,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u76 76),Z4142,Z7544,(R Z506 u76 76)⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨(R Z2213 u44 44),Z6066,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6795,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z4355 u56 56) u120 120),Z7676,(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z6254,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,Z6880,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7004,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4454 u56 56) u120 120),Z7708,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2455 16),Z6365,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,Z7239,(R u65 Z232 65)⟩,⟨Z1122,(R (R Z4696 u56 56) u120 120),Z1122,Z1122⟩,⟨(R Z1815 u100 100),Z5662,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2591 49),Z6518,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z369,Z3883,Z7383,Z369⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z4885 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z2031 39),Z5964,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2946,Z6714,Z2946,Z2946⟩⟩,⟨⟨(R Z563 u76 76),Z4183,Z7585,(R Z563 u76 76)⟩,⟨Z1407,Z5192,Z1407,Z1407⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6128,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3182,Z6823,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,Z7087,(R u1 Z42 1)⟩,⟨Z962,Z4519,Z7740,Z962⟩,⟨(R u93 Z1593 93),Z5523,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),Z6404,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z286,Z3756,Z7263,Z286⟩,⟨Z1145,Z4759,Z1145,Z1145⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2681,Z6552,Z2681,Z2681⟩⟩,⟨⟨(R Z401 u80 80),Z3998,Z7501,(R Z401 u80 80)⟩,⟨Z1323,Z5068,Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z5998,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z6742,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4219,Z7625,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,(R (R Z5243 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6172,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3259,Z6842,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,Z7131,(R u1 Z92 1)⟩,⟨(R u20 Z998 20),Z4552,Z7771,(R u20 Z998 20)⟩,⟨(R Z1655 u80 80),(R (R Z5568 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),Z6440,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3810,Z7315,(R u39 Z309 39)⟩,⟨Z1177,Z4800,Z1177,Z1177⟩,⟨Z1949,(R (R (R Z5770 u56 56) u100 100) u120 120),Z1949,Z1949⟩,⟨(R Z2760 u56 56),Z6596,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z465,(R (R Z4036 u56 56) u120 120),Z7523,Z465⟩,⟨Z1353,(R Z5117 u100 100),Z1353,Z1353⟩,⟨(R u108 Z2174 108),Z6034,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 Z3080 124),Z6767,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z767,Z4251,Z7651,Z767⟩,⟨(R u93 Z1490 93),Z5279,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6216,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3302 124),Z6860,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z7180,Z139⟩,⟨(R u93 Z1076 93),(R (R Z4608 u56 56) u120 120),Z7806,(R u93 Z1076 93)⟩,⟨Z1736,(R Z5610 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6476,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3854,Z7353,(R Z352 u103 103)⟩,⟨Z1204,(R (R Z4834 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1974,(R (R Z5849 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2828,Z6664,Z2828,Z2828⟩⟩,⟨⟨(R Z511 u76 76),(R Z4150 u100 100),Z7555,(R Z511 u76 76)⟩,⟨Z1383,Z5147,Z1383,Z1383⟩,⟨(R u108 Z2218 108),Z6078,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3096 124),Z6801,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4382 u100 100),Z7684,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1507 29),Z5436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6264,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,Z6889,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7027,(R u65 Z25 65)⟩,⟨Z908,Z4470,Z7720,Z908⟩,⟨(R u29 Z1565 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2472 108),Z6370,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z263,Z3713,Z7244,Z263⟩,⟨Z1128,(R (R Z4716 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1822,Z5675,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6526,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3888,Z7391,(R u16 Z373 16)⟩,⟨(R u93 Z1281 93),Z4897,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2037 39),Z5974,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2968 u60 60),Z6723,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4188,Z7599,(R u16 (R u12 Z570 12) 16)⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6136,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3207,Z6828,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z7092,(R u65 Z63 65)⟩,⟨(R Z984 u84 84),Z4528,Z7745,(R Z984 u84 84)⟩,⟨(R u16 Z1623 16),Z5531,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2507 113),Z6412,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3761,Z7268,Z290⟩,⟨Z1154,Z4767,Z1154,Z1154⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6564,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z4008,Z7506,Z406⟩,⟨Z1330,Z5091,Z1330,Z1330⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R Z3023 u60 60),Z6750,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z688,Z4228,Z7634,Z688⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5254 u56 56) u120 120),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3264,Z6846,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7148,(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),(R (R (R Z4573 u56 56) u100 100) u120 120),Z7775,(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5579,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z3816,Z7333,Z328⟩,⟨Z1184,(R (R Z4809 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1954,(R (R (R Z5785 u56 56) u100 100) u120 120),Z1954,Z1954⟩,⟨Z2779,Z6610,Z2779,Z2779⟩⟩,⟨⟨Z476,Z4047,Z7534,Z476⟩,⟨Z1357,Z5126,Z1357,Z1357⟩,⟨(R u108 Z2178 108),Z6050,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6771,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4327,Z7656,(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6232,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u120 120),Z6870,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3672,Z7204,(R u12 Z159 12)⟩,⟨Z1091,(R (R Z4657 u56 56) u120 120),Z7811,Z1091⟩,⟨(R Z1760 u100 100),(R (R Z5621 u56 56) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2558 113),Z6488,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3866,Z7358,Z356⟩,⟨(R u20 Z1212 20),(R Z4849 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1983 39),Z5862,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6674,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4156,Z7560,(R u12 Z519 12)⟩,⟨Z1388,Z5158,Z1388,Z1388⟩,⟨(R u108 Z2223 108),Z6086,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3105,Z6806,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4406 u56 56) u120 120),Z7691,(R u16 Z792 16)⟩,⟨(R u93 Z1527 93),Z5445,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6276,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3382,Z6900,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,Z6963,(R u1 Z6 1)⟩,⟨(R u16 Z797 16),Z4427,Z7697,(R u16 Z797 16)⟩,⟨(R u93 Z1532 93),Z5459,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6350,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3680,Z7216,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1114,Z4670,Z7844,Z1114⟩,⟨(R u39 Z1770 39),Z5645,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),Z6500,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3876,Z7368,(R u16 Z362 16)⟩,⟨Z1230,Z4857,Z1230,Z1230⟩,⟨(R u39 Z1998 39),Z5922,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u49 Z2895 49),Z6688,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,Z4168,Z7572,Z555⟩,⟨Z1394,(R (R Z5174 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2232,Z6108,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6814,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,Z7058,(R u65 Z30 65)⟩,⟨(R Z931 u84 84),Z4494,Z7729,(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6386,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z275,Z3721,Z7252,Z275⟩,⟨Z1135,Z4731,Z1135,Z1135⟩,⟨Z1831,(R (R Z5694 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6535,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3982,Z7492,Z386⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5984,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z6732,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4206,Z7608,(R u12 Z579 12)⟩,⟨(R u12 Z1416 12),Z5229,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2310 45),Z6150,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3228,Z6834,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,Z7108,(R u65 Z68 65)⟩,⟨(R u20 Z991 20),(R (R Z4538 u56 56) u120 120),Z7756,(R u20 Z991 20)⟩,⟨Z1637,Z5540,Z1637,Z1637⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z295,Z3771,Z7285,Z295⟩,⟨Z1167,(R Z4774 u100 100),Z1167,Z1167⟩,⟨Z1940,(R (R Z5739 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2734,Z6578,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4022,Z7513,(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5098 u56 56) u120 120),Z1343,Z1343⟩,⟨(R Z2159 u44 44),Z6020,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3031 124),Z6756,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4236,Z7641,(R Z719 u80 80)⟩,⟨(R u29 Z1483 29),Z5261,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6198,Z2329,Z2329⟩,⟨(R (R Z3289 u56 56) u60 60),Z6852,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z7165,(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),(R Z4587 u100 100),Z7786,(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5594 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3842,Z7341,Z340⟩,⟨Z1197,Z4817,Z1197,Z1197⟩,⟨Z1966,(R (R Z5812 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z6624,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z502,Z4132,Z7540,Z502⟩,⟨Z1369,(R (R Z5134 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z6060,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3089 124),Z6778,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4336,Z7663,(R u16 Z781 16)⟩,⟨(R u93 Z1499 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6246,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3321,Z6876,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z6983,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4446,Z7704,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),(R (R (R Z5469 u56 56) u100 100) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3686,Z7233,(R u65 Z221 65)⟩,⟨Z1119,(R (R Z4693 u56 56) u120 120),Z1119,Z1119⟩,⟨(R (R Z1812 u100 100) u103 103),Z5654,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2588 49),Z6512,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3880,Z7373,Z366⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4872 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2002 39),Z5958,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4175 u56 56) u120 120),Z7582,(R Z560 u76 76)⟩,⟨Z1402,(R (R Z5183 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6122,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3175,Z6819,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z7084,Z35⟩,⟨Z936,(R Z4514 u100 100),Z7737,Z936⟩,⟨(R u93 Z1590 93),Z5512,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6398,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3737,Z7259,Z282⟩,⟨Z1142,Z4755,Z1142,Z1142⟩,⟨(R Z1842 u44 44),(R (R Z5703 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u20 Z2644 20),Z6546,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z395,Z3994,Z7497,Z395⟩,⟨Z1316,(R Z5063 u100 100),Z1316,Z1316⟩,⟨(R (R Z2082 u100 100) u120 120),Z5992,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u124 Z2987 124),Z6737,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4212,Z7621,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1425 12),Z5236,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),Z6164,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3235,Z6838,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7117,Z88⟩,⟨(R u20 Z995 20),Z4547,Z7762,(R u20 Z995 20)⟩,⟨Z1650,(R (R Z5555 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z299,Z3794,Z7311,Z299⟩,⟨Z1172,Z4782,Z1172,Z1172⟩,⟨Z1946,(R (R Z5749 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2756 u56 56),Z6586,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z455,Z4032,Z7518,Z455⟩,⟨Z1348,Z5106,Z1348,Z1348⟩,⟨(R u108 Z2165 108),Z6028,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3044,Z6761,Z3044,Z3044⟩⟩,⟨⟨Z724,Z4246,Z7646,Z724⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6210,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3296 124),Z6857,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7177,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),Z4604,Z7803,(R u29 Z1044 29)⟩,⟨Z1723,(R (R Z5604 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6470,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3848,Z7348,(R Z349 u103 103)⟩,⟨Z1201,Z4829,Z1201,Z1201⟩,⟨Z1971,(R (R Z5843 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u39 Z2801 39),Z6658,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z507 u76 76),Z4146,Z7545,(R Z507 u76 76)⟩,⟨Z1380,Z5142,Z1380,Z1380⟩,⟨(R Z2214 u44 44),Z6068,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3093 124),Z6797,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4356 u56 56) u120 120),Z7677,(R u16 Z785 16)⟩,⟨(R u29 Z1504 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6256,Z2382,Z2382⟩,⟨Z3333,Z6881,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7011,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4455 u56 56) u120 120),Z7711,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u44 44),Z6366,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,Z7240,(R u65 Z233 65)⟩,⟨Z1124,(R (R Z4713 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z1817 u103 103),(R Z5666 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3884,Z7384,(R u16 Z370 16)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4890 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z2032 39),Z5966,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2952,Z6719,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4184,Z7587,(R u16 (R u12 Z566 12) 16)⟩,⟨Z1408,Z5208,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6130,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,Z6824,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,Z7089,(R u1 Z44 1)⟩,⟨Z979,Z4520,Z7742,Z979⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2503 49),Z6406,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z287,Z3758,Z7264,Z287⟩,⟨Z1146,Z4761,Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5718,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6554,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3999,Z7502,(R Z403 u80 80)⟩,⟨Z1327,(R (R Z5069 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6000,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3011,Z6743,Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4220,Z7626,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1443 124),Z5247,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z6178,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,Z6843,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7139,(R u1 Z100 1)⟩,⟨(R u20 Z999 20),(R Z4556 u100 100),Z7772,(R u20 Z999 20)⟩,⟨(R Z1656 u80 80),(R (R Z5573 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2521 113),Z6442,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3811,Z7320,(R u39 Z310 39)⟩,⟨Z1179,Z4802,Z1179,Z1179⟩,⟨Z1950,(R (R (R Z5775 u56 56) u100 100) u120 120),Z1950,Z1950⟩,⟨Z2769,Z6600,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z471 12),Z4042,Z7525,(R u12 Z471 12)⟩,⟨Z1354,Z5121,Z1354,Z1354⟩,⟨(R u108 Z2175 108),Z6036,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6768,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4252,Z7652,(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6218,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3303 124),Z6861,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨Z141,Z3654,Z7182,Z141⟩,⟨(R u93 Z1077 93),Z4615,Z7807,(R u93 Z1077 93)⟩,⟨Z1755,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6478,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3855,Z7354,Z353⟩,⟨(R u20 Z1206 20),Z4838,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,(R (R Z5853 u56 56) u120 120),Z1975,Z1975⟩,⟨Z2831,Z6666,Z2831,Z2831⟩⟩,⟨⟨Z512,(R Z4151 u100 100),Z7556,Z512⟩,⟨Z1384,(R Z5148 u100 100),Z1384,Z1384⟩,⟨(R u108 Z2219 108),Z6080,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6803,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4384 u100 100),Z7687,(R u16 (R u12 Z789 12) 16)⟩,⟨(R u29 Z1508 29),Z5438,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6270,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z7033,(R u65 Z26 65)⟩,⟨Z926,Z4471,Z7722,Z926⟩,⟨(R u29 Z1566 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2473 108),Z6378,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z267,Z3715,Z7245,Z267⟩,⟨Z1131,(R (R Z4717 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1824,(R (R Z5676 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6528,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z380,(R (R Z3958 u56 56) u120 120),Z7393,Z380⟩,⟨(R u93 Z1286 93),(R (R Z4899 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2039 39),Z5976,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2969 u60 60),Z6725,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4195,Z7600,(R u16 (R u12 Z571 12) 16)⟩,⟨Z1412,(R (R Z5218 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6138,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3208,Z6829,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,Z7093,(R u65 Z64 65)⟩,⟨(R Z985 u84 84),Z4530,Z7746,(R Z985 u84 84)⟩,⟨Z1624,Z5533,Z1624,Z1624⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3762,Z7270,Z291⟩,⟨Z1155,Z4770,Z1155,Z1155⟩,⟨Z1930,Z5724,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z6565,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4010 u100 100),Z7507,(R u1 Z408 1)⟩,⟨Z1333,Z5093,Z1333,Z1333⟩,⟨Z2146,Z6012,Z2146,Z2146⟩,⟨Z3025,Z6752,Z3025,Z3025⟩⟩,⟨⟨Z689,Z4230,Z7635,Z689⟩,⟨(R u29 Z1470 29),Z5256,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6186,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3267,Z6847,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7151,(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),(R (R (R Z4575 u56 56) u100 100) u120 120),Z7782,(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6450,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,Z3817,Z7335,Z329⟩,⟨Z1190,Z4811,Z1190,Z1190⟩,⟨Z1957,(R Z5788 u100 100),Z1957,Z1957⟩,⟨Z2780,Z6612,Z2780,Z2780⟩⟩,⟨⟨Z478,Z4048,Z7535,Z478⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨Z2182,Z6052,Z2182,Z2182⟩,⟨(R u124 Z3085 124),Z6773,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z776,Z4328,Z7657,Z776⟩,⟨(R u93 Z1495 93),Z5298,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6238,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,Z6871,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3674,Z7206,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1095,(R (R Z4659 u56 56) u120 120),Z7833,Z1095⟩,⟨(R Z1761 u100 100),Z5632,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2574,Z6492,Z2574,Z2574⟩⟩,⟨⟨Z357,Z3868,Z7361,Z357⟩,⟨(R u20 Z1213 20),Z4850,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1984 39),(R (R Z5864 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6676,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4162,Z7563,(R u12 Z522 12)⟩,⟨Z1389,Z5159,Z1389,Z1389⟩,⟨(R u108 Z2224 108),Z6088,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6807,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4407 u56 56) u120 120),Z7692,(R u16 Z793 16)⟩,⟨(R u93 Z1528 93),Z5449,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6278,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3385,Z6909,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3456,Z6971,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4431 u100 100),Z7699,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6352,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3682,Z7218,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1116,(R (R Z4679 u56 56) u120 120),Z7845,Z1116⟩,⟨Z1774,Z5646,Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z6502,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,Z3877,Z7369,Z363⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨(R u39 Z1999 39),Z5930,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2921 113),Z6692,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4170,Z7576,Z556⟩,⟨Z1395,Z5177,Z1395,Z1395⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6815,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,Z7059,(R u65 Z31 65)⟩,⟨(R Z932 u84 84),(R (R Z4498 u56 56) u120 120),Z7733,(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6388,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3722,Z7253,Z276⟩,⟨Z1137,Z4751,Z1137,Z1137⟩,⟨Z1834,(R (R Z5698 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,Z3983,Z7493,Z389⟩,⟨Z1309,Z5060,Z1309,Z1309⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5986,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2983 124),Z6734,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4207,Z7610,(R u16 (R u12 Z582 12) 16)⟩,⟨(R u12 Z1419 12),(R (R Z5231 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),Z6152,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3229,Z6835,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,Z7109,(R u65 Z69 65)⟩,⟨(R u20 Z992 20),(R (R Z4539 u56 56) u120 120),Z7757,(R u20 Z992 20)⟩,⟨Z1641,(R (R (R Z5547 u56 56) u100 100) u120 120),Z1641,Z1641⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z296,Z3773,Z7286,Z296⟩,⟨Z1169,Z4775,Z1169,Z1169⟩,⟨Z1941,Z5741,Z1941,Z1941⟩,⟨Z2742,Z6580,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z441 65),Z4023,Z7514,(R u65 Z441 65)⟩,⟨Z1344,Z5100,Z1344,Z1344⟩,⟨(R Z2160 u44 44),Z6022,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3032 124),Z6758,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4238 u56 56) u120 120),Z7642,(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),Z5262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3291 124),Z6853,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z7166,(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),Z4595,Z7787,(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5599,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6460,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z343,Z3843,Z7343,Z343⟩,⟨Z1198,Z4821,Z1198,Z1198⟩,⟨Z1967,(R (R Z5813 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2785,Z6628,Z2785,Z2785⟩⟩,⟨⟨Z503,Z4136,Z7542,Z503⟩,⟨Z1370,(R Z5138 u100 100),Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z6062,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6793,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4343,Z7666,(R u16 (R u12 Z782 12) 16)⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z6248,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z6877,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z6984,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4447,Z7706,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u16 Z2445 16),Z6360,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,Z7234,(R u65 Z226 65)⟩,⟨Z1120,(R (R Z4694 u56 56) u120 120),Z1120,Z1120⟩,⟨(R (R Z1813 u100 100) u103 103),Z5658,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2589 49),Z6514,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3881,Z7375,(R u16 Z367 16)⟩,⟨(R (R Z1250 u84 84) u120 120),Z4874,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2003 39),Z5960,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2934 113),Z6708,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4176 u56 56) u120 120),Z7583,(R Z561 u76 76)⟩,⟨Z1403,(R (R Z5188 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6124,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3176,Z6820,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7085,(R u1 Z36 1)⟩,⟨(R u20 Z941 20),(R Z4516 u100 100),Z7738,(R u20 Z941 20)⟩,⟨(R u93 Z1591 93),Z5516,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z6400,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z284,Z3738,Z7260,Z284⟩,⟨Z1143,Z4756,Z1143,Z1143⟩,⟨(R Z1844 u44 44),(R (R Z5704 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6548,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z398,Z3995,Z7498,Z398⟩,⟨Z1321,Z5064,Z1321,Z1321⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u124 Z2988 124),Z6738,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4215 u100 100),Z7622,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5238,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2317 109),Z6168,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z6839,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z7123,(R u1 Z90 1)⟩,⟨(R u20 Z996 20),Z4548,Z7765,(R u20 Z996 20)⟩,⟨(R Z1653 u80 80),Z5557,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3795,Z7312,Z300⟩,⟨Z1173,Z4783,Z1173,Z1173⟩,⟨Z1947,Z5752,Z1947,Z1947⟩,⟨(R Z2757 u56 56),Z6588,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4034 u56 56) u120 120),Z7521,Z459⟩,⟨Z1349,(R (R Z5111 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u108 Z2166 108),Z6030,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3051,Z6762,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z729 16),Z4247,Z7647,(R u16 Z729 16)⟩,⟨(R u93 Z1488 93),Z5267,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6212,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3297 124),Z6858,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7178,(R u65 Z129 65)⟩,⟨(R u29 Z1050 29),(R (R Z4606 u56 56) u120 120),Z7804,(R u29 Z1050 29)⟩,⟨Z1733,Z5606,Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6472,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3850,Z7349,(R Z350 u103 103)⟩,⟨(R u20 Z1202 20),Z4831,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1972,Z5846,Z1972,Z1972⟩,⟨(R u39 Z2807 39),Z6660,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z508 u76 76),Z4147,Z7552,(R Z508 u76 76)⟩,⟨Z1381,Z5143,Z1381,Z1381⟩,⟨Z2215,Z6070,Z2215,Z2215⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6798,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u16 Z786 16),Z4371,Z7680,(R u16 Z786 16)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6258,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3335,Z6883,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7012,(R u65 Z23 65)⟩,⟨Z883,Z4463,Z7718,Z883⟩,⟨(R u29 Z1557 29),Z5480,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2466 108),Z6367,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z244,Z3710,Z7242,Z244⟩,⟨Z1125,(R (R Z4714 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1819,(R (R (R Z5668 u56 56) u100 100) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6522,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3885,Z7386,(R u16 Z371 16)⟩,⟨Z1254,(R (R Z4894 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u39 Z2034 39),Z5968,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2965,Z6720,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z567 12),Z4186,Z7591,(R u12 Z567 12)⟩,⟨Z1409,Z5211,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6132,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3205,Z6825,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,Z7090,(R u1 Z45 1)⟩,⟨Z980,Z4526,Z7743,Z980⟩,⟨(R u93 Z1595 93),Z5527,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z6408,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z288,Z3759,Z7266,Z288⟩,⟨Z1147,Z4763,Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5719,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6556,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4006,Z7503,(R Z404 u80 80)⟩,⟨Z1328,Z5071,Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨Z671,Z4226,Z7629,Z671⟩,⟨(R u124 Z1446 124),Z5249,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6180,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,Z6844,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7140,(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),(R Z4562 u100 100),Z7773,(R u20 Z1000 20)⟩,⟨(R Z1657 u80 80),Z5576,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z320 39),Z3813,Z7327,(R u39 Z320 39)⟩,⟨Z1180,Z4804,Z1180,Z1180⟩,⟨Z1951,(R (R (R Z5779 u56 56) u100 100) u120 120),Z1951,Z1951⟩,⟨Z2770,Z6606,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z472 12),Z4043,Z7531,(R u12 Z472 12)⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨(R u108 Z2176 108),Z6046,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3082 124),Z6769,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4314,Z7654,(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5283,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6224,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3306,Z6862,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3656,Z7183,(R u20 Z157 20)⟩,⟨(R u93 Z1082 93),Z4619,Z7808,(R u93 Z1082 93)⟩,⟨Z1756,(R Z5616 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6480,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3856,Z7356,Z354⟩,⟨(R u20 Z1207 20),Z4844,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1976,(R (R Z5858 u56 56) u120 120),Z1976,Z1976⟩,⟨(R (R Z2834 u103 103) u120 120),Z6668,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4152 u100 100),Z7557,(R u12 Z513 12)⟩,⟨Z1385,(R Z5150 u100 100),Z1385,Z1385⟩,⟨(R u108 Z2220 108),Z6082,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6804,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4395,Z7688,(R u16 (R u12 Z790 12) 16)⟩,⟨(R u29 Z1509 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z6272,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,Z6896,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,Z7037,(R u65 Z27 65)⟩,⟨Z927,Z4479,Z7725,Z927⟩,⟨(R u29 Z1567 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2478 108),Z6380,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z268,Z3716,Z7248,Z268⟩,⟨Z1132,(R (R Z4718 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1825,Z5687,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6532,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,Z3978,Z7394,Z382⟩,⟨(R u93 Z1292 93),(R (R Z4900 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨(R Z2970 u60 60),Z6726,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4196,Z7603,(R u12 Z573 12)⟩,⟨Z1413,Z5223,Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6140,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,Z6830,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3569,Z7094,(R u65 Z65 65)⟩,⟨(R Z986 u84 84),Z4532,Z7747,(R Z986 u84 84)⟩,⟨(R u16 Z1625 16),Z5535,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3763,Z7278,Z292⟩,⟨Z1158,Z4771,Z1158,Z1158⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z6568,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4012 u100 100),Z7509,(R u1 Z414 1)⟩,⟨Z1335,Z5095,Z1335,Z1335⟩,⟨Z2156,Z6014,Z2156,Z2156⟩,⟨(R u124 Z3026 124),Z6753,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z696,Z4231,Z7637,Z696⟩,⟨(R u29 Z1473 29),Z5257,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6190,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3268,Z6848,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z7158,(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),(R (R (R Z4576 u56 56) u100 100) u120 120),Z7783,(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5582 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6452,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z331,Z3818,Z7337,Z331⟩,⟨Z1193,Z4812,Z1193,Z1193⟩,⟨Z1960,(R (R Z5798 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2781 u120 120),Z6616,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z491,Z4122,Z7536,Z491⟩,⟨Z1359,Z5129,Z1359,Z1359⟩,⟨Z2187,Z6054,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6774,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4332 u100 100),Z7659,(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1496 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6240,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,Z6872,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3675,Z7207,(R (R Z188 u76 76) u84 84)⟩,⟨Z1107,(R (R Z4660 u56 56) u120 120),Z7835,Z1107⟩,⟨(R Z1762 u100 100),(R (R Z5634 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2575,Z6494,Z2575,Z2575⟩⟩,⟨⟨Z359,Z3873,Z7362,Z359⟩,⟨(R u20 Z1218 20),Z4852,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1986 39),(R (R Z5865 u56 56) u120 120),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6680,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4164,Z7567,Z531⟩,⟨Z1390,(R (R Z5161 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u108 Z2225 108),Z6090,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6808,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z4408 u56 56) u120 120),Z7693,(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1529 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z6280,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3434,Z6948,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z6973,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4442,Z7700,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5463,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6354,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3683,Z7227,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1117,Z4687,Z1117,Z1117⟩,⟨Z1789,(R (R Z5648 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6504,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3878,Z7371,(R u16 Z364 16)⟩,⟨Z1241,(R (R (R Z4864 u56 56) u100 100) u120 120),Z1241,Z1241⟩,⟨(R u39 Z2000 39),Z5954,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2927 113),Z6696,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4172,Z7577,Z557⟩,⟨Z1396,(R (R Z5179 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨Z3158,Z6817,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z7082,(R u65 Z32 65)⟩,⟨(R Z933 u84 84),Z4506,Z7735,(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),Z5510,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z6392,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z277,Z3733,Z7255,Z277⟩,⟨Z1139,Z4753,Z1139,Z1139⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨Z2626,Z6538,Z2626,Z2626⟩⟩,⟨⟨Z391,Z3984,Z7495,Z391⟩,⟨Z1310,Z5061,Z1310,Z1310⟩,⟨(R (R Z2080 u103 103) u120 120),Z5988,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2984 124),Z6735,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4210,Z7618,(R (R u12 Z589 12) u44 44)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5234,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3233,Z6836,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3577,Z7110,(R u65 Z70 65)⟩,⟨(R u20 Z993 20),(R (R Z4540 u56 56) u120 120),Z7758,(R u20 Z993 20)⟩,⟨Z1643,Z5552,Z1643,Z1643⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z297,Z3774,Z7287,Z297⟩,⟨Z1170,Z4779,Z1170,Z1170⟩,⟨Z1943,(R (R Z5743 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2754,Z6582,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z4027,Z7516,(R u65 Z446 65)⟩,⟨Z1345,Z5101,Z1345,Z1345⟩,⟨(R Z2162 u44 44),Z6024,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3034 124),Z6759,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4239 u56 56) u120 120),Z7643,(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6202,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3293,Z6854,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7169,(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),Z4598,Z7789,(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5601,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6462,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z347,Z3845,Z7344,Z347⟩,⟨Z1199,(R (R Z4822 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1968,Z5816,Z1968,Z1968⟩,⟨(R Z2786 u120 120),Z6654,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z504,Z4138,Z7543,Z504⟩,⟨Z1374,Z5139,Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z6064,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3091 124),Z6794,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R Z4354 u56 56) u120 120),Z7673,(R u16 (R u12 Z783 12) 16)⟩,⟨(R u29 Z1501 29),Z5422,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z6250,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3326,Z6879,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z6987,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4450,Z7707,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5475,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2451 16),Z6362,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3691,Z7238,(R u65 Z227 65)⟩,⟨Z1121,(R (R Z4695 u56 56) u120 120),Z1121,Z1121⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5659 u56 56) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),Z6516,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3882,Z7376,(R u16 Z368 16)⟩,⟨(R Z1251 u120 120),Z4884,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨Z2942,Z6713,Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),Z4182,Z7584,(R Z562 u76 76)⟩,⟨Z1406,(R (R Z5189 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6126,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3181,Z6821,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z7086,(R u1 Z39 1)⟩,⟨(R u20 Z944 20),Z4518,Z7739,(R u20 Z944 20)⟩,⟨(R u93 Z1592 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2500 49),Z6402,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z285,Z3739,Z7261,Z285⟩,⟨Z1144,Z4757,Z1144,Z1144⟩,⟨Z1871,(R Z5712 u100 100),Z1871,Z1871⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6550,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z3996,Z7500,(R Z400 u80 80)⟩,⟨Z1322,Z5067,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5996,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2997,Z6740,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4218,Z7623,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5242,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2318 109),Z6170,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,Z6840,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z7128,(R u1 Z91 1)⟩,⟨(R u20 Z997 20),Z4551,Z7770,(R u20 Z997 20)⟩,⟨Z1654,Z5567,Z1654,Z1654⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3799,Z7314,Z308⟩,⟨Z1175,Z4799,Z1175,Z1175⟩,⟨Z1948,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1948,Z1948⟩,⟨(R Z2758 u56 56),Z6592,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4035 u56 56) u120 120),Z7522,(R u12 Z462 12)⟩,⟨Z1350,Z5116,Z1350,Z1350⟩,⟨Z2171,Z6032,Z2171,Z2171⟩,⟨(R u124 Z3079 124),Z6766,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z750,Z4248,Z7648,Z750⟩,⟨(R u93 Z1489 93),(R (R (R Z5273 u56 56) u100 100) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6214,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3300,Z6859,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7179,(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R (R Z4607 u56 56) u120 120),Z7805,(R u93 Z1070 93)⟩,⟨Z1735,Z5607,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6474,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3852,Z7351,(R Z351 u103 103)⟩,⟨Z1203,Z4833,Z1203,Z1203⟩,⟨Z1973,(R (R Z5848 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2809 u56 56),Z6662,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z509 u76 76),Z4148,Z7554,(R Z509 u76 76)⟩,⟨Z1382,(R (R Z5144 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u108 Z2217 108),Z6072,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6800,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4378,Z7681,(R u16 Z787 16)⟩,⟨(R u29 Z1506 29),Z5434,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6260,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3337,Z6887,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7022,(R u65 Z24 65)⟩,⟨(R u20 Z894 20),Z4466,Z7719,(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2467 108),Z6368,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z247,Z3712,Z7243,Z247⟩,⟨Z1127,(R (R Z4715 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1821,Z5674,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6524,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z3886,Z7390,Z372⟩,⟨(R u29 Z1255 29),Z4896,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),Z5973,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2967 u60 60),Z6722,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4187,Z7592,(R u12 Z568 12)⟩,⟨Z1410,Z5213,Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z6134,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3206,Z6826,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,Z7091,(R u65 Z62 65)⟩,⟨(R Z983 u84 84),Z4527,Z7744,(R Z983 u84 84)⟩,⟨Z1606,(R (R Z5528 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6410,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3760,Z7267,Z289⟩,⟨Z1148,(R (R Z4764 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R (R Z5721 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z6560,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4007,Z7504,(R Z405 u80 80)⟩,⟨Z1329,Z5072,Z1329,Z1329⟩,⟨Z2133,Z6008,Z2133,Z2133⟩,⟨(R Z3021 u60 60),Z6748,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4227,Z7633,(R u16 Z682 16)⟩,⟨(R u124 Z1452 124),Z5253,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,Z6845,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7147,(R u1 Z102 1)⟩,⟨(R u20 Z1001 20),(R Z4567 u100 100),Z7774,(R u20 Z1001 20)⟩,⟨(R Z1658 u80 80),(R (R Z5577 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2523 49),Z6446,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z321,Z3814,Z7332,Z321⟩,⟨Z1181,Z4808,Z1181,Z1181⟩,⟨Z1953,(R (R (R Z5784 u56 56) u100 100) u120 120),Z1953,Z1953⟩,⟨Z2778,Z6608,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z475 12),Z4046,Z7533,(R u12 Z475 12)⟩,⟨Z1356,(R (R Z5123 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u108 Z2177 108),Z6048,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3083 124),Z6770,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4316,Z7655,(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5284,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6228,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3309 124),Z6869,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3671,Z7203,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u93 Z1083 93),Z4650,Z7810,(R u93 Z1083 93)⟩,⟨(R Z1759 u100 100),Z5620,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2557 113),Z6484,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3861,Z7357,(R u16 Z355 16)⟩,⟨Z1209,(R (R Z4845 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u39 Z1981 39),(R (R Z5859 u56 56) u120 120),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2835 u120 120),Z6672,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4155,Z7559,(R u12 Z518 12)⟩,⟨Z1386,(R (R (R Z5153 u56 56) u100 100) u120 120),Z1386,Z1386⟩,⟨(R u108 Z2222 108),Z6084,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3100 124),Z6805,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4396,Z7689,(R u16 Z791 16)⟩,⟨(R u29 Z1510 29),Z5441,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z6274,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,Z7039,(R u65 Z28 65)⟩,⟨Z929,Z4486,Z7726,Z929⟩,⟨(R u29 Z1568 29),Z5501,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2485 u80 80),Z6382,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z269,Z3718,Z7249,Z269⟩,⟨Z1133,(R (R Z4719 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1828,(R (R Z5689 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6533,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z3979,Z7489,Z383⟩,⟨(R u93 Z1293 93),Z4903,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u56 56),Z5980,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2972 u60 60),Z6729,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4202,Z7606,(R u16 (R u12 Z576 12) 16)⟩,⟨Z1414,(R Z5225 u100 100),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6146,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z6831,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,Z7096,(R u65 Z66 65)⟩,⟨Z988,Z4534,Z7754,Z988⟩,⟨(R u16 Z1626 16),Z5537,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2510 113),Z6418,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3765,Z7279,Z293⟩,⟨Z1160,Z4772,Z1160,Z1160⟩,⟨Z1936,(R (R Z5734 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z6570,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4015,Z7510,(R u1 Z415 1)⟩,⟨Z1336,Z5096,Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6016,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3029 124),Z6754,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z714,Z4234,Z7638,Z714⟩,⟨(R u29 Z1474 29),(R Z5258 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6192,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3274,Z6850,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7161,(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),(R Z4583 u100 100),Z7784,(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5583 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6454,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z332,Z3823,Z7338,Z332⟩,⟨Z1195,Z4815,Z1195,Z1195⟩,⟨Z1962,(R (R Z5803 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2782 u120 120),Z6618,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z492,Z4123,Z7537,Z492⟩,⟨Z1360,Z5131,Z1360,Z1360⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u124 Z3087 124),Z6775,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z779 16),Z4333,Z7661,(R u16 Z779 16)⟩,⟨(R u93 Z1497 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6242,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,Z6873,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3677,Z7209,(R (R Z189 u76 76) u100 100)⟩,⟨Z1108,Z4667,Z7836,Z1108⟩,⟨Z1763,(R (R Z5639 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6496,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3874,Z7364,Z360⟩,⟨(R Z1225 u56 56),Z4854,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u39 Z1987 39),Z5868,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2839 u103 103),Z6682,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z550,Z4166,Z7568,Z550⟩,⟨Z1391,Z5164,Z1391,Z1391⟩,⟨Z2230,Z6100,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6812,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4422,Z7695,(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1530 93),Z5455,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6288,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,Z6950,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38092 ok38092)
