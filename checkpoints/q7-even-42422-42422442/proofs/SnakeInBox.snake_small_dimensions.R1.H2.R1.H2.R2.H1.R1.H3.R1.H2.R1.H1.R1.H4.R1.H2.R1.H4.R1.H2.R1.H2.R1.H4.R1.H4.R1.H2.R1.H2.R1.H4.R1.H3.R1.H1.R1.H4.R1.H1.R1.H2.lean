import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s9150 : Store4 := (node (node (node (node (node (lf 1335429) (lf 123156241842222) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 16912449582) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1098968476816900132) (lf 1777753) (lf 1777753)) (lf 2040025)) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 16912449600) (lf 4362543159) (lf 4362543159)) (lf 8389402717) (lf 3457297)) (node (node (lf 1288081172555055118) (lf 123155772080156) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 4094009373) (lf 1135024762163740736) (lf 4094009373) (lf 4094009373)) (lf 15101296856) (lf 3424565)) (node (node (lf 3288653833) (lf 11543167020) (lf 3288653833) (lf 3288653833)) (node (lf 13490495625) (lf 972852292208689160) (lf 13490495625) (lf 13490495625)) (lf 68727329169461) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 1116991674574110772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 524342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 972868784883105830) (lf 66526963769431) (lf 66526963769431)) (lf 136905641107641)) (node (node (lf 99516339626117) (lf 112159850332176) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705081) (lf 136353133035596) (lf 8120705081) (lf 8120705081)) (lf 15101305045) (lf 3473693)) (node (node (lf 1835152) (lf 376862) (lf 1835152) (lf 1835152)) (node (lf 1614019) (lf 666607514862911496) (lf 1614019) (lf 1614019)) (lf 2040009) (lf 3391803)) (node (node (lf 11068316686594672508940) (lf 117659287601196) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052440094493409292) (lf 828743699055116308) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 136905641074869) (lf 1335326))) (node (node (node (lf 900799099506311300) (lf 136350381572160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134152566636692) (lf 16643981366) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930391) (lf 972885277557686320) (lf 136904298930391) (lf 136904298930391)) (lf 14020088513050675216444)) (node (node (lf 47832447049751) (lf 138548129792016) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104750432842235930) (lf 138552693194836) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 16980353237) (lf 3440927)) (node (node (lf 94569074278532) (lf 13690830878) (lf 94569074278532) (lf 94569074278532)) (node (lf 46734412161093) (lf 6789140484234552836104) (lf 46734412161093) (lf 46734412161093)) (lf 1925293) (lf 3547567)) (node (node (lf 3288719405) (lf 12080021550) (lf 3288719405) (lf 3288719405)) (node (lf 44535388905489) (lf 882786896194338836) (lf 44535388905489) (lf 44535388905489)) (lf 2040023) (lf 1335360))) (node (node (node (lf 42334217805837) (lf 1117015863829921888) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396146674501828630) (lf 14227767360) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 761931) (lf 8389402689)) (node (node (lf 10478164998020038606860) (lf 98966515908636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 136354475212896) (lf 8389140541) (lf 8389140541)) (lf 6376054815) (lf 3457325)) (node (node (lf 3288653861) (lf 16643981342) (lf 3288653861) (lf 3288653861)) (node (lf 40136939708425) (lf 747672310303211528) (lf 40136939708425) (lf 40136939708425)) (lf 2007283) (lf 3514795)) (node (node (lf 35737416622097) (lf 14227767342) (lf 35737416622097) (lf 35737416622097)) (node (lf 9002984002601856041108) (lf 9002758795676143108132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121131097) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 138549404860462) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 12080119860) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 828752496758816804) (lf 53332287348821) (lf 53332287348821)) (lf 2039993)) (node (node (lf 10035389090457605750796) (lf 9664053264) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 66524816023607) (lf 138551887888456) (lf 66524816023607) (lf 66524816023607)) (lf 6241820701) (lf 3375389)) (node (node (lf 15100780689) (lf 136349911810076) (lf 15100780689) (lf 15100780689)) (node (lf 8389107757) (lf 9298122895628379537484) (lf 8389107757) (lf 8389107757)) (lf 1990891) (lf 3408183)) (node (node (lf 3288637449) (lf 11543248940) (lf 3288637449) (lf 3288637449)) (node (lf 14564270217) (lf 1098953083654111240) (lf 14564270217) (lf 14564270217)) (lf 139104933028083) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1135006073083625524) (lf 11074183301) (lf 11074183301)) (node (lf 101167217803412) (lf 13690830902) (lf 101167217803412) (lf 101167217803412)) (node (lf 66526963769429) (lf 1098969576328527910) (lf 66526963769429) (lf 66526963769429)) (lf 16711884985)) (node (node (lf 117110136348821) (lf 117657408552976) (lf 117110136348821) (lf 117110136348821)) (node (lf 16644513972) (lf 138552156323916) (lf 16644513972) (lf 16644513972)) (lf 15101305037) (lf 3522845)) (node (node (lf 1351843) (lf 442398) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 7231790284410349322248) (lf 1630403) (lf 1630403)) (lf 2031816) (lf 3375425)) (node (node (lf 11068316684945203691532) (lf 123156845821996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1654982) (lf 972858889278455828) (lf 1654982) (lf 1654982)) (lf 139104664330421) (lf 11544059948))) (node (node (node (lf 109960357789828) (lf 138549404860480) (lf 109960357789828) (lf 109960357789828)) (node (lf 1098979476296204436) (lf 16912449590) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622493385) (lf 1098997064119550000) (lf 123709622493385) (lf 123709622493385)) (lf 16980541660)) (node (node (lf 237595) (lf 10469228572) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (lf 14832803997) (lf 3473695)) (node (node (lf 3691372583) (lf 14227767326) (lf 3691372583) (lf 3691372583)) (node (lf 954873085387358340) (lf 738665111048454152) (lf 954873085387358340) (lf 954873085387358340)) (lf 2072781) (lf 3490125)) (node (node (lf 35737416622125) (lf 442414) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 891794095449096212) (lf 5839167571) (lf 5839167571)) (lf 1990871) (lf 13423108168))) (node (node (node (lf 95118293082253) (lf 1135030262339436640) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737953558581) (lf 14362001472) (lf 35737953558581) (lf 35737953558581)) (lf 1810643) (lf 8120967233)) (node (node (lf 120956816359564) (lf 10469425180) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094074925) (lf 138553498501216) (lf 4094074925) (lf 4094074925)) (lf 1843297) (lf 3506477)) (node (node (lf 3825524773) (lf 16912449566) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 9002758780282980319240) (lf 44535120453641) (lf 44535120453641)) (lf 2007157) (lf 3482023)) (node (node (lf 4362477613) (lf 14362001454) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834291348) (lf 828752495148138532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8120901689) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 98966985769012) (lf 1335435) (lf 1335435)) (node (lf 64325255864341) (lf 112162266251316) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882133) (lf 828753594659766310) (lf 66526426882133) (lf 66526426882133)) (lf 16712114393)) (node (node (lf 46732801187861) (lf 9664118800) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 117661435084876) (lf 8120639543) (lf 8120639543)) (lf 6241755165) (lf 3391773)) (node (node (lf 1278096) (lf 138548935098396) (lf 1278096) (lf 1278096)) (node (lf 8389107741) (lf 9298276023513268551766) (lf 8389107741) (lf 8389107741)) (lf 1990819) (lf 3424567)) (node (node (lf 3825606665) (lf 112161729380396) (lf 3825606665) (lf 3825606665)) (node (lf 1679563) (lf 738671705970737172) (lf 1679563) (lf 1679563)) (lf 139104664576181) (lf 89619861717008))) (node (node (node (lf 11208302727) (lf 116559171977280) (lf 11208302727) (lf 11208302727)) (node (lf 134152768102564) (lf 14362001462) (lf 134152768102564) (lf 134152768102564)) (node (lf 123709622509781) (lf 972878680487821360) (lf 123709622509781) (lf 123709622509781)) (lf 1024123)) (node (node (lf 954848892909928580) (lf 123154966773776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2031801) (lf 117661971955796) (lf 2031801) (lf 2031801)) (lf 16980386013) (lf 3359007)) (node (node (lf 1368227) (lf 524318) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 7305577260705321746440) (lf 1663171) (lf 1663171)) (lf 2072811) (lf 3408193)) (node (node (lf 11611177100) (lf 136350985551916) (lf 11611177100) (lf 11611177100)) (node (lf 1654926) (lf 1098959680723877908) (lf 1654926) (lf 1654926)) (lf 1135043461982863572) (lf 12080930868))) (node (node (node (lf 1155085) (lf 1117009266760155220) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 13422362688) (lf 31339772796967) (lf 31339772796967)) (lf 136904298930389) (lf 8389599329)) (node (node (lf 253979) (lf 94568469331996) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 136353804124246) (lf 4362575917) (lf 4362575917)) (lf 16980353181) (lf 3375405)) (node (node (lf 1368226) (lf 14362001438) (lf 1368226) (lf 1368226)) (node (lf 963880284776317062) (lf 9002749773083725561864) (lf 963880284776317062) (lf 963880284776317062)) (lf 2072749) (lf 3424599)) (node (node (lf 26941189365777) (lf 524334) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327403610133) (lf 6789149506826970382372) (lf 64327403610133) (lf 64327403610133)) (lf 16644980950) (lf 14228414548))) (node (node (node (lf 25840603766799) (lf 1135043456478969976) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 15033172032) (lf 3825655861) (lf 3825655861)) (lf 14765670602) (lf 3449251)) (node (node (lf 1288046537603203086) (lf 10469507100) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4094074909) (lf 138555109113976) (lf 4094074909) (lf 4094074909)) (lf 6510288977) (lf 3359023)) (node (node (lf 2617548809) (lf 11543101484) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 828737101985349640) (lf 44535120437257) (lf 44535120437257)) (lf 68727597867093) (lf 3449251)) (node (node (lf 35737416605713) (lf 15033172014) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 90165322580004) (lf 1761367) (lf 1761367)) (lf 2040053) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 1008905283517022260) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 136351522422836) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 91264834207782) (lf 53332287348809) (lf 53332287348809)) (lf 16712114361)) (node (node (lf 99516339626131) (lf 9664200720) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 123158993305676) (lf 4362543157) (lf 4362543157)) (lf 8389369885) (lf 3440925)) (node (node (lf 1835164) (lf 11543085086) (lf 1835164) (lf 1835164)) (node (lf 1441187618913452080) (lf 101163324604464) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 133056612024482) (lf 3359035)) (node (node (lf 3154485291) (lf 116559775957036) (lf 3154485291) (lf 3154485291)) (node (lf 12248998395249496195084) (lf 747678905225494548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 139104933028021) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 123156241842240) (lf 13355835527) (lf 13355835527)) (node (lf 134152768102548) (lf 15033172022) (lf 134152768102548) (lf 134152768102548)) (node (lf 123709622509769) (lf 1098979471933243440) (lf 123709622509769) (lf 123709622509769)) (lf 2072701)) (node (node (lf 954862087049461892) (lf 136349106503696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16644513972) (lf 136353669906516) (lf 16644513972) (lf 16644513972)) (lf 15101304989) (lf 3408159)) (node (node (lf 1351717) (lf 13422362654) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 666607517010395144) (lf 1728707) (lf 1728707)) (lf 1925325) (lf 3473729)) (node (node (lf 11142049619144025096206) (lf 138550008840236) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 53331750395977) (lf 7305793440084505690132) (lf 53331750395977) (lf 53331750395977)) (lf 2040051) (lf 1335350))) (node (node (node (lf 42334217707533) (lf 1135023665269669972) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 13690830912) (lf 30239992635415) (lf 30239992635415)) (lf 136904298930377) (lf 8389599297)) (node (node (lf 10478164998020038606868) (lf 10469359644) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 138552827412566) (lf 4362575901) (lf 4362575901)) (lf 6510338079) (lf 3391789)) (node (node (lf 11208507526) (lf 15033171998) (lf 11208507526) (lf 11208507526)) (node (lf 44535120453701) (lf 6789149491433807593480) (lf 44535120453701) (lf 44535120453701)) (lf 138554170245292) (lf 3375457)) (node (node (lf 4362477615) (lf 13690830894) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 747687703466000420) (lf 64327135043605) (lf 64327135043605)) (lf 2039929) (lf 14362632278))) (node (node (node (lf 9731956871) (lf 9663922192) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136309) (lf 16643981376) (lf 66524279136309) (lf 66524279136309)) (lf 6510321741) (lf 3482023)) (node (node (lf 1288081172555055126) (lf 117658213859356) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 8389107765) (lf 1117010363385823296) (lf 8389107765) (lf 8389107765)) (lf 12986944728738600517712) (lf 3457327)) (node (node (lf 3825606695) (lf 98967589650476) (lf 3825606695) (lf 3825606695)) (node (lf 14564270279) (lf 74772159791112) (lf 14564270279) (lf 14564270279)) (lf 66528305913909) (lf 3416479)) (node (node (lf 4362477585) (lf 16643981358) (lf 4362477585) (lf 4362477585)) (node (lf 12617996333166656897046) (lf 972867685371478052) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 16712114361) (lf 94568939110444)))))
set_option maxRecDepth 524288 in
private def p9150 : Prog := (q (ReplayFast.packedGroup 6 0x2a40fd4007815a00160f8800302aa035c0f5807b000e00140fc40078006002c02c80a703d90016025804d0316001409e800c800b0134025808e8007000c02581f100fe01ec03b81ff03ca080c00d81990221000e00180ad0306000e00080030022018406c800480070414000c0010006060c003812300b1001e00481f0800b00040038005005d004600881810026012c030814b016202fc071809300c6067402c40138096021c0c58091015d0046026804b00220bac17f830900ba016c170830d0026021c070831301f20c4407b820d03060432008c04d0002000c025801105ca0b9c02e805b05920ba404382ed02f2048c03082110232022a008c04b004a00440428301010f061c058408581ea05e40c180b28023012c17d80c902f6024c18080850021009601280c90096024c04b808702f200460448011041103260be80b1828a032204bc04d0616016c1874025809a05140258097016200940c380c980c202fc0b640b182b6021c05840b380c202fc10a40b1809602440f64097802605240564089812e0812016c0b3011100a600c80290249002605081ee800b000c0a2800502da00240164061826e03241074059809a012c0308059016104760e08140817f04a405f814a81b304a406c4115825202fa089c0c303ad0446045820080c70834109804d028a012c08b80e3042205b40ae802480b30134025806100b2018c16b40898112076206bc10b0021025e06b8206805b00040038145009600b404b410d842e065c10a4105828a05d2045c1fd0116065c0fd408b80220004003804b011604140a08129005a05fc048410581160004003804b022a06240e4410380e6031a06ec0310205036e039805e81b304340a040d78332082a064c1050432065c10d40bf82260502009c0010006004a012c11d004a0c2c02e82e281630b7402e8304804b018c02c82da802300440fe80b103e2009403f807703c902c60f881ed03d202fc0f7809b018e072c18a81d902e207da012c043004a07d4046c129022a0502012c01103da07f40f381f102c202c40f740118002000c003811b022a044408b802f0192034c046801103e607b402181e7004a004c06b40118236045c00080030022023408880d3022a0324003802f03da07cc06b802503ce06140e240d781ae036417980dd05dd036606c80db05e1035e16682cb01ae0b3a046c11b022a07d2045c001000e012c046808b02d200b209bc1050426065410841058332066c10e40b1813602c2081c10501cd032e0b981028017059c005403f826e00fc09f4009819600220a7c0cb0371051e06581a48287032c0b141358196070a099c0cb029d042606581648207032c0a340ff814a0732036c0ff0539006e00d806c801b0034081810880c30bd417d806105a101060b58040824f00c407341238292004a04cc081013e026208ec30105f2018416a411b825a050208cc12f0281042e09681aa80bf030402f410985be0174183410380b2018c16c40ff8532040c14d40cf8562040c15b408f85fe0c2402e82e08013023c046804b001100fe0d6803e818b0314084810b0559031615a8103055d02f600d804880fb01e403e825c8067057c01940bb826a033a058c0810065029603380bb0161022604d81dc806702f40198025011100ce05e8123004a00ca04cc0310272026408c803e8113069c0444039824e0314052803881e70474092406f80de0a72034c14302e9009e0138068812b06bc0d980b1037e0252052c11b0149039e079813901fd02960f0819080a7014c052830480430084024403b826600ea06ac1670389033e06781d481a303c406880e680af03540e780c6807b00d418a81bd007a015a0b5c19f0365033600e81da805306c4013c16b0351002601380290011025e0b6809280df0ae4051828e80a3014c182400b811a023c0058050807b01bc04b803c8197033406541dd862e031a01dc02b0075076e09c804083b300c409c803e83af005c03441258182049201cc0c50071071609a8192824b04940e2405f824a017c0e241d3816a01f406340ff81fe00fa01cc1270071074609d8048812b025403741c9805a02420e3c0c702d6073a065c0cb01d504c6071814a81d304c407441c5803200e20a7c14f028d058e09a819302c6070e0a6814682cb05940a341b1816a01cc0d8400f801e034a0d8c06700d106ae0b38192834b05440a34119823206c20d0c1c3013100de09d8046806700cc01b403d806a00f2020c035008106460c68190807300cc01c403f806a00fa08dc1d1035503ee0ec81d281ab076c0d040b183be07240584055809a0152028c04b00a1034e06580d480cb0394075405f834a031a02bc1e3038e02c2006c057001a060c056800d80ca003402f406580ca0b4a02bc0d30306015a07cc0f9023603ea069c0ad00ad032606480d280af015c02fc2f70606017c17e40ed81ca03b20dcc16f028d0196181806505f9047608e81ae833b029c0ce409d813a029c144419d850e02a4141416b83b606e208cc1dd038903a60b5819281cf039c08c80e881ff03fc0ce81b083ab064c0ac8146838301240978044835b06b40f181d680af013402b41b783be06da0cec19d03a9069e0e081dd034d067e0cf81a1004506960e6811d83be0692067c0cd019e04720dfc1db037d06f60f181bc862f072c18ac1e30359) (q (ReplayFast.packedGroup 6 0x12005c0df0302052a003c0150001000e001800a800b00840034003800a000a006c0050539002e00282ba8013001415c4007800a08b2000c001000b0744005819b000e0014004802f0569002e002800e80130024003c01102e2004c002c03700b6002400a80090016005c00281990556001c0a482a2800f041c077803f00620a4a002c00b006a001c13a82a105060634006828904c600c404e8004802f0094000401582e2005a003c083000d004e02782b68017096c0cc824c8013002414f8199057900260cd81950541001e003800b0276004c0cd8199002a004412d829303b200c418a81cb003200241378085048a02dc04540098526076418a81cb0012021a00cc0fd019e039c158401581fa096415e80e90522031409382ae8027001c005813b049a006414f801d0542006c00981af002a02140234015836e05a409d826300ce011c061803b005600540268090803b054c0aa80d5052e098c11e80f30025006e14c80fd027601b41268127051100660ca82a101d20a6406e8288802709340ec8288800f002c00980190536001c00e823f003605540148268803b035400dc199056d001e003801300320a6c008819905850066009800f03360ad2007c0130535001e003800f0092005e07280ed003e012c075400f800e003c0cd819902a60b12007c007057e06540a982c0800f05cc003400b84e2002c13a819900220a02005c24904fe065414080e9005e09e413980dd04f5001604080a50341000e0a9800180de000c002824d001a0a7c0a880bf0512000414c80dd053500160028002801302841494005801a001400480a10521002613f807700aa02b40288290800b05540cb8281057a01dc02a80ad00a60a4a001c06f0006001414b826504ee08a40048251031a01cc05a8067006a007400581cb010e065c154828b012a0334019400b807a0a2a004c29704ca0aac039802f04a20a2c0248009005a0c5414281cb0216021c05182a8800b00140058275032e09fc1248273023a05c40468101001e049c13c400b800a06340058263044e030c033807500ba06d4126801d007a0a22005c045000a04bc005819704da0984123811d02e20234080800f024e099a005c0b900e6065c00580590032005c02e81b503760c5407d8171011a003c066824f01a2094a00cc21f044a024c0ec81710091002e033818d04b208bc00e805d036a00f41484005800a098c13a8045044e01d400b82a1005e09341448049003a04e400c8041053e03c406e8295022a0a62002c00505020974111807d044600bc124827300920764016831504e2072c085806103a50016002801b04de002c022401b800a01cc022801982ee04bc02c800b0462096c1518017003a03c4020807b02720122002c00504de091c136822100f200bc1308049005a037412f80e904cd00160228019025e01cc05a8141000a043c0178231057a0a8c1498017003a03c405180570045006603980b5043e096400b824b0146071c0d840058092002418a81cb010e06bc0db80050462005c0d84005829a0714002801a801307640668224800701bc0018009052e099413b825100320a2c01381d9006705c4152402781260a2a00cc1970551002602180090032018c124827303460c540ec817104f50066021801904c608f40608067004d00660218019048e0984019817104d100ce05c80770111006601482330476024c0ec8171047d00260048275032e09fa004c18f0012098c14f823d003200e40ae829901b201a40ab40098012065c13640098052065c121400380de000c00882a104de0a04155807300860a4c12280a100bd000e0378003055604b400440038086000c01982a104de0a0415e824500e6017c051829280670534096804300d60a0c12f82710472006c06d40038106010c00d8003049a091c124807300e1000e04180ab003600d40478003053e09b406d827e8007000c04180990066025c06c807f04f2036c14c4097853609a406d827a8007000c144805f04c1023e11e8235046e08ec03982c7011d01c6126824700be08ca013c071004d01be037829d04fa025c006826a812f095c147817105660764049c31503960284043408f8136020407f808680df0a9c14e82b900de09ac0aa808e80df0a7415c806f011f065c15d406f84fa0a74039806f00be016c120406184ea018413f408b814201dc063408983b20c540e580a1018d021e05a81028013064c0ac8008810b02f401d407f846a098412f803304cd009e0928019004d01ae0028192802701ac0098199033601ee0b882bc80d7004c150819502e20a7a009c13b029a004c023406384ba049411b4061814609ca012c121023e0aaa00dc19d0512009400d4049808a012402dc14d0025012615b800f809208ac14d8061054a065c15a805b001d018605c818d04aa065c15a828d04f601e400e800d04d20174033803d0369017603a80670225016e0958059822e0502027c19905350136027806a80970524069400d82de0032008c14d002100ce040809f0065003e076800f00c900be0a68000804b028c04f828280370a1c04d829e800300040654013800202ea008c001029d00360008146801700040a14009800204d2003c00102650016000810880070a24130807304e500060f8800103f6066c0018005023607e2002c001026200140f8800700b2) (ReplayFast.packedGroup 0 0x403280050016050400140058256000e0018005001a065c0044005800e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9150 : (runProg 5 (evenMask 217) (s9150,get4 s9150 0) p9150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h88 h103 h104 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u118 := (R (R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120) u128 128)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s9150 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4402 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4977 u12 12) u76 76) u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2242,(R Z7509 u88 88),Z2242,Z2242⟩,(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨Z353,(R (R Z4736 u12 12) u76 76),Z353,Z353⟩,⟨(R u20 Z1418 20),(R (R (R Z5010 u12 12) u76 76) u96 96),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2332 45),Z3395⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4916 u12 12) u76 76),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u29 Z1508 29),(R Z5741 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3566⟩,⟨⟨(R u20 Z995 20),(R (R (R Z4954 u12 12) u76 76) u91 91),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u116 Z1860 116),(R Z6822 u88 88),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2965,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4458,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1330,(R (R (R (R Z4991 u12 12) u76 76) u91 91) u96 96),Z1330,Z1330⟩,⟨Z2248,(R Z7571 u88 88),Z2248,Z2248⟩,Z3094⟩,⟨⟨Z502,(R (R Z4742 u12 12) u76 76),Z502,Z502⟩,⟨(R u20 Z1431 20),(R (R Z5026 u12 12) u76 76),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u109 Z2356 109),Z3455⟩,⟨⟨(R (R u80 (R (R Z828 u76 76) u79 79) 80) u96 96),(R (R (R (R Z4923 u12 12) u76 76) u79 79) u87 87),(R (R u80 (R (R Z828 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z828 u76 76) u79 79) 80) u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6752 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 (R u116 Z2671 116) 120),Z3591⟩,⟨⟨(R Z1119 u54 54),(R (R Z4960 u12 12) u76 76),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1950 u54 54),(R Z7227 u88 88),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2988,(R (R (R Z4054 u12 12) u76 76) u79 79)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4542 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R (R Z4999 u12 12) u76 76) u91 91),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨Z2274,(R Z7645 u88 88),Z2274,Z2274⟩,(R Z3183 u54 54)⟩,⟨⟨Z531,(R (R Z4749 u12 12) u76 76),Z531,Z531⟩,⟨(R (R u29 Z1483 29) u31 31),(R (R Z5040 u12 12) u76 76),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,(R u109 Z2361 109),Z3463⟩,⟨⟨(R (R Z932 u84 84) u114 114),(R (R (R Z4928 u12 12) u76 76) u79 79),(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨Z1723,Z6795,Z1723,Z1723⟩,(R u120 (R u118 Z2764 118) 120),Z3620⟩,⟨⟨(R u20 Z1202 20),(R (R (R Z4966 u12 12) u76 76) u87 87),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2043,(R Z7249 u104 104),Z2043,Z2043⟩,(R u127 (R u123 Z3031 123) 127),(R (R (R Z4078 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z267,Z4698,Z267,Z267⟩,⟨(R (R Z1383 u31 31) u59 59),(R (R (R Z5005 u12 12) u76 76) u96 96),(R (R Z1383 u31 31) u59 59),(R (R Z1383 u31 31) u59 59)⟩,(R u45 Z2299 45),(R u64 Z3280 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z4908 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5048 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2395 45),Z3531⟩,⟨⟨(R u20 Z990 20),(R (R (R Z4934 u12 12) u76 76) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1822,(R Z6810 u104 104),Z1822,Z1822⟩,(R u123 (R u113 Z2921 113) 123),Z3763⟩,⟨⟨Z1209,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1209,Z1209⟩,⟨Z2186,Z7498,Z2186,Z2186⟩,(R u64 Z3064 64),(R (R Z4102 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4414 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1307,Z1307⟩,⟨Z2243,(R Z7514 u104 104),Z2243,Z2243⟩,(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4737 u12 12) u76 76) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1420,(R (R Z5019 u12 12) u76 76),Z1420,Z1420⟩,(R u45 Z2336 45),Z3451⟩,⟨⟨(R u80 Z818 80),(R (R Z4918 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1509 29),Z5805,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2515 113),Z3574⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u116 Z1864 116),(R Z6826 u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2973,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1354 u89 89) u94 94),(R (R (R Z4993 u12 12) u76 76) u91 91),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨Z2254,(R Z7575 u88 88),Z2254,Z2254⟩,(R u116 Z3098 116)⟩,⟨⟨Z504,(R (R Z4745 u12 12) u76 76),Z504,Z504⟩,⟨(R (R (R Z1462 u76 76) u91 91) u96 96),(R (R Z5027 u12 12) u76 76),(R (R (R Z1462 u76 76) u91 91) u96 96),(R (R (R Z1462 u76 76) u91 91) u96 96)⟩,(R u109 Z2357 109),Z3458⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z4925 u12 12) u76 76) u79 79) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6754,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u116 (R (R (R Z2678 u84 84) u114 114) u115 115) 116),Z3614⟩,⟨⟨(R Z1120 u54 54),(R (R Z4961 u12 12) u76 76),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R Z7231 u88 88),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,Z2991,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4546 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1359 u94 94),(R (R (R Z5000 u12 12) u76 76) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2279,(R Z7670 u88 88),Z2279,Z2279⟩,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4904 u12 12) u76 76) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2362 109),Z3464⟩,⟨⟨(R u20 Z941 20),(R (R (R Z4930 u12 12) u76 76) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1762 u114 114),(R Z6798 u104 104),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u120 (R u118 Z2774 118) 120),Z3677⟩,⟨⟨Z1203,(R (R (R (R Z4967 u12 12) u76 76) u87 87) u91 91),Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R Z7257 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 (R u123 Z3037 123) 127),(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z4702,Z287,Z287⟩,⟨Z1414,(R (R (R Z5006 u12 12) u76 76) u96 96),Z1414,Z1414⟩,(R u109 Z2314 109),(R u64 Z3283 64)⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R (R Z4909 u12 12) u76 76) u91 91),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u29 Z1505 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2435,Z3533⟩,⟨⟨(R u20 Z991 20),(R (R (R Z4935 u12 12) u76 76) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1825,Z6815,Z1825,Z1825⟩,Z2946,Z3830⟩,⟨⟨(R u20 Z1212 20),(R (R (R Z4973 u12 12) u76 76) u87 87),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2188,(R Z7501 u88 88),Z2188,Z2188⟩,(R u64 Z3071 64),(R (R Z4110 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4426 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1323,(R (R Z4982 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2245,(R Z7567 u88 88),Z2245,Z2245⟩,(R u116 Z3092 116)⟩,⟨⟨Z478,(R (R (R Z4739 u12 12) u76 76) u91 91),Z478,Z478⟩,⟨(R u20 Z1422 20),(R (R Z5023 u12 12) u76 76),(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u45 Z2338 45),Z3452⟩,⟨⟨(R (R u80 (R (R Z824 u76 76) u79 79) 80) u96 96),(R (R Z4919 u12 12) u76 76),(R (R u80 (R (R Z824 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z824 u76 76) u79 79) 80) u96 96)⟩,⟨(R u29 Z1510 29),Z5860,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2519 113),Z3575⟩,⟨⟨(R u20 Z1006 20),(R (R Z4957 u12 12) u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7203 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2979,(R Z3994 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4526 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R (R Z4996 u12 12) u76 76) u91 91),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨Z2269,(R Z7636 u88 88),Z2269,Z2269⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z507 u76 76),(R (R Z4746 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u91 91) u96 96),(R (R Z5036 u12 12) u76 76),(R (R (R (R Z1464 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1464 u76 76) u84 84) u91 91) u96 96)⟩,(R u109 Z2358 109),Z3460⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4926 u12 12) u76 76) u79 79) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6755,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 (R u118 Z2762 118) 120),Z3615⟩,⟨⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R Z4963 u12 12) u76 76),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R Z7235 u88 88),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,(R Z2993 u114 114),(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z4662,Z247,Z247⟩,⟨Z1362,(R (R (R Z5002 u12 12) u76 76) u96 96),Z1362,Z1362⟩,Z2280,(R u64 Z3276 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4906 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5044 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2365 109),Z3527⟩,⟨⟨(R (R (R (R Z984 u84 84) u87 87) u91 91) u115 115),(R (R (R Z4931 u12 12) u76 76) u79 79),(R (R (R (R Z984 u84 84) u87 87) u91 91) u115 115),(R (R (R (R Z984 u84 84) u87 87) u91 91) u115 115)⟩,⟨(R Z1815 u115 115),Z6803,(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R u120 (R u118 Z2775 118) 120),Z3719⟩,⟨⟨Z1204,(R (R (R (R Z4968 u12 12) u76 76) u87 87) u96 96),Z1204,Z1204⟩,⟨Z2152,Z7490,Z2152,Z2152⟩,(R u123 (R (R Z3049 u91 91) u115 115) 123),(R (R Z4094 u12 12) u76 76)⟩⟩,⟨⟨⟨Z308,Z4722,Z308,Z308⟩,⟨(R u20 Z1415 20),(R (R (R Z5007 u12 12) u76 76) u96 96),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3333⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R (R (R Z4910 u12 12) u76 76) u96 96),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u29 Z1506 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u64 Z2452 64),Z3536⟩,⟨⟨(R u20 Z992 20),(R (R (R Z4952 u12 12) u76 76) u87 87),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1831,(R Z6818 u88 88),Z1831,Z1831⟩,Z2958,Z3861⟩,⟨⟨Z1215,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1215,Z1215⟩,⟨Z2189,(R (R Z7504 u88 88) u104 104),Z2189,Z2189⟩,(R u123 (R u116 Z3080 116) 123),(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4450,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,(R (R Z4988 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2247,(R (R Z7570 u88 88) u104 104),Z2247,Z2247⟩,(R u116 Z3093 116)⟩,⟨⟨Z491,(R (R (R Z4740 u12 12) u76 76) u96 96),Z491,Z491⟩,⟨(R u20 Z1424 20),(R (R Z5024 u12 12) u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2339 45),Z3454⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96),(R (R (R Z4922 u12 12) u76 76) u79 79),(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z6451 u88 88),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3589⟩,⟨⟨(R u29 Z1044 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1947 u54 54),(R Z7215 u88 88),(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z2985,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4534 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R (R Z4997 u12 12) u76 76) u91 91),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2273,(R Z7640 u88 88),Z2273,Z2273⟩,Z3158⟩,⟨⟨(R Z509 u76 76),(R (R Z4748 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R Z5039 u12 12) u76 76),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,(R u109 Z2359 109),Z3462⟩,⟨⟨Z883,(R (R (R Z4927 u12 12) u76 76) u79 79),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6756 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 (R u118 Z2763 118) 120),Z3617⟩,⟨⟨(R Z1169 u31 31),(R (R Z4964 u12 12) u76 76),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2041,Z7248,Z2041,Z2041⟩,(R u127 (R u123 Z3026 123) 127),(R (R (R Z4074 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z263,Z4666,Z263,Z263⟩,⟨Z1374,(R (R (R Z5003 u12 12) u76 76) u96 96),Z1374,Z1374⟩,Z2285,(R u64 Z3277 64)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4907 u12 12) u76 76) u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2386 45),Z3528⟩,⟨⟨(R (R (R Z988 u87 87) u91 91) u115 115),(R (R (R Z4932 u12 12) u76 76) u79 79),(R (R (R Z988 u87 87) u91 91) u115 115),(R (R (R Z988 u87 87) u91 91) u115 115)⟩,⟨Z1819,Z6807,Z1819,Z1819⟩,(R u118 (R Z2785 u114 114) 118),Z3758⟩,⟨⟨(R u20 Z1206 20),(R (R (R Z4970 u12 12) u76 76) u87 87),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2156,(R Z7493 u104 104),Z2156,Z2156⟩,Z3052,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u103 Z333 103),(R (R (R Z4734 u12 12) u76 76) u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1417,(R (R (R Z5009 u12 12) u76 76) u96 96),Z1417,Z1417⟩,(R u45 Z2331 45),Z3335⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4915 u12 12) u76 76),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u29 Z1507 29),(R Z5740 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2457 u16 16),Z3540⟩,⟨⟨(R u20 Z994 20),(R (R Z4953 u12 12) u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u116 Z1852 116),(R (R Z6821 u88 88) u104 104),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2962,Z3875⟩,⟨⟨(R u20 Z1218 20),(R (R (R Z4976 u12 12) u76 76) u87 87),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2212 u59 59),(R Z7505 u88 88),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u123 Z3082 123),(R Z4314 u87 87)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9150 ok9150)
