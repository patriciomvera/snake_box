import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s30329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 1116992771199623222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 9150404810258172526636) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 7305577262904345001996) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 1080987066810892384) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 8855446067257749012544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 9076545759876487626766) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836371475) (lf 14362632278) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511308769138242404404) (lf 116559910174766) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 123709622509769) (lf 747682760227078164) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298276040563618513076) (lf 7305739397988488773654) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15369412773) (lf 878307491996762156) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 136353804124246) (lf 12819292335) (lf 12819292335)) (node (lf 6510321745) (lf 1044943973456347206) (lf 6510321745) (lf 6510321745)) (node (lf 16577847519) (lf 108863462883376) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 1116999922857476160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 8855256906177794457646) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638241481) (lf 7969786150348663422988) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 3252619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859460773) (lf 1135043458626453624) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254355) (lf 9298239989218691383372) (lf 65426915254355) (lf 65426915254355)) (node (lf 7584161873) (lf 8560262105793049591822) (lf 7584161873) (lf 7584161873))) (node (node (lf 5973155849) (lf 85766403506204) (lf 5973155849) (lf 5973155849)) (node (lf 516147) (lf 138550545711156) (lf 516147) (lf 516147)) (node (lf 778315) (lf 1044920335768289302) (lf 778315) (lf 778315)) (node (lf 136905775308983) (lf 8707754997987748134934) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11879637157) (lf 810743594935025710) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 819740899323330588) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 7305541231908302716936) (lf 1925349) (lf 1925349)) (node (lf 7584096321) (lf 134152767569976) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 112155421147203) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 9150449850652492824628) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 8560181039900245147660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95667109314694) (lf 10940022812) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 11677319198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1044920334828765192) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367650955440) (lf 7674674278363839266836) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10537312397) (lf 1080953531236483100) (lf 10537312397) (lf 10537312397)) (node (lf 855787295240175770) (lf 123158187999296) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 1044926383417786406) (lf 6510321749) (lf 6510321749)) (node (lf 66528305946681) (lf 7969741127546529169444) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15637881009) (lf 1135002771931029550) (lf 15637881009) (lf 15637881009)) (node (lf 48933703852103) (lf 100060793061406) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 6789077433839769534472) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 118761215164496) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (node (lf 16174686381) (lf 138546787237955) (lf 16174686381) (lf 16174686381)) (node (lf 131956429430988) (lf 9298077847537477845046) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590573) (lf 6789077437138304417806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 12886237248) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 698139315632504846) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320661) (lf 6125057705276382412822) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15033958556) (lf 5235040286) (lf 15033958556) (lf 15033958556)) (node (lf 12685058205) (lf 131955086458956) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 972878682836893752) (lf 14832803997) (lf 14832803997)) (node (lf 1121531563521933528) (lf 7969885242734605287460) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8633859947400709554314) (lf 1116991671687995444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 1080976068271767582) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 108860778528776) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 135255768875116) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 900825483422752832) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 900814488709169196) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 6125057699778824273932) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864357) (lf 1117015860944044099) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771155) (lf 9298239982621621616704) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 9002803819577788989454) (lf 1974385) (lf 1974385))) (node (node (lf 117659959222418) (lf 15033172035) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953526455) (lf 136351119769646) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930389) (lf 972862741596012564) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298276040562678857908) (lf 8707691947592964833302) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10846928735012479320070) (lf 107213927071788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 138553498501216) (lf 4362543153) (lf 4362543153)) (node (lf 15101321425) (lf 1044949473161969744) (lf 15101321425) (lf 15101321425)) (node (lf 16510599358) (lf 129754184122416) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 918844280247222339) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028331806735) (lf 9298023799943902789678) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712016073) (lf 9076590794773249785868) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759956) (lf 98966515908636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 9150666047623862812768) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 6789077440436839301140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933621256) (lf 810737553593761820) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1007667) (lf 12214452278) (lf 1007667) (lf 1007667)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 8560226081394077073430) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879637129) (lf 900815587818102830) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 7822320292945868685340) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 5534662808028219293704) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 8560226100085774745656) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446957) (lf 1080976068271767619) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 9298077846437966217268) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 8560262104693537964044) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161191059) (lf 548894) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 13422362654) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 698140415009931276) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 108861583835156) (lf 16443662515) (lf 16443662515))) (node (node (lf 34636696838159) (lf 94568939094046) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389140541) (lf 112163608428616) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 11812429872) (lf 6241820749) (lf 6241820749)) (node (lf 66527500640313) (lf 96768029491236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1044936280432230564) (lf 900818892459933748) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933166964745) (lf 1135007169977434142) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 7969669054559328321544) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 134154378182736) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1080980466318344259) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9150548930943806783542) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 8559964868217642598414) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733704834072708) (lf 13422362691) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 747682759824424974) (lf 8120901719) (lf 8120901719)) (node (lf 134706483601589) (lf 7305649325995941199894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 417827) (lf 117653516083230) (lf 417827) (lf 417827)) (node (lf 16980091037) (lf 14362001486) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 1107986673805738040) (lf 1826911) (lf 1826911)) (node (lf 1121531562716496056) (lf 7969786164642314584102) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 59926672416781) (lf 878307492667850806) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013001) (lf 1008923970718318622) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 129751499767816) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 8560262136579375169606) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 963875879145463872) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 7822338316140471222316) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145191) (lf 8560027917512914272268) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049483) (lf 3260777) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593222676) (lf 1117024659922944112) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206549) (lf 9298113886230101524552) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913457) (lf 9076626824669780443150) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825393685) (lf 16107044931) (lf 3825393685) (lf 3825393685)) (node (lf 136902151184565) (lf 109963242962996) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454570708) (lf 792718756635082774) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130803) (lf 114359276273686) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282355879) (lf 1080958479508570156) (lf 12282355879) (lf 12282355879)) (node (lf 12953559225) (lf 819740897712521244) (lf 12953559225) (lf 12953559225)) (node (lf 15101272273) (lf 1071984265065775208) (lf 15101272273) (lf 15101272273)) (node (lf 8389599329) (lf 8707908134668730171440) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 954873077803057219) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 8855355985369596788782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 8560117989505461846028) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1499191) (lf 112160655638556) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 96767426125872) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074417) (lf 6493992585651732906004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286299) (lf 864776894858919964) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 131953610063926) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 972867689868099620) (lf 1827027) (lf 1827027)) (node (lf 8121147509) (lf 8781623039076013375510) (lf 8121147509) (lf 8121147509))) (node (node (lf 15637733513) (lf 918841538044854318) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821735768159698950) (lf 9298275991627431346204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 9076437670186895654920) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 9003074058645175894072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 4764917767) (lf 4764917767)) (node (lf 1369155863667154988) (lf 1135019264605519939) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396716465226540220488) (lf 9298276004821570879540) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 130307900154029) (lf 6789068429939049660430) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 14362001438) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 828747552983023628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1108019665060905138) (lf 129752305074196) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10551960982613777399822) (lf 98960543219742) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 123158724870216) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1044931880975925296) (lf 6241755165) (lf 6241755165)) (node (lf 136905775554745) (lf 101166076067876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1044936280432214152) (lf 918841538447507508) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874249) (lf 918844280247222302) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 96766150443016) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 130856380121176) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490004103) (lf 3359067) (lf 13490004103) (lf 13490004103)) (node (lf 12282405043) (lf 1135023662652096579) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 918839882334961728) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 6125057700878335901710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248516) (lf 13690830915) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279136309) (lf 136350985551916) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385289) (lf 891797947900542990) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 6789194535126662774806) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1466531) (lf 131954482479134) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 16912449614) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 15570526312) (lf 6376054863) (lf 6376054863)) (node (lf 8389566573) (lf 129753513033766) (lf 8389566573) (lf 8389566573))) (node (node (lf 90673421238057828838834188) (lf 954863182198366262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 972891882211819656) (lf 1117024657037197342) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15638257863) (lf 9002983960264349253640) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 9076843028238220197958) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 1080969471201927232) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815690) (lf 9150666019036560490540) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136905372803301) (lf 8707610877302113878028) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 1135039055815114819) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070630109332) (lf 9298276015816687157320) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129722695761) (lf 127552879132686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5973155863) (lf 16644595832) (lf 5973155863) (lf 5973155863)) (node (lf 516157) (lf 117659824472116) (lf 516157) (lf 516157)) (node (lf 778333) (lf 936833944711200790) (lf 778333) (lf 778333)) (node (lf 16712130775) (lf 135249997512726) (lf 16712130775) (lf 16712130775))) (node (node (lf 15503646887) (lf 1116987273641484332) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 810733700068573212) (lf 581699) (lf 581699)) (node (lf 876611) (lf 1108016360619688046) (lf 876611) (lf 876611)) (node (lf 8389402689) (lf 114361557975096) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 8781442908838841073806) (lf 1080973874818842696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 9298276001523035996206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 127552744914956) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597698182) (lf 3383707) (lf 9597698182) (lf 9597698182)) (node (lf 65424767508503) (lf 131951865233436) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 828747552714588168) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506789224625) (lf 9002758786880050085908) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164980977407000588) (lf 954852741669879836) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 112163071557696) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 11141341222) (lf 1728667) (lf 1728667)) (node (lf 8121147449) (lf 6494001601647080685604) (lf 8121147449) (lf 8121147449))) (node (node (lf 12416491657) (lf 1080959575597277230) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 1135002771930857502) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 81372987424776) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 12953460911) (lf 123158389325902) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353741) (lf 9150449851752004452406) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091597) (lf 9076464695083194810382) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704491029) (lf 13087703092) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 16912449566) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 9002947938064399990804) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1835164) (lf 105557613084702) (lf 1835164) (lf 1835164)) (node (lf 12953559213) (lf 13690847308) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 891813891691561016) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238745) (lf 114360215797796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11611234443) (lf 1080962877555081268) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098593320968) (lf 1080973869248479262) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7449944167) (lf 101164197019656) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 134155988795496) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 1080981565829988419) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1080969471202017344) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 8560027918612425900046) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691241495) (lf 1597518) (lf 3691241495) (lf 3691241495)) (node (lf 4362543157) (lf 105564793733166) (lf 4362543157) (lf 4362543157)) (node (lf 8120901705) (lf 1071941932995690510) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461493) (lf 8560081966206000955414) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10773348927598900822020) (lf 138551552344094) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 136353669906516) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 16510050422) (lf 1843423) (lf 1843423)) (node (lf 139104597409980) (lf 7674674293757002055728) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 103915460010125) (lf 1008906378532118582) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874766045320) (lf 7379508371979579588652) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911015) (lf 7969633027961332547596) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 9076897081329353392216) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3375405) (lf 90119) (lf 90119)) (node (lf 8707709976289488486540) (lf 1135007172595253302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 8855301941074556616748) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 6124994649384040972300) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 1080987063388209219) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308436063486623764) (lf 9150593972437638709312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16040943791) (lf 6789194530728616263694) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 117659421818926) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930391) (lf 828747553519894548) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298276040563618382004) (lf 7674674279463350894614) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 138552827412566) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 1071965573368102982) (lf 6510288977) (lf 6510288977)) (node (lf 16577847487) (lf 114361021104176) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1597587) (lf 3277113) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 1135012670153392192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298815628) (lf 9297978763947629002798) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 136905372803273) (lf 8560081960708442816524) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 3342711) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 10469228572) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 9298276018015710412876) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 8781623034677966864398) (lf 7584161841) (lf 7584161841))) (node (node (lf 1261056275651919880) (lf 774708756574732316) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 1071941933532561430) (lf 1007711) (lf 1007711)) (node (lf 16577880279) (lf 9002902903167637831702) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416508069) (lf 864786790463569966) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 9150404801462079504412) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 7969624018563054534664) (lf 1990885) (lf 1990885)) (node (lf 1729450434685173824) (lf 135252279214136) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 954875276826345539) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 9298023803242437673012) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 8707754992490189996044) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 12080021534) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 1107970729612066824) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085497268139327664) (lf 7969822183543728963604) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12684861581) (lf 1080949679992627228) (lf 12684861581) (lf 12684861581)) (node (lf 4362575925) (lf 131954281152576) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1071947981182058534) (lf 6510321741) (lf 6510321741)) (node (lf 8121032793) (lf 8560036937906308562980) (lf 8121032793) (lf 8121032793))) (node (node (lf 15637815433) (lf 1135014320159031342) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874311) (lf 1008906378532012062) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 82472499068936) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 127557308317776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607917) (lf 138551552344142) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430984) (lf 963870381587415094) (lf 131956429430984) (lf 131956429430984)) (node (lf 130307497500845) (lf 82472901722126) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 109962706092076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 698140415144149006) (lf 6510288983) (lf 6510288983)) (node (lf 136905641320629) (lf 6493992586751244533782) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 13086867486) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 136353133035596) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1044936279022436408) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 8560181053094384680996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1417261) (lf 1135006073083625524) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1117004865827602462) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 114358336749576) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 7969930297422576746566) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 26941189349415) (lf 918839882200670272) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504266) (lf 7896107278036934131756) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13282196226605860044872) (lf 6789140486433576091660) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 24740957888517) (lf 3178857) (lf 24740957888517) (lf 24740957888517)) (node (lf 64324987297813) (lf 1117015865977405536) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 9298276011418640646208) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584211053) (lf 7969822180245194080270) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870385950048390) (lf 15033983072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 138550143057966) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 1071941933398343700) (lf 136903762026697) (lf 136903762026697)) (node (lf 2023543) (lf 9002839852772854530070) (lf 2023543) (lf 2023543))) (node (node (lf 10847144907794593103878) (lf 963864884029186092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 136355548954736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890961617) (lf 1071971070926241872) (lf 123709890961617) (lf 123709890961617)) (node (lf 15973728446) (lf 8707755012281399296048) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221903) (lf 918844288233209928) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 7896107279136445759534) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063176) (lf 101164465455116) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 100066027552796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 9298240000213807661152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107217) (lf 7674521155976508391444) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 810733699330375708) (lf 1269787) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 116560447045686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 828752501791981604) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 9002947939163911618582) (lf 16577650871) (lf 16577650871))) (node (node (lf 15637815463) (lf 900827139535339566) (lf 15637815463) (lf 15637815463)) (node (lf 47834057990151) (lf 9150539909450900865052) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 78074452492296) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 9002947957855609290808) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3539277) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474381430828) (lf 1080976073842098252) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 62127843418185) (lf 954862082686828596) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 8707908114877520871436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 11544059948) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 13690830878) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 738675560435449868) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 114359142055956) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551816850382935736334) (lf 107213926793246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 13422411848) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 891809493645049904) (lf 8389369941) (lf 8389369941)) (node (lf 113643491687329514818043960) (lf 7305703376888051138596) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1044931881714614408) (lf 900818886352986164) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259986953) (lf 1080969471201902622) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 8559964864919107715080) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 135253889826896) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1117009266760155220) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 9150666024534118629430) (lf 7718232147) (lf 7718232147)) (node (lf 8855504637150434525356) (lf 8707538820807587446798) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848892909928580) (lf 13423370312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 792718756098211854) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028069) (lf 91269531746326) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351843) (lf 117660831105054) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 15033172046) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 13288824902) (lf 6510338135) (lf 6510338135)) (node (lf 1121530463204868280) (lf 108862791794726) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 59926403915789) (lf 900827140072210486) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 1080981565829988382) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 134149546344456) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8707836089169320017990) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 1008911880586788928) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082829) (lf 8855392013067104190508) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 9002749775282748817420) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740197) (lf 1117024657037197379) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 8855401035659521736776) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584210993) (lf 108861181181966) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972877333) (lf 16107724912) (lf 5972877333) (lf 5972877333)) (node (lf 16711622837) (lf 112162266251316) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962530504) (lf 828747553654112278) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905775538391) (lf 118757322850326) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745419399) (lf 1080958476085649452) (lf 11745419399) (lf 11745419399)) (node (lf 12953559217) (lf 85767141703708) (lf 12953559217) (lf 12953559217)) (node (lf 1013431976714764496) (lf 1099005862830047336) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8389599297) (lf 8781695110963702595632) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 963880277192015939) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364581849158054887438) (lf 9298077843139431333934) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906726059) (lf 108861046964236) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105864873598982) (lf 3441021) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339772796967) (lf 10469621788) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 698136016694919176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507191877809) (lf 90169885884436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269907) (lf 900805692213452828) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 136351656640566) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019)) (node (lf 66528440393817) (lf 9002983967960930648086) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12416589989) (lf 107214061289518) (lf 12416589989) (lf 12416589989)) (node (lf 127008023044231) (lf 900814488306286622) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 5534689829625983565832) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 114362497499206) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 1135019269370642508) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078771784) (lf 7822284278442500816950) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091621) (lf 7969660050658608447502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946329107) (lf 11677491246) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669463) (lf 15033171998) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 10403020812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 107214463729694) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 131954818023496) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1071953478740197424) (lf 8389369885) (lf 8389369885)) (node (lf 136905775456473) (lf 7305739405685070168100) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400875) (lf 98961281540148) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 109956397858846) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 7969786148149640167432) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 134154915053656) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 1135023667417153620) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 8855355995265201438784) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 6789140487533087719438) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 138550008840236) (lf 4362543159) (lf 4362543159)) (node (lf 8120901717) (lf 936833944174329870) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205941) (lf 96767089967126) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 136347495456798) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 117661971955796) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 15838961772) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 7969885243834116915238) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 130304007577771) (lf 963870386754863158) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249747592) (lf 1135039055815114782) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257831) (lf 5534662810227242549260) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 9003056057440805912656) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 1080971125838446656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990906280989769868) (lf 9298239971626505338924) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175145189) (lf 6789194529629104635916) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 1135039060579942512) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269653364884) (lf 1135019264605536332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695729) (lf 129751902421006) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825377289) (lf 16912769148) (lf 3825377289) (lf 3825377289)) (node (lf 499763) (lf 123157382692916) (lf 499763) (lf 499763)) (node (lf 761939) (lf 972859988789911574) (lf 761939) (lf 761939)) (node (lf 16712130743) (lf 7674737329858134196246) (lf 16712130743) (lf 16712130743))) (node (node (lf 15503515783) (lf 1116999921515298860) (lf 15503515783) (lf 15503515783)) (node (lf 614467) (lf 7822230220953321111580) (lf 614467) (lf 614467)) (node (lf 942147) (lf 5239505895649074839560) (lf 942147) (lf 942147)) (node (lf 8121098337) (lf 118759604551736) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651726) (lf 1117002666804314179) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 7084369478396991160372) (lf 1712209) (lf 1712209)) (node (lf 1071986469458493610) (lf 129751768203276) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95667109314694) (lf 3178881) (lf 95667109314694) (lf 95667109314694)) (node (lf 30239992635415) (lf 136349911810076) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 10402988040) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 6789194534027151147028) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164998020038606868) (lf 954848888547205148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 12885540928) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 891803996086911014) (lf 1663131) (lf 1663131)) (node (lf 8121131113) (lf 6789149506826970382372) (lf 8121131113) (lf 8121131113))) (node (node (lf 15637880997) (lf 1080971124630487086) (lf 15637880997) (lf 15637880997)) (node (lf 8486466154191170060422) (lf 900818886352863262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 130855172161606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 16174686383) (lf 131948912164931) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 9298023804341949300790) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091565) (lf 6051207674188580175886) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704687637) (lf 12215148598) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322663) (lf 95669054717996) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1044920335097200652) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 9002983966861419020308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15033958556) (lf 109955995164702) (lf 15033958556) (lf 15033958556)) (node (lf 12953559197) (lf 116561923440716) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 891813889544077368) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238713) (lf 118758262374436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15772000427) (lf 1080962874132160564) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 1135017065582231582) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986815079) (lf 7305739390291907379208) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 135255500439656) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 1080981571400237142) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1116998268757852224) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 6789149494732342476814) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838725143) (lf 14228414548) (lf 5838725143) (lf 5838725143)) (node (lf 66524816023605) (lf 109962840309806) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622509781) (lf 1098963530759962638) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664330421) (lf 8707655918795945803798) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12148121765) (lf 783720904101576748) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 138552693194836) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 936857584546742342) (lf 1827031) (lf 1827031)) (node (lf 139104597278908) (lf 7969822198936891752496) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 130303739076749) (lf 1080963977066709046) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 7527082324569524437036) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 8707502790911056789516) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 8781713156148537688168) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548871) (lf 3391789) (lf 548871) (lf 548871)) (node (lf 8707709974640019669132) (lf 1135007169977540662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 9150449846254446313516) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807751488355205487820872) (lf 6493929530858903093260) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1080987068958376032) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879316) (lf 9298167925027583557696) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040911023) (lf 96766553096206) (lf 16040911023) (lf 16040911023))) (node (node (lf 100065692762246) (lf 14362894422) (lf 100065692762246) (lf 100065692762246)) (node (lf 12416639157) (lf 123156980039726) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043081) (lf 10403086356) (lf 136903762043081) (lf 136903762043081)) (node (lf 9150688575524852891828) (lf 7969822184643240591382) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 131956428636256) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517712) (lf 1098987171132375110) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16510730462) (lf 118759067680816) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 1135012667535679552) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028331806791) (lf 8855301942174068244526) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712081641) (lf 8707655913298387664908) (lf 16712081641) (lf 16712081641))) (node (node (lf 918828892453707914) (lf 3424633) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 6936804533563976614036) (lf 94568469331996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1135023662652096590) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 9003056021156922195982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261056277933637652) (lf 783715955829489692) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1007679) (lf 109963377180726) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 1098963531296833558) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 9076689879462610255894) (lf 16577880247) (lf 16577880247))) (node (node (lf 11208532105) (lf 900815587817930787) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 8855301932278463594524) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163)) (node (lf 1729450434148171840) (lf 7969885253729721565240) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688749) (lf 963882476215304259) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 7822320306140008218676) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 7969930265536739541004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 12214255646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 698136016963354636) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832345229) (lf 1116978477548462108) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 136352327729216) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1098969578946330662) (lf 8389402717) (lf 8389402717)) (node (lf 8121032761) (lf 8781397866791225835556) (lf 8121032761) (lf 8121032761))) (node (node (lf 15637880969) (lf 819754099167117364) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 1080963973643681822) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 7305586267904576503816) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 129756331606096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 13355901063) (lf 13355901063)) (node (lf 16174817457) (lf 963886874261880899) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898653896) (lf 8265105215404137693238) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 7305586271203111387150) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 675618017685717006) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664576213) (lf 6789140491931134230550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 116553870237726) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 138552156323916) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1071957876786708536) (lf 14832738461) (lf 14832738461)) (node (lf 1121531563521802424) (lf 8781541981979301953572) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 26941055082509) (lf 1135014320561684532) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1135019264605519902) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 118756383326216) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 8560226107782356140102) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1204357) (lf 1204357)) (node (lf 26941189349391) (lf 105558351306816) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249052440094493458444) (lf 8855337969871575646252) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13282196226605860028488) (lf 90169349013516) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 1135030262339436640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007239381) (lf 1080973869248528456) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584211049) (lf 8560117990604973473806) (lf 7584211049) (lf 7584211049))) (node (node (lf 117659959222406) (lf 16107044899) (lf 117659959222406) (lf 117659959222406)) (node (lf 16711622839) (lf 100067638165556) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 738675561106538518) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440148023) (lf 9076626829067826954262) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10847144912192639614982) (lf 1008900885470511148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575609) (lf 138554572243056) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 1107999867945271376) (lf 15101305049) (lf 15101305049)) (node (lf 135255903944894) (lf 8707836077074692112432) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 109962102161480) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 8855337970971087274030) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 7305739392490930634764) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 105563585773596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 9298276029010826690656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107185) (lf 7969669061156398088212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 237595) (lf 819744752848519196) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 117659958689846) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 11007123492) (lf 1810635) (lf 1810635)) (node (lf 9150697582724241866934) (lf 8560262110191096102934) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416508041) (lf 918829992434565166) (lf 12416508041) (lf 12416508041)) (node (lf 98531217785703672605851654) (lf 9298113862040845713436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 7305550239107557474312) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8560262128882793775160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 4764852231) (lf 4764852231)) (node (lf 1369155862660497452) (lf 1117004865827602499) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192781) (lf 9150666023434607001652) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 5534689832924518449166) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 11543273516) (lf 14161436819) (lf 14161436819)) (node (lf 135802505339063) (lf 639006) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 747682759690207244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 118757188632596) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960965571011592206) (lf 95662008287262) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 116561655005256) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 936845489918836784) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 7969786163542802956324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044936279761125512) (lf 900827139937992756) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333810761) (lf 1116998268757737502) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 91268592222216) (lf 15638241445) (lf 15638241445)) (node (lf 3211535) (lf 127557845188696) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4899020805) (lf 3473751) (lf 4899020805) (lf 4899020805)) (node (lf 3557187603) (lf 1117009263874179139) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 9298239977124063477814) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 9002686725987477143566) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519248530) (lf 13690830883) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953558581) (lf 123156845821996) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769429) (lf 828747553117241358) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028053) (lf 7305658333195195957270) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368227) (lf 123151745310750) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 16107044942) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 13959913552) (lf 6510338127) (lf 6510338127)) (node (lf 1024123) (lf 114360350015526) (lf 1024123) (lf 1024123))) (node (node (lf 90673421238059478307651620) (lf 918834384642531382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906121) (lf 1117010363385823262) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 135249057988616) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 8781623065464292442182) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 1008911876090257472) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 9150539918246993887276) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016103) (lf 7305658327697637818380) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 1117024662070427760) (lf 101716973740181) (lf 101716973740181)) (node (lf 990910679573217428) (lf 9298122893429356281928) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856716849) (lf 114358739402766) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825393673) (lf 16644333688) (lf 3825393673) (lf 3825393673)) (node (lf 16711688377) (lf 12080234548) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454570696) (lf 10403102742) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775538359) (lf 127553416003606) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15503581351) (lf 1080971124496269356) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 7379472334386467536924) (lf 12953526449) (lf 12953526449)) (node (lf 843877) (lf 1108013062084804712) (lf 843877) (lf 843877)) (node (lf 8389533793) (lf 8781713125362212110384) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 7010555477762724118670) (lf 1080973872671359048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 963865983540903982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 114358605185036) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723245044522893318) (lf 3506557) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 31339772698647) (lf 116558702215196) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 698140414741495816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 7305649324896429572116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269899) (lf 918820090991370268) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 138550679928886) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 792724804284579878) (lf 1826971) (lf 1826971)) (node (lf 8121147497) (lf 8707908120375079010326) (lf 8121147497) (lf 8121147497))) (node (node (lf 11879620745) (lf 954858784151855150) (lf 11879620745) (lf 11879620745)) (node (lf 1035945575462789314) (lf 900815587817930782) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 6493920521460625080328) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 118760544075846) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 116553870327875) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 7896071254737473241142) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057823949) (lf 8559955861018387841038) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1946329093) (lf 13087653934) (lf 1946329093) (lf 1946329093)) (node (lf 100617327796375) (lf 16107044894) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 891797947766325260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867093) (lf 135249863294996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15101075613) (lf 100066497314846) (lf 15101075613) (lf 15101075613)) (node (lf 8389107741) (lf 136352864600136) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 1107982275759226928) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456441) (lf 8560118002699601379364) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154485291) (lf 954862087988478004) (lf 3154485291) (lf 3154485291)) (node (lf 12101532535098593321030) (lf 954873077803057182) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1099008067021611172) (lf 8707655911099364409352) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3424537) (lf 135254426697816) (lf 3424537) (lf 3424537)))) (node (node (node (lf 109960357789828) (lf 3440987) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 1008923970718318659) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 9150503900445091135552) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 90169483231246) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080563219) (lf 1335374) (lf 2080563219) (lf 2080563219)) (node (lf 66524816023607) (lf 98967723868206) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288969) (lf 972862741193359374) (lf 6510288969) (lf 6510288969)) (node (lf 136905641074869) (lf 7305703369191469744150) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348927599370608674) (lf 136352529055774) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228309039) (lf 123159530176596) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 15973179502) (lf 6375989279) (lf 6375989279)) (node (lf 139104664527037) (lf 8781623047872106397734) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 130303739125901) (lf 963870381587324982) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258696) (lf 1135043453861691422) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577847527) (lf 6051171644292049518604) (lf 16577847527) (lf 16577847527)) (node (lf 3260709) (lf 9003056061838852423768) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 1116998271643877440) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027697804) (lf 7084369475098456277038) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835899593) (lf 96766418878476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1135043456478969976) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854716052) (lf 8855392030659290234956) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584194609) (lf 7674737325460087685134) (lf 7584194609) (lf 7584194609))) (node (node (lf 5972860937) (lf 16912449603) (lf 5972860937) (lf 5972860937)) (node (lf 499755) (lf 131953475846196) (lf 499755) (lf 499755)) (node (lf 761931) (lf 972862741730230294) (lf 761931) (lf 761931)) (node (lf 136905775440087) (lf 7969885235038023893014) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100617059360903) (lf 1135001675037114412) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 9150395794262824747036) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 5534653800828964536328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8121098305) (lf 127555697705016) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 1117002671837872200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523156041) (lf 9150404814656219037748) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 135249326424076) (lf 1941613) (lf 1941613))) (node (node (lf 11678113930) (lf 3244417) (lf 11678113930) (lf 11678113930)) (node (lf 65424633159703) (lf 138548935098396) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 891797947497889800) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587504) (lf 7969786154746709934100) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478164998020038606860) (lf 963856087936163868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 116561118134336) (lf 1466523) (lf 1466523)) (node (lf 999920077649821850) (lf 936839992360697894) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 8121131097) (lf 91270471270436) (lf 8121131097) (lf 8121131097))) (node (node (lf 15637717129) (lf 1116988373153112110) (lf 15637717129) (lf 15637717129)) (node (lf 1035945575395639430) (lf 864791188308672542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 134153707094086) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 136347495546947) (lf 132504104607919) (lf 132504104607919)) (node (lf 123159329734856) (lf 7896125297933001785398) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057627309) (lf 6124994650483552600078) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 98967589650476) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1071941932861472780) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434528969722038816768052) (lf 9003056024455457079316) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15033958556) (lf 109964249595934) (lf 15033958556) (lf 15033958556)) (node (lf 16980123837) (lf 117661435084876) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 936849887965347896) (lf 14832804045) (lf 14832804045)) (node (lf 136905641107641) (lf 127554355527716) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745452171) (lf 1080971125033140276) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 112155421147166) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 7674674271766769500168) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 130857722298476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1117010363385823299) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262711230546) (lf 8855392024062220468288) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175194343) (lf 7969741115451901263886) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 14227767363) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 112161863598126) (lf 8120639541) (lf 8120639541)) (node (lf 119311441764553) (lf 1107970730014720014) (lf 119311441764553) (lf 119311441764553)) (node (lf 134705544077493) (lf 8781442895090918227990) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11611185285) (lf 878297596391964716) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 972886381565771846) (lf 1843297) (lf 1843297)) (node (lf 139104060407996) (lf 8560118009296671146032) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 6936768500368374268044) (lf 1080963973643788342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 8855247897879028072492) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 9076897090125446414440) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 1135014320695902262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 7527172396562072010796) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044900) (lf 9002686724887965515788) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957888523) (lf 3514795) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638464533) (lf 1117015863829921888) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711230484) (lf 9150666030031676768320) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1080995317913796782) (lf 7969786151448175050766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117657878806662) (lf 15033720928) (lf 117657878806662) (lf 117657878806662)) (node (lf 136901614297269) (lf 131953073193006) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622493385) (lf 891797948303196180) (lf 123709622493385) (lf 123709622493385)) (node (lf 9298262528114529304756) (lf 8560117995003019984918) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368103) (lf 94568939372588) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 1107994370387132486) (lf 15101321433) (lf 15101321433)) (node (lf 16510730430) (lf 127555160834096) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 131403519221931) (lf 1135014321366990912) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 9150449847353957941294) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175145161) (lf 9002803818478277361676) (lf 16175145161) (lf 16175145161))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 95667980976156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 9150666041026793046100) (lf 65426915254295) (lf 65426915254295)) (node (lf 7583965233) (lf 6493929535256949604372) (lf 7583965233) (lf 7583965233))) (node (node (lf 1261056277933637640) (lf 783712101566103580) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1107970730551590934) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781975) (lf 7969930271034297679894) (lf 16577781975) (lf 16577781975))) (node (node (lf 15637733541) (lf 900815593925050414) (lf 15637733541) (lf 15637733541)) (node (lf 47834058006599) (lf 9150449837458353291292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 9076428662987640897544) (lf 1876131) (lf 1876131)) (node (lf 1729448235124916288) (lf 9076689898154307928120) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 1008918473160097859) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 8855355988668131672116) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 9002947933666353479692) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 1335326) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 12885426206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 698139315498287116) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 9002839851673342902292) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414155484147122316) (lf 1134992876326379548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 138551351017536) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1107976778201088038) (lf 6510321693) (lf 6510321693)) (node (lf 8120901689) (lf 6789194542823244169252) (lf 8120901689) (lf 8120901689))) (node (node (lf 828759099600830600) (lf 819754092724666420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745223) (lf 1116992771199516702) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 7674521149379438624776) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 130855843250256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880044) (lf 1008922871206674499) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 7969669057857863204878) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283269) (lf 13423108168) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 11543363628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 738675560569667598) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 90170020102166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 352291) (lf 116561319460894) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 14227767374) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 1098979474550980664) (lf 16980353181) (lf 16980353181)) (node (lf 9187586568371679461560) (lf 8560262117887677497380) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 59926672416805) (lf 864791188510081078) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 117653516173342) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 127552476479496) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 9002947965552190685254) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 954868679756505152) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 9298059827641410191404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 7305649320498383061004) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 1135030259721961539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 1135017065582280776) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 9002839848374808018958) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675913) (lf 16107462768) (lf 1543675913) (lf 1543675913)) (node (lf 12953526453) (lf 105565196386356) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627905638600) (lf 747682760361295894) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798705064518622167126) (lf 108861718052886) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 88859811120685952352403462) (lf 1008900880973979692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575601) (lf 138555109113976) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 1071975468972752984) (lf 15101305041) (lf 15101305041)) (node (lf 8389599345) (lf 8781623053369664536624) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 109956397858883) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 9298059828740921819182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 7674674273965792755724) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 109961632350236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9298276037806919712880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 6125057704176870785044) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 819740898585133084) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 123157516910646) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 8707836062781040951318) (lf 2039929) (lf 2039929))) (node (node (lf 15637880999) (lf 918829986596020270) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821732469624815622) (lf 9150666010240467468316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 8559928836122088685576) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 9076770962947600744504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 2617434119) (lf 2617434119)) (node (lf 1369155863667154990) (lf 1117004870861127756) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192777) (lf 9298239976024551850036) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639725) (lf 6051198666989325418510) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 14227767326) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 792718755963994124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 127553281785876) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777399830) (lf 98966985670686) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 117661166649416) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 972874286937866288) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554777) (lf 9002803831672416895012) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1044936280432230536) (lf 918833285130903604) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933703852041) (lf 1135012667535654942) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 6789194527430081380360) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 129756868477016) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989884648439812) (lf 3539287) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7717953587) (lf 1135023665269669972) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 9298276005921082507318) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 9076473702282449567758) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 13691543628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655861) (lf 131952938975276) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 10403037198) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028021) (lf 7969741119849947774998) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400995) (lf 131948912074782) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 16643981390) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 14496784472) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 118758396592166) (lf 2072701) (lf 2072701))) (node (node (lf 90673421238059478307651596) (lf 100060793167926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874766045382) (lf 1135024762163740702) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577798375) (lf 7969885227341442498568) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 9076770970644182138950) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 34637770711055) (lf 1080969474624847936) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 9298113870836938735660) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 7969741114352389636108) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025331) (lf 1135039058432458864) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 9298239987019668127816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194665) (lf 118756785979406) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972877321) (lf 16643981379) (lf 5972877321) (lf 5972877321)) (node (lf 1116998273120780468) (lf 116560312827956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454554312) (lf 891797948437413910) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130791) (lf 129752439291926) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282290311) (lf 1116987276527599660) (lf 12282290311) (lf 12282290311)) (node (lf 869299194305118384) (lf 7379508363183486566428) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843843) (lf 1099009161364930670) (lf 843843) (lf 843843)) (node (lf 8389533761) (lf 108863999754296) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 1080973869248479299) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929432590) (lf 9150666020136072118318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 118756651761676) (lf 16040943787) (lf 16040943787))) (node (node (lf 95667109314694) (lf 3539325) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508519) (lf 117658213859356) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 747682759421771784) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 8707601874500905631764) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286173) (lf 85767142006812) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 109964048269376) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 828753601303609382) (lf 1728715) (lf 1728715)) (node (lf 8121147481) (lf 8781695096670051434518) (lf 8121147481) (lf 8121147481))) (node (node (lf 15637815461) (lf 1008901980485607470) (lf 15637815461) (lf 15637815461)) (node (lf 963880284776317062) (lf 95662746484766) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 117653516173379) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 8855301946572114755638) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823917) (lf 9002677718788222386190) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3557007381) (lf 12080930868) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418983) (lf 16643981342) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 936833944040112140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867061) (lf 9002902902068126203924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1573020) (lf 107214597963806) (lf 1573020) (lf 1573020)) (node (lf 12953559221) (lf 138551887888456) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 12349300792) (lf 15101305037) (lf 15101305037)) (node (lf 136905775325369) (lf 108862657576996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745468587) (lf 963869282075697204) (lf 11745468587) (lf 11745468587)) (node (lf 12101532535098123534344) (lf 963880277192015902) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1892455) (lf 9002803816279254106120) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 129757942218856) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006739467) (lf 3473755) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 1008923977362178134) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 9298077853035035983936) (lf 16309182611) (lf 16309182611)) (node (lf 13503521126143666995246) (lf 7969732108252646506510) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3691175955) (lf 639043) (lf 3691175955) (lf 3691175955)) (node (lf 8120639543) (lf 100067235512366) (lf 8120639543) (lf 8120639543)) (node (lf 8120967257) (lf 1044920335231418382) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 7969786155846221561878) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348923200854310916) (lf 138546787147806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 131955623329876) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 16375832692) (lf 15101321431) (lf 15101321431)) (node (lf 139104597410012) (lf 101166881374256) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 130304007577741) (lf 963877534855512118) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769480) (lf 783720898397323308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 7305550241306580729868) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 9076843038133824847960) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 91277957880799342247591950) (lf 1116998268757762112) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 8264961095818015064110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016101) (lf 7305703363693911605260) (lf 16712016101) (lf 16712016101))) (node (node (lf 774704907278172292) (lf 3342709) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025301) (lf 1135043453861691459) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 7969885230639977381902) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5973155861) (lf 16913031292) (lf 5973155861) (lf 5973155861)) (node (lf 1007677) (lf 136351522422836) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 972859991139221526) (lf 778323) (lf 778323)) (node (lf 136905775440055) (lf 8560181045397803286550) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8486322024707295297670) (lf 1135014320024813612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 9297969746852769595420) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 6124949611188743929864) (lf 1892581) (lf 1892581)) (node (lf 8120967233) (lf 129754720993336) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 1135017065582231619) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 9297978767246163886132) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 7969885229540465754124) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11678113926) (lf 3277185) (lf 11678113926) (lf 11678113926)) (node (lf 93694038668630720082395158) (lf 11543085086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 972862740790706184) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919390896) (lf 9002803822876323872788) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85837127663780156267462668) (lf 1008892084880957468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 117660629778496) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 972868789379727398) (lf 1810525) (lf 1810525)) (node (lf 8121131065) (lf 7305658340891777351716) (lf 8121131065) (lf 8121131065))) (node (node (lf 12416589961) (lf 1116999921649516590) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 918834384642424862) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 6493929528659879837704) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 135253218738246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 136352529055822) (lf 12953460909) (lf 12953460909)) (node (lf 131955422757064) (lf 8855355989767643299894) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127590605) (lf 6493929531958414721038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 100067101294636) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1107970729880502284) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028083) (lf 9003074038853966594068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1835200) (lf 112155286855710) (lf 1835200) (lf 1835200)) (node (lf 12685058221) (lf 123158993305676) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 972878684984377400) (lf 16980353237) (lf 16980353237)) (node (lf 136904835801273) (lf 129753378816036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15772016811) (lf 1116991674574110772) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 963882476215304222) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 7969822176946659196936) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 134156257230956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 8855401031261475225664) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192058031) (lf 9002758783581515202574) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650327059) (lf 14228676692) (lf 30238650327059) (lf 30238650327059)) (node (lf 8120705081) (lf 11677581358) (lf 8120705081) (lf 8120705081)) (node (lf 136903762043093) (lf 698140415546802196) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040563618513108) (lf 101165136543766) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15369347237) (lf 810742501865848876) (lf 15369347237) (lf 15369347237)) (node (lf 1581247) (lf 131955757547606) (lf 1581247) (lf 1581247)) (node (lf 6510338137) (lf 1044943975603830854) (lf 6510338137) (lf 6510338137)) (node (lf 1139544861982818492) (lf 8707691961886615994416) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8707709976289488486564) (lf 1080971125167358006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181295691) (lf 9297969755648862617644) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p30329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ce25283aea2130594884486b8a4e21ac4538874a2e3177c88e516f80c2411a88fd11f10b945b60fa8340a1c3019c82247c58f8a438430443b98be20e7c1dc44cb873e019426583ba87730efc1dc516b870e055a8b4c389101d1f2e45487ca9133228444c51678ff20932407c165101d45962be9163870e057a412c8b9104a0caa88ec16522391f0e03785eb07321f143e1882d10f620fc3ff83af01fa448a8b0c09d01d5457e1588108a2bb172431786a90cd5456e2f1842d075945662d88686a2af0d8c1525155856a448a8a9c39f0be20f941dc449d891e145a24cc4990a5612728a8c03500e9453e1ac81fc907702c43e7883aa29b1684343480f8316093c3fcc80f0ff1452e1988234a29300cc03a5147856a06328a2c29f091e1c128a1c14102ad45062d685af004944fe1cc82bd21fe448c886d10d107944f60a08039014144ee1ae8778a2731c442dd5137808e445216dc6c906810b5e16b82db068142b635491308eeb199c3358775215944d60a080eaa26718bc33551318c5e1a1a897c6a90bda1a1a896c3850f1544ae3548686a2531f643f2512783be0d02892c1650bd20af40c6512382ca17ac0c651218a4e21cc88fc8b110fe161288ec20f0315446e1cc81650bd606341d782b1093e1cb288cc2090181445e41e910d031544561cc85e709460eba889c6970c0d444641e887b11261d0c3024895912a2002887c72d0bea4252886c87b0ffd12fe2998418897712fc25d853ca21742e444551098422062a883c5b10dfd135634185ba89a7134c29884d4a20b019c829510388da1342880c2bd21e1225641688950c0d43fe2f384a9075d43f643d87c285d317ec02d83ba85cf0b9c19a82e8a157058c85550fb8dfe09d433850f182ca43c287cc0af21ef1ff43e7c8a10f9d43d60068009020943ce0048106a1e3177c027818ca1df1b143a8872c876b0e7c1da50ed80c20ee2157c7190e360422155c2af065e0aaa875c4c107692eae294810d87061e22084c10d002a0422384c71b20fd1c0e36d86d7175519c638485a30e0519b633885a10cd943a6196878a900f11542ab8422859b227440342c9859a0b241a050e787020b82872c0c5020d438e3a28ea0a1c320b444a417782c600bc0f58176a1bf1b0c86ec62f0cdd436e03c80a2a1b305b40cfc5fd033d424e1be9092903f229c40f50d7826a04c4050446f88de1b4286ac0790171434e0b781d90049430602390c0a1a3005c2dd50cf8bd60eb61cc83aca19b09c41a050cb86660cfc0fe50c982da17e42dd50c7817e1ef2452c3c5114943161078afea187430c59086d5162d430e36b86d916f51fc603787f111561efa408c8a1102142fe05f888a90b321ec42c480f9152203a452c8a5217e01ba42ad0b910a943061cc83ad107301bc41c90bf91521ef285ec1d7046922ce459885f914e217a452c39902ca1fe441c818d0e1a0eba3d9c7b3114942ee0178dfea17322a441c50b78a5e14ec20d50b582c605da859c05700e942c611a8686a15f1a1c0eb8340a15b07cc1a046c78d8e14f2855c2870b8600c40bc50a98df61dea054c0c501d50296052800b0151429e2bd872b0f1142963c382d10479428e097837701f2053a850c12f06f202b40a8509f8c46115c361509d86fe426e3888788a1331bdc37285baa12f0dfc2bc87890bea0d742ac877d0c5e422284ac5792121424e0eb8255047542461bf878aa11f12bc846d0370fcd422e2b1877ca1131dec3be86c50b9e16ea078c25d0d7903b6076800d01e11eb600d801501711eae00387ad0f55421e31a8404877b01941de50858e221e2429886d08fab229c3ea43bd873e132c2fd83bca1070e143c650818b8605da833c39f20cd41fe1c18786a0fb123c288507b86b6056283cc15f0ab6055a83bc279068141d613882e2a0e7031408548239136208a1dbc39f076d225e4548896a0e333e429e506f820a006c05b506d91561fc21dbc4c307b60eda835c3dd20d317c482f506789860f6c1dd5065818e0d02831c03d054603ba041c135010541861cf83b6a0bf0e7c1dc505d8bee17fc11b5053873e414a82dc17d004941361be83968fc741343f150598862415e3da87e8a0ab02e400d8104a0a717fc1dc505182da067a827c0c50209413645c887ca097157424a50498bf6411e1cf83bca08b0e7c2ff83bca08705b42ff819ea083155c22a841a8f9322843e4484d9172213281fc6c50dfd40f62ab841a917b228445e503b8ab20d8c3be503990fa219e45c886690a31f6443f47b58f6a2142402c8b1100940de3d9886aa06b09641cb503386b2408a818c817114e1f6a817c3150c521da2816c135017140ae1238afaa05318bc334502783ae08da45ac5ef0c55198e0eb866302fe07fa3dbc7b7116940960b781710681408e0eb8202a01f403c5a95021866208da80fc36f2015407641887d991621f6280dc17b06be07f240ac8b1102940661d083a30a79405e23484aea02b0e7c2fb80650771404e0eb835f0681404609685530275403e1248ae2a01b2d2c0568ac88f771eec43384aea01709ac16048358fde02fe45487f8817b02f400980be8f731ee441a480b913a202a404c8b9101140262368496915f22c44575007905e401645c87e28fd7221c3f547df86be07fa3dbc7b70fbd400e578808d16c54006097856f06e6053a7ffc4010831) (ReplayFast.packedGroup 6 0x108e1ef8074883b10742968422917f17ac0298211084a22fa75ac5eb00a602fc88c818a9ceb08c4229c5f920a10146028917281671b7c2dd40499cea01240d88049035a114c7ac80b3077e3cfc75a8f5c83eb07d43198ee29d6b01342138eb50e8a3d4275ac5dd075a42e44458f490d4a182a41dc04d22b6084c41d4e7784e20a92229c0b31dce01240d6804900b202cc7ac84531e8217e482383ee9173138c5c0488f84f211ba229cf3f01660efc7ac8f391ec63d8445c8eb50c16223c42b84531cee3d827a1c1df0b753d068228f649e7f06a40244f3d84262bfa79dc5a90ccd3ce6024805920893ba631b8ee380f60782770c6f509253ad67b187491ea53ace1c183409d5f04dc631c57d02b12f9e5f380f918c539e62ac87769cef138c5b44e738bee411a738c04f228d393e14f849290b320ac3eb404981660efc03880490c520fb41f281c3038a21647278f3b0e8e3d02727ce4f1ce61d1c73b4e4f9eb2012c7278f61203e3d32727cf591c9e18343a38f529c9f1d1c7a348599eb221647388f3f084e2dba42ccf5910b239cc73b8e4f0232396a727ce77023e4394727485990b218347a98f611d6a04648728ee890b33d2c7a68f47084e3d9c84b8ee30562042c062811f1d5d01260248f5c907b155424a460d8096407a024ce751eb202cc41e8eb300923d0c79e80b3077e3d647a4919921fd01261df88591cea01243068f391e7e1a942138ee090b301c41df83e31cea39e47a288591e813ace73a8f59016620f47598f43077e415479e8f5920de457c1df90971ead3d0e1f187431eb53b862ee918e8c1b18348678f4a9d670efc73a8f3d1cf33d24306d0ff0d4a02fc306483d81660efc7ac81bf1d6620f473c8f431eaa3d9c7708f629ecf109c8b84ee1837e0f8c7b381191ea920f673a8eb301663d6479e81bf1ea201241df91470ffe02fc41e888b23263b847ad8ee787c63d5a759ce751d663b9a770c7491dc146663ff883d23263d5a867d1932172433a8b4c55708313d1621490470bee3d12867c88b1dc13ace05983bf1eb23acc79e8f57084e433a759c1bf016601c41f18f511eb6047c8728eb290b31a842c1845310b2182a840c0fd075d02ce840910d01663b9472d5081a28a02cc7ac8b4b20df109c7ab50559dd2109c82a4ee5969e03ec5644ee18d42182a43ccb4f01fa2c92059ce75016606c40598059116241bc7ac43b184322eda059cf3d233207147a88f59221a45148cc81c3038a3b8402482b51dca109c7ac910d1dc2012415a8ee50bd621e43ff883d07623d2407d80b29dcb3d2c10786a707124202770cee91dca3b84771804d0bd6083c3539168a3333d648a2906ea32f20f407d83b0a31f0eb4885860aa0ab3b840258ee920aa3b8a8b8c2b5212d455629885928c1b222c305c60d0b2a182a7b2c429084e3d928a2c05b20c122ae02d88aaa27f15e42c940838806020a88dcd2f0a79445e3d787fea21b015c859800d020d41be8378f56a1ff012c8b850f78bbe062a867d15f212d216642c8892a14b17dc1dd48558bba1a941d6885508a502ce025820f031643dc0595097a19e44348915081849e1fe40c44eb59ec2047c75a506f87863d7282ac5eb041e22fe45f90ce9d63187c3a987590da216ea757d18f1d62393c757901fa32617ac10788bf907e20040c548b99e961a947b148b18bfe0eea455c5f107752296029911a8eeb173c3ba45e98bd2229226ac5f509a922a61c190a4914f178c88b48a180ba41ba44ec05d20a9226e02091709113011488e48878eba4512442c053227d21ee1cc90fe90f3014c8aa416382c6420243bd097212904ee096813a829704bc0a54151825e05423b9c76d0ee505d60b1817482f3058c0bc413d825a04f209fc12d027d04e60968138906f0bb480f4153825e054a0a7c12f029d0536097814c831f05940c7418982ca06221d7c399075d062e0b2818a8cc7094c33143b187320ec23f6c8370fd91f8641b87e090c7221c442482d910e218a3d8c82d0f611ebe43d87ae907b21ec41e4849913a2122420c89d1081205e4538816905322c441447a991621ea2422c8b1108920ae45c882a903722e440d4875913622fa42bc8a110ad1f1e45587c6800f22a4003459d91121672293c8790a4d21ce43a852690e321dc293482b90e2149a414c8730a4d0cae415832a904f20a419547a9904e0caa003c7a9000d1ebe3d780068f631ec400351958b6219a28c9c5eb00a6109c1d651918bee0ed28adc04d22b5448e0299122a26f0f2489b50ed873e43b20bbc5c502ed433e02990cea1d315e487450bb806242ea843c3a1210d42862ba90a0876f01941db506780ca419a067c133019d07860b781e0880b0e8420241478262051a0c2c16b03090eee1cf83ba84fb05c413e4479874611e2265c5fb0995429e1c190a6a087019c821518f809a014c738518d86760cdc171420788da1332100c2010662081a8c5c5fb20bd462602d905ea30f006c04f518580b6460e2fb905e85d30f8c1cf84c105d14606317866685bb0b740824801905a20028bfc035216545f602a8074a17f42fc304517b8d4618228bcc5f50c5e16ea8bbd10b0c1143ae2fd90ea90bb22c442e5175a03a0e2a8b9c39922e543be2fe82d121dd06360b2818ca28f05942ef9146a22f05948ad8219222d067e031816d05be067a1b5c14306d5)) (q (ReplayFast.packedGroup 6 0x1dec33640039a92000c6b9417787b6460a001c94906660cfc101853b0a5e49740018cd303d21d248bb842124d249946b7894b07d60f7c6b881771ad549a6297853b0842334c0f492651ade252c8c18d6b02ee35c434dc6af08bd05de2e2869b0bba0f1c0bb408f80ee023a8bbc003197505de7a981768e930ccc19f820319a614ec29784210e921f1609891b08e9307a44a5441f8b961d64315400399a649744a480270006107c3a487c51ec6431e8168cf69ec7011c34d85bf079617748bb47c59ae21a6c2df83cb0bba1f148cd4749804e35ac2fb905f077e0f6c3a48f49a05a33ba3a4c0411ae21d2410790f7218e466a3a4c0411ae234e46b7869b0b7e466c3f890fd1a5a224c0d1860b0e92355a60dc3bf07a246dc6bf40038006107a601c3c51ad9107e29d852f083e07a4199833f0406252e4a58ae4800749a492e800312911f266788f491a75000e199800303d20cfc1018d770d5e14bc199877f0d3a1dc460d40038b8a3d8c3f987c90bda07a40138333067e080c19c85cb24d6023c00180770fe20efc93686af0c561d6c3ac839718060f240908d59236e33b2601cc031abd49b60f48333067e080c29d852f083e2b92935c02706660cfc10185cb0b8a17b40f483330672252c357926b0c561d6c1cb8d5718071a741c48c02a4d70efc1ee87f1008e35aa934c9491a5a00f40dd8d5702363412933c1351e91499665d80371a59498e16790f48183030483847f984221794022824d0ff2062a92ec53513870ce43c549b19362084c1078d42936314ec29a852f0a7233a41089070931304d40604949929235224c3cd39041e33ba4a4cd7306660cfc101925d026604d44a481e703d2332c0b5802503d214bc29d8421199a0cfc19c902d046a33144c3820f0c8a26c24c3cccd067e0ccc19c852f046a3314107877d138525f6863806e92930ccc19f820324ba40b44a4494b9ada10246694949867e04cc19c8135046a25f44a58025130e498c4a4494b9312252c931c0ad19dd4986343925fa05a08d292ec133026a05b40128d7319a607a4467497d826604d44be897b0049053607d814ca153157c1b190a8a4b7023409e52598c9219542dd5249887e150c046813d239a492292bc5cf092549561b4856724721df436f9246a4a7207c41952518c6a14f2927c54723bd49361519230a4970e8420c52498a864812923c6530c8e16ea922c6e70df216ea921c5ab0b3e1c12920c099028d48fe3559132a47b158437692389167152c36d8773116648da91dc631080948e61b4877aa46f11a426f8480a46b469c29e52078ace481a0f7c345048607ba919c5b10e0d48c62e98184a45f18943b4522d870a48ae38c823d8af61e2211cc23d066e08e20f7c1d503dd48a6234882aa44f1a0489652258b9a0612911c579225948862ac877ca43f1b6c147521d88ea033a90dc35d0ef9486612281d50c8602340f75217899622c417152098af642428e8c3790cea15d41fe80ad23a147561a891d50db61f8445b9208a42b1dec3be91b38b9e46cc33552138d9611e2908c37701f20b128e0c6cd2381203637782a684432034110520f8e361e2240ec7a9103a0afa406c7eb101948362e985d10efd482e0ea824503dd4826322854f0ee5481e1b4877ca40b0ff420752038dde1dea900c5cf226547fe0b981caa3fb1c94394864b8cae192c2dd51f18ab20d9c2bc83830efa1e243c5864f23e147ce1b391f2a3f705ec15251f98a66107a8fbc467092547d640f87e6a3e715648f351f18bea42228f7c7e110c9054e2ba80ad02a547b60bd82a6a3d711b426751e987fa10d28f3c65b0ef94796032904ea3c7415c21a51e18bf60ed28e8d1d10869477e06b813aa3bb0cec0ff51db866e07fa8ecc85f08f91226244853c850703f416041f1850607c28ebc817051d47561a58549011a037409f51d3a39a04fa8e8d05702a5473e20791cd90921f728e5c5fb23114726202853ca38f064411a51c580ca4182455c3e511553f7e2e58fdea38717ac0c547f18fe23d8a8e0c0c704f946868d08340a2bf457c89151bf81fa448a8dec02d0fe246a2115c22b0179209e2ef804521ee063413583750442202c41351bb8bbe170c3528608a37315e43c451b780c2460a8dac7b510e146ce2d88704a36316440ac480380ee062405780ff0f55085e2e1802d0bbe01043df87bd20da02fc0b18179113643dc0c6826b0696085410b8825100607ba8acc5ab22b146be364827ca35b21a425551ab8d46182a8d4c5c31ec5469e03e9086a34b17741e5802d2347170c8bb51a18c6e07828cfc5b10b421c128cec5c30bb21a447a98f62a33700a4020806ea333433c87b518f805201ba8bbc7c500dd12f625e84b70a7945ce03090d4a2e30a740744f678bb21a3c2128f66a2a7017405c407980f2017c05c5147881e212443845c78b8e3d8a884c5e52211439614490e4a233019483450458be24112872c5c702f1433e10480bca12f178c0148425218141be200863aa0ab01bc863818aa08b0f74876501f8d4a0f0c3044f67a2ee0eb27b2c05922913d8e01781e521693d8642f88729dcf3b9c4464f558a5213427a9d06d111a182242ac42710a93d46025820f0bbe203a7a6c14102b13d2e1b281fe9e9308c405b4f45806e01d27a0c03704013cfe19b82029e73016c8a94ee7a0da05e2771c01b01dd) (ReplayFast.packedGroup 6 0x4cc19c813502d600dc01283b9205a08d44c389b3084e33ba1dcc39f1ad50ede8168d3d19ae023c6a4833f02660ccc19c8135046a33cc10788d511a2009401b81fd1eb2079456d408f876e023c6b642cf8bd64302047ccbb1b320ee404780c19e9235aa047ccbb0772030466a83c5011e101c00182cf1ae21724199852f2182175c2f185eb0bce33746668cdf0c5e1aa40b6866711f24222060c2cf077235c441c8cbb1ad60f140018b6d0d52030241cc6a71a91023e0478cba8eb70ccc297862b0eb6071a3e3c5c90f8d023e1dc808f078a35aa3e3c62f0d5217b46658668811f334c16783b7077235c4001853b067e0ccc297808f02e607f420d8d6b22ba030684b8d74811f0edc16783b91ae2000c29d833f066614d42978539011e07f488d909724ed023e8c780291a920edc00182cf077235c429d852f083620e40d381bb1a763564022806f0f7e1ef43e087c7017e20440479109018120e601480471072011c29d83b70a5e106c8c780291a920b3c6b8800324d201bc84b87bf0f821f1c408808f0183069c0b58133026a030431786a90bda4574343817d02f6082401289d1049628ac17d8629149d030629d833f0a6a0ce42978539026a08dc0605269834e06ec69b9193205a33b28c7d18f0f7a02fc6a481e5076e000c16783b91ae249a493a9272a4ef34cc85b915ca4eb425c0f1853b0a5e106c8ae8d74a4e707940f1853b0a5e34bc20d915d1b0644240d38d3aa4d30b3c1dc92691ae1463e6a481e5059e0ee46b8918f24d3011c0228d3b034e34ba683cd590236341a932cd3303763592930c7bf00dd0ee616783b91ae1469636f86d087730ee40d791a4a35335bc1e78d6ca34b0edc83483e106660ce41cb852f0a6a164c098815aa0b7355c0908d6e87730ee465d49e9823a34fa1dcccd313d20ee46a483b713d2000c2e4839f0a760cfc09983330a5e04d420d91370c5e1aa433581fd02d6416a8bdc6df0ef544de69c8029008a01bc3de80bf221235d2877c133026200f48b85053999a350c69d883b19d13ac611b89889b3300a46694d7d9afa365c57082451685365e121824715dd35f656d8b0704922be2659cd851b2e456c67d49ab8bc643021dbc3b724b91d6e3ad877a876f0edc4f48cbb000618bc35585c90cd226ac0d3906b0bda32e465983bf199634c66b583c91add332e199852f24c932e60168029199532ce09a80030b9248fc31786ab135602e40d384071a9232cc0238d2d19a607940378cef0f7e1f1c0474cb3a0d635aa4f4c2cf1ae1252601e924c876f000c1678d49067e0ccc0fe894913d2336c0f1862f0d5617441db816b067e0ce48d585f51a6235fc6598cb9205a08d40d183891ac534c62fa839f208e1c8c2dd4cc3808e20e489b4cb9808e00a40378cb30f820824408824a996f16440ad4cb38d5644c24f4c00306660cfc0fe81a70d5618bc4d5c5ed067e0ce493049499a920b3c001862f0d560ccc19f81fd0ba20edc09a813302d633044d5905b129232fc1998339037618a465c83970e8e0e2451049ab82d60cfc0998339026a069c0be8cb7205a00946598235041e26aa4a4c5ed02d618bc19c833d0a7225241f387530ebe069c6618cb905c63ac49348cb6876f0efc8c18cbb077e05ac1998339067a14e46b58d71079217b431581a71ade06ec3a98eb11a72355c17183971af20adc1c489e8859f0b3c1db88a599760f446b643b7859e0efc1db8cbb079635ac3009052876f0b3c1db8cba87b7023456d43b7826a04cc0b583d3079635bc6b5839f004a00f468283b7021e3452167ccbb19a600a416783db1ad6011c03787bd217240b46ba87f7a2b633ba1edc2cf1b321fdc6b7839f0a6a0ce41ed85ffa1d61e32167cd990fee0b3c2ff80030c5e17440b5853506721f146be839f0bee16ec82387230f1105de6b781771ad517fe65d8d4919a600a42ee804700de1ef487e80bf2172224c938849f0bfe17046bb86a30c161cbc93b87450e6a355c6bc85f5114a43bc69c45ff8bba45ea167cd490d461fdc6a48cbb1b3218042ff9281059e469493e8d30a34b0f6c829d053039517fe66c91a502ee17fa3fbccd3197649fc6cc8d6f19761fdc09a813302d60e7c012803d233b341473ac10f24d634523fbcd491976366473a82cf1a5a46a48ce927d0fee49cc87e86a524ea362a73ac0290bba011c86091bd1eb2109c8168ce6859f180429d85350a5e14e488d91bd233a011402080431b0634ec6788d171cea0b3c0e852839ad64a068338d2ca4ff00a46b58d6d0bba43047a4c4271e9149f68de919d008a01046c78d3f24ce33d293dc087000d49e62d8866ea4ef1cd439d8d790d8a35da93ac029233601bc022804324d6343c9338ce2a4e707948d491bd0fe601040218811049a0824935898919c546966658cd520cf011c8d245ffa05a0f6c6a4833f06660ce419e823b15f626c42ff90511162419c26082e503460c240fe8b3704862b8a41dc077085a20ea8d5c53506721e226ccccbb1a921d0c66991ab00522234449906d21fa46a40378d2d024201146ab81a31a71351e6cc85f90bea351a6cccd990bfa350a938c047075d49be31790c8a4db0e5c0ab4e4f826604c4297853901d6393c074526b8266130c0835269856e27aa932c41f0ef545de376877aa28304cc09a9140929716a433749498b921ad41f3862a8e93))) (q (q (ReplayFast.packedGroup 6 0x8240618d7f1a7635ec12790f68187000c01f83990186336c6a080290bd64152061c003007e01ac0988c1b049e43dc69a8ccd1a1e46f435280291a52243455c806f039e1ef43e090ef1022340412680c324f5093e001803f02621ff43ff881121fa01bc0148ccf02ae1a941c3824e9837335c69e802912fa43da444cc1b1b120f2c6bd40739ae618bc00180b100ba017c8cd803f111201cc00180b100be005c00c806b1ae616ec2e881ca911335cc35586890bea17a46bf8cd51a76345c6bd8d8700520f444be91008bd31f0c01485e91a66350469088851b2917a61e5806f0f7a43f485c88930c1622246878d190bd2349a444c87b1af11f0e66d8cc9199a337c1e5888480e7000c058805d00121f0c0148cc9022a01cc66847c3800600fc8cd80b100be01743448d730d56222465c8d331a821f0c6904cfba102448a65cc6890006017402f803f0a6a0ce41e585dd00de1ef487e80bf2172224c1d786090f1217043628d451a4a03f487848899afe335469d8d171af600a41e8806f0f7a43f405f88932202182c6c3873b0d8a3612058d19b016235aa41dc3330a5e1fde84491aa833740340c98afa8163066c8cd8003007e02c41e585dd1076334c014806f21821ef487e90b9112632e444487f719f1222601f806319c621ec67e8ceb0bba35cc2e880190ce618bc44490c919f6407a65cc00300c635cc213842d11123464691862f0bf232e2444c03f10f635b40c38d471ae635d43178cb890773664035800300d217741e5803f00de1ef405f90b9075e127c41d915f19d120ee1e585dd000600fc03787bd21720ebc24f80bf06720cfc11a806b00d220ec8af8d34907717741e590c1084e35cc29a833921fe414c69e862f0d5649d2058c003007e354466d8cf7005234cc03787bd017e02c469080631a8217ac44440b19ae6354467b8cdb000634cc41d8d910c5e00fc014806f0f7a42e40cd85d12336006403580f310f601a46ca85f921921b146c980b1041244c43558d890346109c3888d630e7e2dba058cd731a6620ec6c885f90c5e00fc014806f0f7a1f2c03b80b1084e362465cc6ab13a3064c343419ba336000c01f833f067232e4945806f0f7e41b44e8819b032608d24e8cd7f1a9624940b18d2e8337000c03581cb033600fc65c919b251601bc3de90b91ae2177486089d119ce419c88d91bd0d2233724e8cd730c5e1a1c34486ab20ce27447ac528b9ad634ce1e58d7099cf339c8ad8d32a237446c6a58ceb1aa2354c2ec9289885a43028cdc00300d6019c8cd81caa50f1794884818b043233aa8cdc00300ce0194035919b039d4a1631785f70d561a1a8cdcd1521de043c682400799e6346466b8d3d233600a403b820f000d33ee2e086c519f5466e037919b00e54a068298d34a4ff1ab493f527d826204d493e527f8bf208a4898527d83ee027a6afc1131abd49de20b90d68bcf14d419f8339047e14e42678d1d19c6343c68b8d231a4e128c10c85e69e9304cc09a85b30b6a009261ac53501e614e426b8339067e08d46a68ceb1a9634d46a98d551e9208642548c34a4eb1e24939c5f50d0d49a601a80eaa42b082405f818a800f001c3de4b4f894a2d3a8d8caa915ba02345894835906a42d28d1c33f066604c409a80a1014a00ec0ff518f826604d40b680670049062601980a081ff14ec098852f08320292003c1650f9602fc0c58189015e165c07f8006a2e30f442ef91a298370f1460d516780be08dc05e512f9a9a362c8848d3ca23735441e58d4aa18b0f4c6b7509799ee0f0c67850039ab23d2621484271b053ac62148cdc9c9f400c55d4d598a7614d4297853919e641c42128cf099b3139c07d8d1c90ab0f0c42a4cc78eba1dea5fbc13102b126ce108916722111d262138afe8bcf10b461a43b78e321332047ccc90262045c8d88cd880e704cc098802b197245c46634003876e023c2f383e9000601cc29d833f066604c419c852f0a72055c0ac845b20820e5c0dc8e4f062a0c3c0fe84951ab1179e0478333067e179c0fe817d00e9179e0478f450e92023c1db8d49026604c429c81350bce1f144658aa5119e009401a904b1a0a03645744989a01a2bea3a4c3b700060ccc19f808f136600dc0fe8749247e3524099813106721f140ab8159072e07140d68309046e04144c489b117ee2bea6acd2150cd92fde0478a4f0a6a14e45fb85fb09a245123a4c003076e14d419c87490d561e2a5fbc3b720be164452747498006173c199833f011e26cc01b81fd0a5e1d22527cd6b1ae20f1c6b749b380ea023a4d6c3c31ad5261e21388f8876f023c1db833302620ce40d6926c92f7335c0f28f588bcf179c66948b381b622ca1dbd02d076d249629d85350a5e14e466a81e522350ede6a48987076d175e67b820f1a810ee6317912e876f2fdc19c833f046a0ccc2eb81fd02620edc4bd8925011a42dc4d643b7876e0ce419f82351366023c09981350772293c0124bf786720cfc11a89b3076e023c6a48cd5199a3314107839f026604d452788d10049293e29d852f08362bf457f843d00e62bea4d9c3b71a920cfc19c902d046a26cc6668cc5084e43124d9c339067e40b411a83330bae07f41db89b31a9127462138ce6936734b46778d3903ca109c1078bf691ab2d24557808d15c520e619f83391d61179e0f28d2c8baf0edc0478d49067e) (ReplayFast.packedGroup 6 0x199a095cd73004e04c409a824e811f00b409881351b3234b420b808e8183009c6b9812b24ee03040958047074a3524126807900de1ef485c82cf1ab2400c8ad8d8a859f43042f18d74849b0cfc19c8237017a085c1d290c11ab2400c1268d3c818304ac6b980010b9218bc35482cf0cce19a40f181fb1a5a35cc20b85ed0d5218bc343820907ce064c06043e7808e01bc3de8d39017e470a167cd730256009c16740c1808e01bc3df906d074a42d42ca8d6d01824302167c131026a0284332809e84970064868412b9ae600040018019002e04ac31785ed1076092a14ec62f1075092e0018d73000204ac0cd805f0b9217b431786a9008e01bc3e088110f7a02fc6a4833f066619a40f181fd0d0e082412591c303760e2469b419b8bda18bc354833f067242c42f686a90c5e2744001412b8336011c03787bd017e000c6a4800102560b3c031829d0b2a178c66e8d230fe20454932429d808e01bc3de90b90a7614d4297853921820ebc14e90711a46109c2528d8b07ce363a14ec425085a33cc67183e7094a33d2095c04700de1ef485c80bf0006017c02e812b042e0ebc14e8425221234f468783e7094a34fa14ec04700de1ef485c800300be085c1d7805d017e350c8df8d22842f178c2f58d428337011c03787bd017e000c6a480011ae6030c10b819b00be0174897829d217202fc0238d431a4617ac67d419b874a000c167819b1ab22d2a10bcd730002000c061804700de1ef405f8d490b921ad410b82cf0be6011c03787bd2172069c67387bf20da0e9431581af1aae4394659841f0e9a35e46618d6e859f0e9494089b12385085e001833f0672459a095c2cf2182178c6a140c3802e00642e4862f0d5217b42dd862b0a6a0ce484d40738ebe07ec0e340279a9200240018039004e00046b98073018604ac10b8465035e341c2f4811b0012000c01c80271a16176467045e99aca33b42ecc5e32511119600490d500050a7621289aa82c705dc35a84170b221192095c001018617cc0048003025635ca061cd3900e600240008d73030e01140b18d3101860a7441c89b10bb21ef405f9109031617ac6c145d9804e01ba14ec6b50012000c2e4862f0bb1030e004800300e6058c6988187007635cc00085c900d60a741f8862f0d5217b43ad80c282c701cc00480031ae600042e4821702c60a7431786a90bb317b4061862f001e004441d429d830e009c0048839049a33c467988bf19f10936022818700de1ef405f90b9221244bc8c98d8282c7002400183e702c5085e0048003077e058c0bbcc031ad5058e35a841708bd01ce004800300720024039412b801e00442e483330a5e18bc35487f70187199c04d866880e701cc68240b181b603645544073823a39d46b7400180d601cc0008d71079622948628d6b049a002401c919c800335c4039806b1ae600041cf80c3025600040398d730162058c14e80b1073e0e948c780391ada341408e817682c701cc000839f02c6463c01c803b1a9235d4348821682c701cc09580b11a7240b4022806f1a9226c40b140b19ae602c400490d6853b0a7469e80450bb217a48168cf312fa226a2f4cd73053b0cfc19c829c8bb335cc19f83391a9a0a7692f9284849b49dc6b941638f7a02fc87b8d3882570004039824d053a002401c803b02563524352816324ce085e6968d050b8635d42ec8609111a41b4855810f1aae498c68a41638d4a00ec01c839f1ae634b46828cef0b86010403787bf21fa41b444981790c120a2c2ed85d91aee35e46ba862f0d8a173c864412b80e60a7401c8009049a0004095806f008a010c6808d0f24d627a2095c073053a00ec12680851a5a34e402285c30f7e41b40bc8163069643f444987bd017e04ac8dd917121ee32c434781d5042e209a14ec24d00020e7c0998135231e0a742f4806f0f7a02fc6a48d2d1a7205ac44d802500c233ba2f4c133026a00fc022802502d634a214ec001073e463c03591fe849b00041cf807300d635cc061c027005a00ac8c78d2d1a0a17440fd8185053a073a000c0731ae604c409a80011a92093401380c30d4a17a2061c0c31ae509366b98131026a09343e180b101411f0e12686a51ae604c409a85e9a506093e0fd809e849b35cc01d824f049a35ac0588d2d0d4a419a127c03b0012078c127906d02c634b2127d261026a011c02280410f91093609880a4800301cc6a480011ad617748608d751ae61a4421280c300764a0a061d0d70163105c6b640019ae604c409a8001004e00ac6ba86911ad64a0c68281fb249a029c6bb84170b823d9c6b6408f83f6029a039d25d23364a2c05880731ae618bc001805d00be466c01f824d011e335469d8d17005201bc3de80bf21ee440410492731b0d023e001803f233602c402f805d1ae618bc03980c3049a023c014806f0f7a02fc85c824f2332343a127cd730c5e21ec69c90f7041249cc6bc424d9afe336c6a08d21005217ac442806f1b2a1ef490a9272818701cc6b9862f000602c402e805f23362224061824d1afe3504690888524e63652126d19b01622224001803f049a1ffc87e8d9900dd09368cd80b100e622240618d730c5e000c02e805f24e6093469d8d172202361a126c0030162017402f803f0f8617a4014806f0f7a42e412686a51a7a34644428d8c849b344443d8d548187000c02e805f007e)) (q (ReplayFast.packedGroup 6 0x411a149c1ff05260d023e5c7930f2e32a23e4c0e5028d1f1e34285ba8f871c942dd47c186ca027410147bf8d0641ba3dec82f07150ace3f682b28eb7040c3a4c573029d1c7e38a871f0b751a9635287488eab05ec0e8474984b61af2352c67b0cfe16ea162c37d05891a561a892488d230d3c459414d8ae60532347c34d23bd19961af91ec80bb0174083460d809644720cac253032917fe1a88538853b0d8c14e424d86aa09322f4c0532385179e2e48fde8bc70e7c87540c38ba2030a037c29900dd17661ae92208baf159c91c406780ce22c22cac37f212245e43c44195870a1a140ca90268a73154492d44658aa245d492d4197832e01540e544518a9603641aa813a8853064487344278e2a1c7c92c410d8af20432212c55708b2164a1f3c0f920010f96847814e859f15cc07d814e858b0974810839685870e048e342b387fa1524293429d8dde1de2127c35f23ba47b2126c5530279085e332908a833715f40af418b870a1a043c341778aea1e243c2836d0ce6478c0a841638e2e44e2095c32706de04ac1c5413586de090c0ea838b065604ae159821a818700ec0fd81848183173c937408f858a0c841614073870a02f2037c0c7235d017e07d80fd178d01061328156805342fc0c540078bde1e32000c0011976066c6b98133026a00a40019277000e05b4012839f036201ca003c0290006435400383bf1ae6066c014800324ee04d46a480410266023c1cf83e51ae235b401286a5121d00a60388007800e14d429c80290006016c02b84cf00be01bc6a58d111a9e293c5a7406f800e00a4001833900b20cfc02a823500de017c02d85350a72015c2678a4f1dca343c1078ce280df016c29a853900ae133c57d8b0319b22b0202fc0290006016c29a8539000e015c2678d73018601bc0de805e80df0ce402c833f00aa08d402d8d4b1a6a085c037405f8006016c02a833900b20cfc11a89b101822bec5818aff074e2492014c19b000e35cc93b80292282016c02c805500ae023c52785ed0bde017c61a85e6811f05dc6a44029833600a403a4073a1ae35cc09a8131013e19440208007149e35240478d708053066c86b8d73026a04c404f8651008249dc02d805900aa00a402f8d48800f01cc003805b07c6058a003c0730256058c3e2800702560cfc19c805900aa08d41268d7b19e226b44c4424d80aa33bc09580070f8a0ce402c833f00aa08d44c483c31ad9001e3e280071afe00046608d5102560cfc19c8d8902c6016402a824d212e08d42eb874882c74524001412b800e04cc09a83bf025601cc1f4819b02c635446bf8d89049a093c6a0816d004a40b44c38cf6849f093430690c6849b016402a8d410c1a33da0cdc0090066000a0b1c163077e35cc0988135013e02843288d49011e016402a81779ad635b469c860d19dd023e09a81332282023c0128d6d0d4a244a047d02d02da00a447a90031ab2023c6bd8d8b00a6229a095c001197604ac0b1c071000504ae6b980330081030619f833315b606f40fe405f9aea26c419f8339046e017a039c001197501be6a580531aa6015402b8ceb250e344421682190ffe465c5db4041826204d404f80278cba0282003c00119760ce41998131038a49b2000cd730002001c02080270d6a05da013cd73004e001c02080011a6201bc2f983bf1a9217241998339034e332c0d7839700e6064c06090cb1af903061df816280e7000c7a48667082e05da037cd730002001c0208d31077e1724035806f0d5217b406187c70c5601cc001406f800e01046988d391a9235d410880411aea0cfc19c82370f8a017e05e8aff200635642168d7a8083001c1df8d49004e00046b9833f0a6a0ce429c839f0be2463c020800300ca018411a805f136201bc1da8aff011e0304268812b1b160f3c6c7412b86720cfc11a833d02560b8457b819b0852346415a8d5c8337338c15a8cec825706ec3aa90cb16122b6c4bd84f9085233d2060c535067213043c6408f9a7a33a42148d4280df00040038041000601946b985c90be20efc35a862b0a6a14e4037905b0eaa13441da406f86660ce43af8397026232da020d1731ae60e7c013918f00020cfc19c823500be0e7c19c8007077e14d402085ff235101066b9802724ed001e6a480271ae6000419f8133067204d400386b5011e01041cf918f07ba411411a92851362269c6168025007e019493b8339067e08d44d889a5135201bc3df87bd017e1f2c349853b0a6a14bc29c8cdd1a8641c44018d22800f001c020c0c11ad500a619f83392161001e003812b21aa0e7c013918f005201140208ce880530ce41cf8027231e0cfc11a8d4902563d2400380011ae617c489580288257001c0008d73073e009c8c78d49067e0ce401f8061046a00a402fc5f1215900a66ba8d6d026204d434a802903c6029c2038d3922121ff442b8451085233ba014c9b31a71001e0608d49004e35cc000833f0672000c00c8007216e00a48c78061025608d4865915d136244dc57f8eb1198900a60138d490182000c00390b7007e005c00c8d730002172466a802900de1ef405f819b00be34ec8848d830c5e1aa42f6824c83370cfc19c8cf10336360c801823b1e7904ae001800100ca06ec6ab81151a29001e01f80191af6463c03280611a32001c08a8d5c818303046cc80c1005a04ac696424d853a) (ReplayFast.packedGroup 6 0x206c3ec82c1063633b28aec4e922b703ec69a82ce9abb1b646ae4215a00a206c412814b042a0afa8a6c70b0ce61e128a0c5c90b9e1d8a84fc131228137561ad8dd4a02f405c84f51418ace300a862c377218944e617b8126a1c7174c3804e8da1c63a343a18e8aa1c71d1c871504d86120c3c13e40b7a09a02dc2dd51378ba20612897c6150ed144ae1ad902c996f006c13b91a093630c4c4d8417d82fa32da891c561092920de1b788369007002c00480b884974064401853c816f092c00f80b6a23b19843758778a2371b3413e511784d635de1bb8d76a207157c24948a586ca2292880c721020d43fe1ae8f6786f63d9a87ec26b1ab943de1ae8326a1e311cc29e50ef8e2611cc26650eb8da61d82868cd512291432e10582bea18f036c91b50c58fce207c65850c183aa0d2c3d450bf8cba1f02658c26b05de32c285bc34f0ee542c640a828ea15b0bbc1474ee380163b8a855c097028d427e36487c6813705f404d509b86ce45ea84bc2ed104d423e1b38340a1030c34171507182fe080282dc40124e520de1768836a0ab05fc0e4505383fa18bc2e886669abb0d346ae8d7aa09b007400b80b6a097193c33087c28177006c00a80ba9e931c647a4504785de0b0281ac7d90d1d40c6818868e851b0d040b98269069a035c146868e8137026c0fe502d86fe3ac26c4c34d1af640c46c450218d9e11d413e501f84a606441c090269a7334e40e3501d84f60d0280bc5b7004609f2809c01b001a0282808c01b0141400e1ac8ee4842f0d9c10b5001a03a35ea7efc16b02da07227b3c30b072d0c9e2af9176843b0c9c134821c9abb03746ae4f4d84be0d646eb4f4989fe440a7a1c6590eed36661cc8d989e7b0074007809e9ceb158c73a4d8d839236340e74ee586fa0964758c315072d39ee1ae877a9ceb197c72ec6eb0eed32ae1c18caa8167158c845877b0c9a197c0594dd786f63756184839693671bb43bb4539a41626cc29c4d9980a6445c2f44d958c52073a6c8c2c3067610a26c7cd330fb5363601b9230843b0b8c0c3821c9b17142c3b54d8386e60e2a191c2790dc211ba112c2252319088e31e909e843f088c191821e906f360c41b4d8981ba487a6c3c6f10dc21f1a6c2c5530d1d360e929838a9aff1bc43b54d7b869a153406e813a9af300d4074475b86ee1d6a146c7db102e0a326bbc1030ae60b048fa814e9aeb09748264d658b961c026aed031051d356637885ba916f154c1aa88b70499355e00e800f0141355601d803905491f1e34187c69aa700240754d51802600240514d4f86fa40d26a6c01f0022027a073c0e72095352e87a80749a9343d48594be986de0e2a492c92501fa03e45f44d478b6216a43964d458bfa1cb26a1cf7f1e8e07ac70d4079847601e411b4d4180aa4352116c22d21cd34fe2ae84929a7b16a43344c8586ae41324f4c36324051f2e3e589e91909038e2b2836101c50a0e38682829a7711d429e4d398c5201d269ac7e71a671f540924d2f8706483a696c2a50ba60aa2692c6250ec5348e0ea8cfa99bb15cc26f8cdc9a2b153c31f877286571fac1954d118392074402c90509127224c1a04d0b89fe4022683c71b05c93416311876a99fb157420c4cfb8cea088267cc26519e933de31286c2916f1f8445b4cf586fe0e5a641c6791905001e2f6800699e71c3423483e58ae60f92678c1d704a607fa676c54d19d933be2a6834719db036409d4ceb80aa016411a4cc386be097c187839702f60c3c12f835f19850a5e1af85670bae481c14f829722da051a674c0d9246d339e1be8255072d33861aa9010857339ec15c8e5c99bf11cc38986e31219337623483e499b715ec8964cd984e20b8245bc8b70ee5335e6eb87711ba9009e01381fc99ab015c0824ccf8aa6114406c8cce99a311e429e4ccfa3de48da666c81b0fad332e138871b05c5042e02b810a8307060c1274cc990ba1f4a662d1f5058d330e19a8337054a3d3480d4cc183a2072465cc05921b1114e02c845285770e1415d4cb7812e07f2659c4df202d32c607c82c09787027464047c98ac21f223e5c7cb178532b619d82ac99571cac3c64ca986c62eda641c64920dd32060bd826104013196342908285771a1434182ba986b1c6c5d5877a983f1bbc2eb49b18de626c260dc65b240d300e80c9088978732b43ce8caa976f19648454b4f8c521daa554c17111612a1629491f895030cd4152480983b60d0210dc12f200a202410d882483db19040ea81ec914b02744524a4f8c4a09840bd81c893d332043c78c8281c7038c92049d183de26ce16687dc826b1fa480287eb101620bc09a49b183020aaa0a2c145013a48d24d6c6ff055122ce06f80e30049229e1c182710c4622cc384871b114e429c33c867d05c60b9412590c90046041a4d5c63d0831269e2ba90a2934b167c8a64987807245824bec17b055525ee19d8331067e2222492cc6501f62f0a486c2750da122fe5408a850b7522ce13a86e3210922c61398024914f1bcc3b142bb86be404c81282750b75088685083790441086e10d82bb029522962b28146913702140a347c38e521f0a449c40108060782444d0251e860d0242bc37110ad22160c3808e90f7188c360485786de307a41dc275068120e62d1859f0e590a4e1af8292904f401c1c548038d9616ea3fbc41708c11fc61fc83ef00b6)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c22d862707dd0ede1cf83a3076d366e0688ce09b3321242054cd38fb6217c23f4c098b1a301e2bc9018972b0e7c1e783c91f6519fe2bc84248c1317d435691308c0b167c2d4866a8b171714604415b8efa481c2ac815a875f156473d417588d23d8491b405da0721612028c91f0c7e23ca026c1651b31012e3d6805c8063130c8e240298d5e00a422c8dfc805319fc22c80a50d56116c3448cd3006232ec014804b1b3646dc026404b9b4a16fc025804d9b420f1c2c88da2809717dc8c19105076a004c6cf9087041e49ac2c587431b4500a633f8459014a1aac0188da50b7e334c22d8689005236848db91051b36012c6cf40298cfe116405286ab006236942df8cd30d1217740148d9b009601346cf85911b461d0c302888b21720ebc0289115093e36746d382df021100a633f8459014a1aac0188da50b7e1a2486780291c62367a014c053005100c622c80a519a61aac22d8689230a05d40188e3b0b7e02947008b950bbe18244458e3300aa3ad40058074972b164421d8e15180e385c2ee8e090e8600dc302910b172930260f390b4806305d422d918508b2029466986ab1c0200c20d2c013080900c622c80a508b610ec34481a50b86301c2ef804b0c1237ec44681e720da00c2603c5c31c3238540f385dd1ea600c20d2ce3b0d1216fc6038e151bee012e02581a4980f16fc22d86890bba301c6fa80370c12222c85c8591216637e40288df2980f17742df845b0d1201340d28e09006e16445ca91111c2d2e562c890b31c2e014470141a5841e00a20bac45b230a11640528cd30d561a240d28e011c1e38342ee80a50876170c304888d20da00c40f38e3a8063301c5ca8c0902ea42d41fe8551069a00c48e9840c9c1f069472192751c1d380670083c71c6538062c88e3699a71acc70e467f88b202943598e1d08b2029435786ab08b610ec33f8cd31c0202945718b4b16922abc1fe83510aa2103471d884b1ec61f84015813e9c0311643578dfd814a38e2669c3cb24d919fe22c80a50d5e116c33f8dfd0bee460c1da8013210e334c71c458b8b1612f2669c3d31c6e162c66984bc9bfb39042c883d31c7d19fe6fe806b08b2029435786ab0d66116c21d88e711d62b8c5a58b49155e0ff4708864516ae15643be85d90eee0cb41988363166e2c441218afb039619ec33f8235129242648db8e0101ba2d32708c551081e381642587e10bfd37f622c80a50d5e1aac359845b220a38446fe8e1f1c86164471f83d31c0a04847164e0595c6068c0f38e0e9bfb116c22c86b30d561abc05286891c2217741e58e231c4a16fc304888b2172386c7109271093e011c88a8051023a38a47028dfd05a2018c8394e1b9c3604847104e2388b6116435986ab0d5e02947118e109c6308c405e4e2387961a248338ae31c46068c7064e2387962d247118b37071238aa711c3cb0bb22d5c3228e3a9c2344147258e4124da38440d18e310b2204847244e119c46384493ac1e715c549b61e485911c9138862c88e20a4d7177c303888b017e18342f48d9b236e3682933c5ed0bf2072a014c5df005149961b9834304d60e2c10a882ea4c703646c78cec9a4702b4691520386c61564901526186fe1e2292fc0f921460bbc69a47218e420412435c86b096932761458ec09827304c3228c9ca4b715dc8f54d53802a354a929c337072d493e22f8592a49b3f4c3b88fce827304e442885848bc3178433b511f8a8215ac88f9236a493156c0a350098aaa13ec804524199c244a40a752358d1e44a416751f586ba2eda8f6c5470a822ad48fa91ed157248d455d90f70f422ab291cc3850f0d48d62a391ed0f362ae2910c5f1076947b62a391f50a822ad48f6865913662aec29f921b0f3e2ab2837c64d20dd487e05691e299f702b467d52178a06056209dc34d0275332e1838cca914f0c1c4534a4f8626293a42ac04d10a944761b3911c8f7f077c3df501d869a493a7c7c33f000218f4199820288cb0d442324f6980ca485a73ec1332039060e2e581828427084c73e8ea304223a1a109c2131f1e3da290ac01b01d5483e19682e4a4170dcc16751aba3562b02900c0130012027a8ffd1dd1bc947e600d800d0145477e0b591de8eff159c3bf51f58a8a151c55e47c986c21f228f6c5470a862ac2224c8f3089223aa407c211101d47768ee8fcca3bf05bc0ff51dd87963ed28e3c63d0001441e2a1854116b533462e791070cdd203e2f2880e84e709cc66851c38b4649e2668c27519a146fe1b08aa905520a9c0b588b28833159420c51bda37a2afa8cec16b233946f655185ff159546ee1218afa9297167c4a540cf8212033a8d5caf70eb62c0a8d4c6fd054d22e62a2854316c9123627b88b88913123424451a198ea30142ff8ba6a33b05b40e3519b8fb217fa8ccc335065a0ab28cbc7e3029d3ace1388eb2a2f745ec5635193a00a428a458c3610262409445883409eeb13b45b942138426083c7ba4f8f84323e3a8c7c5ab0b3e1bfa8bdcabf04862b026e9cdcf1ba6046c75e517985521b144d6cd2d135945de77b8dd3021e3af26e7cf7b1b9e047475d5175868a0d2457944ab8ad612aa6acc2f7164508561bc812f04291b863708d58a2e716dc2d287049367157c4d94539811a190c29c517186f20b3a8b6c5d72402481a8b3c5cf0cd545862af90990ef5457e09287d10fa6) (ReplayFast.packedGroup 6 0x380c0e8455d80220e8400f869119fa157432e841b013e25261ad88eb84ca40b2348c27f0ede169401180110b6e1c1c07788ff01b61b6c76c4223873e10ec4a4899b11ca47d41bf891f13d648ac47c8905088623ac31183ef0a1623fc13282230d2127ae8fa89dd923e24663c88918939b04c42b29018937f0de491a49bb86220e5a4cdc94911ca47d413288d906ae40b47074949929223ca4cac3031bf5252621f88f8910f035c0924505a1420ff4056843f23c50fc61be8259072e0c3c4ca897113fe2a544ee8d9d0af629ea1d1c48f028d0a5e0bc890b052e141448983a307e21e6c4df43f1803e16cc10b81e106d204c42d28023002216dc1f843a3852e085c282801f0b6607841b481310b4a008c00885b707460fc660f818504fa0d0418a838f110d0e8e0bc8297042e242c48983a30f36266a1d1c1791216244c1f881791216244c1228d23074520d61bf83408a0b175c0bc920712160a5c1b48dd706120dec0988567042e25240088023003e16cc0f0834104e243dc0778147082e14142d28185073e20d40e683f305ae1da4853850e906b1d6431488348a0b0e7c0118019002201d40d481c307de1d3c282810705cd2526120894892eb26544894949929225d448949958f3624624bac79b133625d46918a5e929326fc3cd89ba87e31e6c4ba43a38f36297a14bc179240e175c2b38369026216cc2d280230b6e19ac12f83f1028e07d40fd829707463d9c13e8341071a221e00c85ad20a2004469c8d10874716b42d28019074645cc24a8887072e0dec8288d11038e0fb43154887804616dc1c6904d06810a5e90383690ace051c0fd8131093a0e3414b449d95020e5a1f8c179240e16cc2d2866b04be175c1b4839f0282127444383f108c2292c1f743f1873e11841f848878b4a008c2db848f110e418c4ca449d893a175a0bcc2650bae481c32d83690ace38540a38949121616b40bc8d75072e0dec24e86271a211276011801111d6011c247849d183e03ba0bcc5d7240e196c1b485671c2a051c8fa8d310262008c008838d053e03bc1938dd70b4a16dc4438047053e03442b485b3073e007c037834103c2273431383ef07ea48fc0bc81ad047127364f589cd12ba28f427b925e9c7319649034e318d72118a716c3670cb61de2714c36723cd38966bd91ef0901388e90580fb1a6938860ea8221815a088270fc4412409387632d921a9c370d7467a4e1981d2126270bc37f24550ace2ba812f08d20acc9054e158022007c8fa8c1b014538461d191229b4b0da40a34ccb86ae332a683c2710706341a20fc41f0399367613582f10e1a35da698c1310ace4062665c27106060aa265ec27106060dec1704b958c461b0a4bec31312f91246322869483130e0c665413981b204e2028c8351b3a011c5ca849100a215640c485b30b4a32f41998a8b0efa19ac12983b924b932f66d28b9590220142545c0190022435c0014a4b838a06f44cad25303f9261622088f2930317640ab40519226011c2d985a5130212446d2866700a235ca4c0c5b30b4a15e42c985570cce244c47c88f300a211047e246778262156c603458f84aa40ca0c4c39f106a0fbc0c488c5026236920c4c39f106a0fbc2c783f50cee11542d985a50032007c09b81891302369419980030efa19ac12f815693030e7c41a83ef1b4a0e7c41a83ef08aa19dc1fa801f026e062448f85b30b4a199c00c8333067e000c6b9862d036a081244cc577099920d602388ea9023156489f4677873e116c1f7462d8c5a292c32289948c5b18fc32089848923115447543b78aee133a128c37d2179069e2ac85770b2505e600c801f0171011e02383bf02d1011e545839f076e38245ca8d310d121ad435c86af1c2205e470a81a70922011c7b78fcf1fa217ac108825089231a241cf8f731fd63fb402282110bca0946884862d0ffa226433b4179873e0edc7048835035e32f42488b951a621ae47088389005a1ad43448a8b1f9e17140f381790fe620441284835876e00b45ca839f1c1234c435c8e110d5e1ad45458981008e3dbc7e788351fa126061cf8fb4892309fc5ca839f076e382469886b91c22189435a8a8b07120a2414385a50b6e3f4c7668fcf0e0a124438081e724361df41b389809c2b2a2c7ad4e1195163e1265fc0f901fa25aa65ecf9b15170efc5458cbf17292a2e1db83c9073e38245ca86b50d721abc7dc8f811f762a2c7cb839f035e06ec7b58f57008a00b441ac5c503ce20d48844a8b997a1d1c70884f5151538461cf83b70c4a38268ee83c907a63eda700c57b0a7929de6f083c71bcd29663768e00876f32f47048e1115160edc53b839f14b20e9c6f04e1189f23792707ce0f15421e647068a209c1f1e443cf8a271c1b0c3c6fdc35719e92e565ca8dfa9c1313d46f24e038b4a00446cf902d06ae0612700c3a3220534c665e83bf1a62118c6fd4d31877e34c21dbc57b076d34c65ca8cbf88c632f665f8b95197a0f2465d8da4997b32fc5ca839f1a6232f46d24d31997e2e541cf8d311b4937f620b81f7014532fe65f8dfb1b4b0e841d18da49bf737941cf8fc1078a3ed265fc39f1a6232fa6fac2651d61369e2ab924a9b4b163c6d1c5890a792e565ca839f1bc20f046f14cad86be05ec656901a9b4309c41af91fa9b3f0d6412f902c82d30064008807482cf059c0b487a89b3b)) (q (ReplayFast.packedGroup 6 0x449224877802247c226ac01109a9214600890d28fc70044864469180224262316c01110ed16ee00890888b6700442dd40258022009224ec3570939169682f85a9080914562bd87190f09118e231851517f618fc5fe45158c8a1904623446398922ffc3218c4e883711b427d849287e30cec19882a48743106c3364229802217449374227801a43ca028cfcf1c6e10247e0401f90be211a008c01f0022242a00fc0510b1a161c11340118022007a113c2271386301a00fc229003d0e7e2bc8784852f123c2eb4223a152144200fc223123d00661c1878a80230e7c48580110742089c00c801f0172424c14b815882f30c0c83a416986fa0954813404784ca375a008c39f00220562011c35119d900461f88567073e05e40b4835b008e16cc2d2802300221df42eb866b082e051c0778297053e353a1f8c39f1216088c28a43a1845227720b4c5b3074216940b4866f073e242c023846113ba011c1cf822708ba188c34843a1874205a687b816907e10e860b48561073e242c2d985a5074219a421081411c22118c28589dc88c7011c1cf846287e334c41ae839f12160a5c12c83f08b5b188c3b4444986ba3ac220cc37f0f0d011e1cf890b008e1064111844888330e7c4858223083113f613286c08833011c008801f013e0e8420c85b30b4a19a427e83a1008e10642d985a50cd20e7c14b82590742011c20c85b30b4a19a44e6835b073e242c1f8829689fb0d741cf88d887e3375c1f844498742106c27e841c82d30e7c111890a808f0e7c48587e30892011c7e2839f121616cc2d282230cd5011e3f182270c7a011c35d816910a1011e31e82270c5a1afc31e87e30b5a1694023462d8c7a1f8c2d685a504ca011e316862b22761d640234851930628ac3218a388a2b0e7c28a47e38b6616943f1866b073e089c28a921b0a5242423f1c2650c4e089c36040f18cde03c2348c2650d7919de1e183d11bc10e7e84a8227873e242c33b839f1216089c1d0869108b2155c6d3841b0cba3532348c22702ae09941cf890b00a22a2c60445b7904e482a09cc4ef02710e7e111822682d305a41cf451786b63b92113c2270a2e25744854517844e10ec28b80110742155c6d38c07083618f493e80008a2f089c489898511f1089e28b88e512ce004400f82270cee16dc04f86908b6f15644f583330ef9089e11389ba8a2f259c47285b30b4a19a427e8517045227942bc890a8a2f089c28b8677123e242a28bc8e50b66169433589670b6e145c48545b7844e247a27ec5b30b4a254c3354227844e23944b385b30b4a1f8c27e85d90b6e19aa3f1cd4d0a2a1a462bc858d0b66169433483a1203210846b9862d8c5a2a6c4cf864314a516de4b385178b22255a28ac90b045225e227ec159044f0dfc2d985ad0cee0d6c4858229044e273434382591baa0fc2113c677121608a44b382270a2e19dc48582290262158480c857b0a29089e1ad813106fe16dc1a084fd003e16cc47281e1044e19dc485822906b6259c26c85110af634c4114837f214e0e5c18789f70d2113f633b890b003e16cc472813106fe0d6c2db834103c21f8c11389670022028c2d2866b09b2158427e814701a237541cb920705d621442c288810faa241409245b78b6e16cc2d682590d0d16de1ad837f0b6d25e64fb89ab15352396472897906ca0dfc2d985ad0d0e095409881d7068216de01185b7209a0e5a4fbc7950f222a524bcc8e50cee26ea4b8c56f0b0923962d985ad0d0e004400f8979014225c44fb89ff11ca242a4ffc9ff1812259a4ffc9790b6616b44ff868693ef16cc2d6868712f227dc4f589ff84a62a2a4fbc5b30b5a1a1c4bc801f002202844b889ba93d71564603497183ae0e142d985a5004616dc1ac82551516080c1a08667209a25c24ddc90b0452247a4bcc913042e16cc2d6868712ce055c12a8979121608a44d5c7950f362a824bcc3a10aae301c0008591135525d61a881e9027914e61a8853892e30d741cb496b8c861a52023c051121608a4023496780a2242c114897484a3095412849578b6616941d08d4d083610744a9c5630cd1247e48f8a1b0f36288248fc7a10f3e2a52023c0511216011c51c879b147923fe08d8eac91cb239447f4905997e27dc07d895691ff286c3cc8a9a91cb1e544f548df86ae26ea114c2230452244a46ccee5052d08a68b289530ade088c2be8023003223941bf922b020e241427181590f2a0d6c48f83270452307c47f88df08ae23624aec2231226111c47c49538afa057c2be815912ba0dfc111895312e21e1c3a785d70f2a25e24aec35b044616cc2d68ee50d0d08a62d985ad0e361c241858f6705ce08a4343495386fe48ac4b584e300460064083822312e2011c4ae895301fa255c38d902e92a7008c008879512f2307c52c895301de259c06d8eac93d71e8451349e5a0320ce419987890e9e1dea1cfc39f1f86258e1e58de2873f0e7c7d9491981b6150491b4223a2ca088a479c0ad1cc9233e339842e91071ed444185848abb157485048c58c4e01d2428c5450a86294a3f1c56d0ade258a348ca63140e279453989790ada115e06d925e8447088c2be88e508ae247c0bc815889231614428901c88af246447c845711e609946cf912b119e1244462455d8fc6161222bc69108ae157446c899b86ae23aa348c019002201d413283150c4a) (ReplayFast.packedGroup 6 0x79c1ae8d3506820004001863d2116029a0f3c1e702de005c0b8839103d1079e4e481e70cd226444ce835709ea265c0508795131913d64ce83570b4e16e43978cfd0e0213d2334cfdf06ae26742d385b90c4a1c044cb8d3109eb0d5c4bf835b0f2226344738cf305fa3b1a0f3c1e7139107a61a081311e7a000a0f3c35b06ae19a40b6817102d63cf40f380a11fbe189431481e913c61d343ac908113e6246c1ad83570b6a16bc2d3800f004216e432089d9117e250451a80e901ae0bbc27a8ec293e7280c32089fa83d31dc448d41e78b4e16e40b5870113c607a451681e713e6382a516c63d02d627cc6a141e982d607ac0f48f4713e71dc439f8a9c93c7278c0f581e91e9d278e70981e71c4d27260b7817113920d024efc9df153a278c36c8a6e93bf27cc4ea86d513bd19a60008669204927ce36b86db14d519a64f9835b06ae169c2dc83910cd22d3c380466991822d3c48d8fdf11ae19a462489068cd316d42d3800f002e05ac47380750c4e035c3348a2c98931e4448a4b4f92363f7c31280a1120e1e544874a2d9d8a3b7c1448eb693e70e448ce49c9801e005c00e8131013e000a4a7c16f02e20d648ef91c7068124e618a8b4e804f0d64007816f02d60074131802723bd24a606b893891df199c8ef48e7801e00840aa80e8851704dc0ab40a182de05c405088e7072a0e4c1c7828b0681239e050887b862a1c860b6800f002e05ac69c8fde8417116c43d40a18416140c2bb80a10b4e005c01085b920f21c84383859313861c64082876120d6134a390c20b0aee41e428181570e42164c23681310aee16d42d78017003a417c22a91c88e43140c2bb8017004247ac39082068417235c47080a1123615e44e182f9069e1db448088c711b604bc1b982cf01f609ac3cb87e50fce40143d4890f103e20bc91382bf0716082c468441f8aaa14242c9432981b2036c49440a181421644286800f002e01d419485af0a060eec284802101de239c4e488ef01b2107c49448e78b221434007801700ea16bc28183bb01b623bc473441f8a1a003c00b80750ab216bc0b6816b06d2175c0a388350eba107a477cdb91d920f1476543298142142447d40a1814248f490385d706d204c446b8559001e00840778155028e23ec47088c70da6156440882f901b60d0c042863d0b6a007421d8589082e101429e8467025e23bc47a854907fa15d42079147108e0ca48eb4835801e00748f98bb70145028646b800f004203a4463894f118223ec1a6816f02e203740508d0902ae0d7441a40a1925a156467684f109be1f5c802815706ba176448085770b2602844f98a2c8143055c2da85a702de05ac22a845b0cd607f4050838f051640924f9c5752142428c46888db061631224e2c4550b25255622d8592929f1bb424c492d801e007404f82171aad0286007816f02d600740ab80a1072a07f23e2c5d7075e055a285c57b1e910ba60b7817110690a2e0b6800f002e00840988d4d01d232fc082892d0516253c49480f91a26343c67f82b70236047c06c8d27196a34744ea82e90f8a1d4c2858d171a3234841e189c88517008400b8cbf020a05b40b589551a6e34ac6898d03057a0a2c6b48d670e9e357a4aac16d02d625541438d0d056a34a24aacd01056a33fa496c021002e32fc082800f026235340748955125a271406b8d0319fe046407d8d09242e27ca65fc33902da005c0108171197d3536007802102e205ac15382a50dea03aa624c16d002e00840b883811892439a69ac13106d24092698c99719fb25fc36b899c99e725fc06b892299bb15e49134cbf85c2312688082e2988f30245118791143930263cc879f1539301e135904693671c5c38888f9136518ee17691168a5b191c296878b0a5214cc3be83310c7514b619683370efa14b431d4bff8f8641fa5fec727145508ee17690fc84530e040eb823b02620d941a0827704f208a4048809700492fee22091e895531a043c6444f889e2d4c2238b4a889f113c2218b6c95432a846e38f0302363aaa550caa11b7604547604aa18222043c6ee486390c6208254dcacd087e2b2a54acb85087e2db2545c01300120282540cd8f19c129ee08182f10e1a0ddc8054a7389ba33ca531c76d0a9620a20efc1df20dd297e8508243104d29662e5903e94a727343c44a4b8ce6425251ec7270e4616ca085c10b001a42ca114c1d7046a408c11481fc947315e49304a2b8af61e12513c567240e175c4ee9166944334d40a74a1b86c61dea503c5790ab21e244e6878a93ff487c85049f78a9a037471249eb81f633724f2c77b0a5214bc3c4902502c527761b3909b223a1df432785b2939b17d43be862f0b75270e38d810c80c3018483049bb8c5e17dc2d949ab8a1a188c3b0499f864e26cc197832d210a1e1c33e88f8930b1894360498388d215ac25642078aee081a150c56f232e16120fcc03b03f20a84918497b9d661cb24bcc63100fa1012008c011237d259e0088aa891630044458495d80224582459c01111651b8600886e092af004482540b3802202ca3e3c0110f8d254e0088d868577004415d48898022222248fc01112f51f0e00887c2922700448fe41638022058a213c011084d242e008926e81830044060464b8022192a352c0110d491c7e008871e8b2b00442ca49058022495247cc011248d2396008925891b3))) (q (q (ReplayFast.packedGroup 6 0xc2ca416f800624120b6c00311f105ae00188e4826b000c46c40b7800621da053c00309a9028e00186908143000c316404f800616ea013c0030b65009600180248043013c892401d85b61dea00bc113023e3bc2007c113023a36fa001c2ad02be04d4053816f02d6000c4f9836703fa1bfc0aa892c800704d40538003001e0554013400f91c2003c05080170005003e09a80a7000605ac0b787df0cba003c187816d149e028a007c16f026a029c80d801d227a2402001c135014e05b40b58003016e003c01081c6801f04d40538003001e02de09a85b50b4e0d9404e88ee801f04d40078021a2d623841c6894e800704d4053816f0006406c460400f82e204d42d785a702da05ac0e4862b07da003c00188ca801f05c42d3813502d6029c2da816f016e003c6ab86671e95003e2d385b90e0204d4053800f0042027470c8328816f16bc2d38135040a029c2da85b9120205048b588e1190a02dc4638e8482e304d405385b50b4e05bc010817102d6028447d880d0cc9081609a80a70b6a169c0b6816f004205c40b5820505d2250405088fb0cca293c406c7df1202406c37a89870ccd1bfe40688e085d3057c102813510f5081610282ad826a029c1ac91df0c7a00041744205826a029c10289f306ce477c31e8001204a0e1451a88e0840b215c46580a391c2005e2bc8135014e05bc0b5916b02620d942ad820523be07f400b85930282275446b8579026a16bc2d3816d02de16e40b8816b038e072c18b86a9055a1e1437f84fb12f5005e09a816d001e05bc00b816b003a116c22c80750146072c35a81fe918f23d446380ad11a1230605088ca8653169c2dc8701001e0084074832913be3b4a001c13502de05ac8a7800291630d0c50142e1811a27442ff425b8aee140c2124135826a096c170891b118222c43ca813504b2285a460c799116304d44838259026a0e14170800f02de005c00e88cb014222c48b588e0826b230409a82e111c2246c3cb890e91af0e0c81248cb9252285c511878f143904d61308134840b027432e820491830e4c1748535212216d42d782650d0d20d62aa8954826b0b8448d88cb11a21db41a9883511c21e643c98907122a270c46388f511b604bc0568135214120d646888cb03aa09041c7839305d214d4463878b0ce6088447a420582de05ac1b2820485c3230448a82e1071e23841b6832d04820bfc3ce879f121e241c13088350ab20e0c465877d118e055c46d83450d6e051c07c838b1022034441984d91a652306170838f1282057a170c2e1072a2384491880d93f6243a170c923121e0b841c989fb11c10b8669a800f004205c40b582e119fa2762170c8d705c2409469a800f004220340748d02901b34d406b88c085c3248c48782e111c2096412f88d1118e232c62488f485c30bac69a816d001e05c40b58387188e27644068363054e1bec054891505c20bd446d49239a6a090412d826504c223844918a1305d6090412d82651a6a098447089231426003c010817102d6311c4ec836319fb0a9c37d80ea988f238417c88d6942723844688371071620bc80288f52142231a42bcc4710ae284a679c17f19e1339e360862f0d850b660e7803703910b5616c82d506811c5638a827905c932fe30f8d7e996f153c1fe8526996b095c811477f86d21dfa4d9c5cb0b921dda4aac50712a9267e4d986ed133d32c6761810f1bbd260e26d898285370ddc14d4c49848a348a0f6c24503d920361b1880c92ff15544bf420789f6081a604c35919cd2aa61c28aa882f30dec0bc441b8aaa106a5a7c3071a0d247e19b891e92f310544bc43df87be461210dc37504350876190821c828b04c40a2412b863604aa54ec133196d0cf60b8901684e70cf41394837868620da141c2f7050507b61a981ec830717240c14a9786f63752548c37719612a362bd8a3d0f112a1e2bd8a7386ba0dfc5294a6f84f21b42529ca53212129ae0eb90be93e70d9c4f94a3591a2091c4874a2d870a0d02491c345068e248a406c17102d620324a7c94f0005280e1b990970eb508ee369823a93f71e843ce8907128224524f9c65b23bd278e132816093b305c40b5915693ab16d40078017004216e400e80750a02141c23c91c8932f1aac35b82389283480c050490182e205ac1af82a491f70c4c05048e78eae1d3c155472188d227da334c56f214513d6121838a8537040c53940a78006055c27a87210626245400188e1132e000c47084f50e420c1446d836f06262454334829b053e232c1a282eb001e007437d856711f6051c27980a3014e0e2c417900511b6005c010815f118e041407c875b1dee2404280883511cd1c86001866909ea169c2dc872112821c0418b83831a6927262b18f42933b090c232497f8aee13ec2c9466992fe24543348720932f1e4c48d46698cd21e4c2eb891a932303e44c6c4f324c525fe27a83130142000c4708161120e175c3cc891a928302840af40a7976e029a494c929153a1e7454b49298f261e5c54848e78b5e169c0b6800f002e05ac03a862b039522fe1b0924890af3024543879315191c86001815686530ca449489d489eb000c27a88e08cd3000c47044f58e4213d417f891489eb46747ef8003001e005c03a8627014e3dda0f4c38b0f3e215a0f3c5671b49029e47088cb0492243a001c37f001e05bc00b8171003a) (ReplayFast.packedGroup 6 0x27440a74007800e18aa198c8cf0f3a214c42383311452155c4678a3711a6136449584fb1466244c4ad492b873a28c44d4865921161ddc90383630da624cc4fb89ca91a7214c19888d3146d0cc649588cf108e0e744af892f0f2625dc33f8bb713921364198836906c643a43698c831242254433e80a313ee2592497c92b119e1e744b7492b919e27ec495894f126e1e4c53092070cb21e7452d492b93f6233c2ba894f09f224ac3ce89109257273422c897f11fa25745db836906c624ac06d925f214e24ba4aec95d119d0f561cc8603088a0f524fdc84711e126be2bc8cdd135e164c21d88f893bb261c532892313b9274684684ac919f233c4e88503122d27464e888cf919e234e423885311d223c446484250aee27ec48148cf9222245c4e188dd11920dbc42988e911ee11141cc839b140615d485187e90af2233a423c847122215e4913885311a527561da91e113a9234e474894d119223dc469843d11f1267e4cf895a940723dc47c88d293f7139c4c349f38bf643b24efc4f109e628ea4eec987127925361b883731299267617f83711339276643d91ac925324a449049d58cfa0e7a4e8c4d9119227364c38902938b175c903848f091225e40f349bd94fe261c4bb49bb930e25ba4d5c84d10b526a63c98a3e92bb1e4c48e49578ab604c42bb85d7240e173c32386a5073e19f40b681350d8e25e42028ee303cd211e46489570f2e211c3ce8a9f0af234bc502837312b9211e8b592070c7a175c369879d06d2255c2ad88c906e61a242038853073a0e6c2bc8955135248f44d585490816211c42f847d09b2493a4d5c9b511f229524d4c36912aa297447c89bc933f26a447c8a2e930f15cc468908d241525765308399073615d447c89c1070a44b4915867314fe10bc82b875a91f302b447c48cf8f6a233c896495790a6112c2208a2e92ab0e14316483781fa20da4a9cbb712dd253e1c3828a928315642c9492d8db227da494c96512470e7448dc54d01b2334c677491590f621a4256485390a62322483c553073a036466984509203219c42d48ef82aa248246bc0a111c5214e47788d707320e6c408843b08aa23c447b857510a6234c1c292230c5a19cc1b48367085e230c466919b109d23ee1b4862c91f30e641cd857520b20542477c90108b6115421d891d11f2290452485750f2e23bc50548f99202116c22a843b123a23e42ba88f691f323e447d4901923a235c48089070aaa44fa483c76d025e0e741cd8905120e299449e854b08a21f5c415857514ad241e3b6812f073a0e6c2b980fb120e24ec2a9890f1056245453687d706ee270c48d49078ae604bc1ce839b09be298c48349058ab644fa480c8d70aee164c2ad853f0a5625fc24f891d1202248c2ba893714aa297448280d909e60bdc07c8a8092471db4097839d073620ac29387d70fda428c853891b925e11444f849018aee24743b688d7073a385c915871906da134407989150aea283449b8a5519de03643ed885f0f2e12144808a5a922b04bc1ce839b0a4e1fb40a749138ae6482c27487e7206e2342487c12f073a0e6c2b984e91052241e43488d0920b295c85389ee92031b4c4d548fb8eda04bc1ce839b0a9e20ac421840b0c7e2864477c15511dd23e63cb891091eb155c4e248ef91de154c2a7893491df1db4097839d073621c43da88f707320e6c525842e91cb0e741cc8103095a21bc3f6875a91b31c341bb810307c9235e28385010a1a13641ce88d710ba23642b988d110de1fb490588e511de028447a89310a9a036423f48f58ae6234443787ed06d218b41b682ce91df239428685010a0e235c42e88d909b215cc468886f0fda482c0508a0e91cb1434280850711ae217446c84d90ae6234443787ed241623944778a71141e154c0aa893a91df04bc1ce839b14c615345128155128d23962b988d110de1fb4097887b064a0b3a46cc4d9073a299453e88d914fe1b542a5847c91b323642a4854d148a24f41b4815514222edc3ce8a7891af141c28084d90fca21a446b851911a229942a5854d11ca29fa46bc5070a02143446b85750ae6295a46bc8690fca136409788d114ca29f446b8a7f11b221943f080a1142233bc472d0a3127a27d4470c36911b70e0c31648d989b20e7423e847f0da603642eb893c91af0e741cd876d0daa476443948d1873a0e6407d84ac90a715d40568399073610ec21888530fda4282243c3572199120e241851b090d232e1b186ef1869231e5a08b890f262e1a460c26102f63302459c68f199a301a43dc39b073a20a2406c5590eba1d5c3bd832d23711ef617782f318810b0e01c901101d5093e12982c2830718540bd87df0306093c0ed86e3004d086e1a4876d06e60bcc10d87bc894f0dfc1ae85631019128e25384a31e0121de7808f0d09463c1242bc85701ae036c5d44857972e036462246dd8b821b72001c003133d20360018a528f8f000c53947c380062a1a38fc00315191bfe0018bfe8dc3000c4dd46a5800628f2348c0031399199600189dc8c97000c513462d8006281a114c0030451092e001824a8b77000c4ae45b9800622ca2dac003213d16ce00186e08b5f000c4ab40b3800602ca2d3c0030f8d1656001895289ab000c3e144278006244a194c0031805058e001816285d3000c21342db8006192a156c0030d490816001871e82e3)) (q (ReplayFast.packedGroup 6 0x23bc27b84e3153e235c53e48fd89de138c70b8a6491df00143c8833102be245c2718e17120523a685089a290db21b453e84ed14c921b627084db14d9200648184db11f91ee64b484db12c91c3e1ce854108fd0f561bd835b1be907a66648124800b23bc1ea8331000a20043878a8f14ea0cc42b387c3142a2a240f4879d150507a619885670f8628542bd8369073a2edc60d8921244e23a44c785d7214e299c4db83450da627e4121847d05ea21943dc81e88e1f0f5447780051002244c4938a9f0ace0da43e1857b143e24ac536854112e615bc3d08a9310da293490386470ca61a943c28a5d0ce61c3a495c8d711dd249e48983d511de00144008927123a235e2b087c31242235a493c3d5000a200448e89130af61e7c00288ef073a159c2eb87c30da6235c5078959244e150423e89a310b640148508a0c9243481c2eb86470146245633e8bfc92270f544814801900229f4198879114e9200626388010ade1db42a2812f10f61f943c890a721462802400c4c70f2225ca002c8ef07aa0cc400288011146244c53a8e171429244e48185450eda0e741cc839b0af6385c3ca8a19244e145450689a30ce625642b680ad025e46d421c48a394fe385c5124801900229fc48488a3153124262bd8331151e0e641cd92270a2a29844e0894d0ce625dc2b680ad0872415c0a848a386621e84547480186621e64484470f887e220a2cdca5b0b2f0e641cd818d8ada10ba002c369031a0cc42cd800514ea29145db85968b370da4193818d0662244c48a859b0a8223a453a88a31429166e1b483271226175c3698331073a11f442d884d0b36145470b870f0ce628542b688f08b37175c369839d06d20c9c489847d10ba21fc1988a751002166a48ac18d000a29e471c8a44800b0da42eb92070ace0012489ca4314ca283c451c57b094d200622389030e1f385c506459b92e225a20c6c3690ace0cc41ce839b080e244c90385d7064e18f436988e9000a29d4532818d14f1165e3d08a78831b11f42268d9910c1001636f85cf0e5e166c002859707321c6428a86e101823efc7da8f6b0e1e331c4518f9710020adc0c64913880e0cc41ce839b240e48f42eb816f0c7a23a4369891508fa2184424840b1226244453a491592222992489c43f14ae244633e851491df0f54198893f127a24dc47789310f321e843cf8947128625142bd92272456249c1968921176e24d4483c43f11a523be198893f126e15b41ea893d073a0e641cd857b212223bc70b837f0ce625143c487910f361c9c3918947128605b41ae84a7119e1de449a893b0da610fc23e89ab085d23c61cc839b088e10ba477c331127e14fc2a287c7128d23a619888e914ce152452348e98a82150c52148d791ae1e843cf8a9291070e641cd8883085d21b65db8a9287ab0f5407d88c887ab131c1ea886d11910b06198815e825704ac16048cf8abe1f1a436c399073a15ac256886f0fda04bc4c3814f064a233c2a1854510da24ec4988935128e47d487b89430f362512436c8fd10da28945058369064e2edc46bca1f0f362862439c447141921b61ad88f1123a2edc87b89110f36245a429c681203d163e198896d087e25821eac3d51191131e198890887ab0cc41ce839b025e15cc07d88d110de40dc3f6814f064a21cc2a08908803f0e741cd801e86630cc42c78959098e0cc42c78a110ae6214c50484e711a221b443788410fda0b3c851837913ce268c4e18cdd143e28641ea8a0c8b1f055451c870b0142131c429858f12d2256c477897709ce04b42a9876d119a15c44b048cd873a0e644ec458f81422474263858f1205230e12a89948b1f28e438585730eda04bc1ce8399073603ec25a88691052154c46144c78b1e23342a884c709f61364198839d11fa036423f88650fc2114446b891c919b163c26384fb09b20e7447888fd0a9a036423f88650fc21144011891d042e233200fc549081a007c23f458f918605542c748e3a0ae10ba469c37911f1131e263858f8662238a263c4c7214e244c429858f11d210f447b458f9222337446488dd06ee280a263c4c712be055449a88531452163c0508e17214e294452689ed120e1e3c1bb8a43149215544d78a408b1f13e470b8a4c898f15dc4298557084a164c48a892f098e163c4698557073217642088d6b0a79163e429892f08da214c0508e17123a277c3c78a6c898f131c2bb85570b2624ac4298577084a155c2c98915125e24cc20084110826176484a8a3906fe385c393871f0d0e0ef42c7895d1e2e247432088cc92bb277c4d4825912b926a608b8de892bb1a5c34e8f870b9634fc47e493390a624cc2658a389267214c8828577084a155c48a84d10bf643b482f89331c2e1c8c0b889df24ae29b427c8a309267214c497855702aa108490082510aee425470b853d0d0e35cc2d086970c5635c2497ca3709f2385c54949158aee155c0aa8853122a28e423689330bf6417c00a8009092a35bc24980e90a7a1bf43628401004d24ae1ef9090922b15dc0aa8853125624cc48a83bd125d2456429857702aa2574499910509a205e4032904f12292576076891492670e647da492f89a2133c2fd905f002a00240758915922a3b32495c3991f6a131e2638a38922b230c06c88fc90b333842a9885892270cc446b88d3923a385c3c78916919f0e741cc8914908f) (q (ReplayFast.packedGroup 6 0x424420c85290af6351c90d85af0c7a193421c879b149a29744b589988873131c0028a4914b61a544c943a18a5a0e6e29384c681bb131c2b68399073610e200fc4c7003e13dc06e431f86ba16ea06ec4c7003e160c2d0859f058203040028547073603741ae85bb14da0c7c89d863d0cc2197c4cc853314990c7e00284c70a8e1b4c09a88ef13c10376263801f0b0615fc26c82c1018200142a3812d073a0e641cd8a9f0b2e1db442c887101a21ed42178673212214c4294857b092a21b200fc0c1000a131c2a3812d073a0e6c242801f01ba165c2b6831f153e1db4890431f898e165c2b680050a8e0e741cc879112ee234c2c289c110fa062c91388670e1615ec2558a7e81bb007c24285a10b3e0b0400284c70a8e0d74329831f0b76486c36981350a5203748488a550ce606362b6888281bb131c16080050a8e0e741cc839b08fa216c42680dd2122274c339818c803f16842cf82c1018216641ae85bb074229b400f913b026a03744f0401f8b4216642cf82c106ba16ec06083a114da121400286610cbe2664526808d01b2007a1d0c5990582121400284c70a8e0e6c3cd83a10bc239ec89d85290c7a42442058673108621342cd45e18b4216642cf82c106ba16ec263879b14d204d406e89da8b33131c2cc87910f362a622ccc0c1098e2a7c3ca8a92890b121447b459794c20304263879114b912162638447087e0e84242852789d61e4448e44eb8182245a242c5a10b3e0b04002839d06ba47d418f85bb0da604d452189f7139d0e8616080c1098e2a4c524879115320d742b1865f0ef90c7e329913a84f3157c0518776827b1bd466540c189d604f40608e1724560e841b68385090a268c47c8a0c8183240c275813d098e1e5416080c1123a43dc40040c18582131c060844d088e298487b8a4114aa158c06e89e913a50306160831f000a131c2a3839d073201742c2870b10fa1064930884d10ce19cc298852911e212b42938a6101e627bc13c921b1cf60c2c06082e68a673814205448590e6131a02ec005098e151c1ce839900ba12aa18fc31f098d0e8670b8958827b13ac263813d063f15ac2b789591c2e25a209ec31f027a13ac1d08533064a1db4275849f1c2e228c0018485141d14ce39784eb027a0c7c1d0876d0f4622ec44b84c70a4e240c299895912ee43dc38787b912ca03744a84533898e1664472875b0662160c3f488d30f6a17842cb4527898e283452b896114c2239487b8926874300142638547025a0e741cd85270fda0e8470b922b12b228341c288e88743001409684c70a8e0e6c1ce85270fda240c3ad88c8863f04f42758005098e151c096839d07320e6c50c8e1714f215ac1d0870b01fa21ac25a8a9910d243dc3ec882914d20c7c6764331898e15ac1ce839906610e8626384eb1432385c53c856b027a0e641cd841912de19cc472875b14b6160c471413d89d600142638547025a0e741cd88cb0eda1dbc1aa88dd0e3634bc8538709175614cc2b486731056149c43d87d70fda213c434813d010a1c543718a1912de296c8508597087e26e421d8a4918120e8454246e39a5e15a429985310e362eac38490a7070619f433c86e28e2b131c1858a1112b2138c46846e3800a131c2a3835507360e743b6812d10561f5c09e887b10d222b443e885b0646241c36987731246009c371871514ca35ec4eb49238c7a1b4c0428005098e151c1ce86190ed2108426c858508fa10245214715873a0e6438a80f3095a189426c8768920f1d8c30c8a6f004d0c8e2d987630c320c8c01348cb898e232c4f38a0513fa385c87b870f13ea27c44e384db01b9232e1cc839b0e3634bc3848bab0ad219cc48388cb153229840c589c108734284056843891971c6c5d590a7098e00141ce88cb121229e450c89db1cf643dc3698a6909b627da484c71b1a5e14c413c8bab0e1219f433c816d1cba009a13cc2792349241e4ac897712de486c35690fe89d7131c3d08799120d12169158385065a1c6400284c70a8e1c3c5db890901ba35ec26c858309d61f6c4cf885f0c4643ac2424909898e274c4a889a1139e10fc47c470f93d20a741b186ef0a5614a4329864713ca058c19a86d10f0a19f40b640dd898e00146bd80dd0fb6217c38749079246241c48484c7125229fc27189bc9253131c0018a7909c626ea484c4c7000a04dc40089dd1251241e263922b065a0e14484832714d225944da8bb714aa241c521490992122a6238ec71d0e26009a491c4c7000a13bc4914859800a04b41ce839b10b111be2af877b0eee0cbc32f864d09aa1bfc23785a691df121443287e11af50ca63c5925d065a0ca429e86310ef90bc613582f11ab9235e33c852c90d700142a9876d025a0e741cc839b10d51216002839d01ba121244dc08501a2079a002c005098d10e682b84388ddb076c0ec91c88663040c3ad908d09690016198800509b213bc27b84e31276251449e846d1c2e24c43768799128d1bb62af86ed09250cc600288ef11360cc446b464b8a2a481c2fb864a924f295c26d8a548c970da428a80b302de18bc32548fd8d4a1c7c51583850bee1a1a198c331124e21b447e815e924f159c3e182c09227024c04c80248eff172c2e4877e91af29c427684db12262a7a44dc8ef000a235c91e8926881b226c206492789c6244e53f88a312121e8454c48d7800a) (ReplayFast.packedGroup 6 0x2fea2bfccbf02c50b5e16b86cd1a8915762d191948a672a2c86a44ed89d613b2293c26120a904ae1b982f301f2052c3f487e7200a202c40f882f0255001600287b089db00142ce44eb800a1eba270c0050f55131e17988268503116c14044aba30e041a214c2590612375c1978428892315d419944858a1a341206ec35901b911f62a586db216d11961318cf4873b116c5ca433386ee03e417ac0d924810b862ab84550503143489f423b84ae29aa110c375180d086e1878cf483df20ec4bd418d81f231a20aec6b7240d03062b38e1c8007000c0608b8104362dfc66e8b0302ba090411d8b3f0f260dc41108b8315d60d140f7818d156d07be11d8b3f04422bac1a280c117021e4c5c1800304362dfc66e8b0306e20574120857903de0cb41b190e90f122c64304867d0cf20bec13c838b20022dca11dc00304362dfc66e8b0302ba090484a82630ce62da45758e2115a1086e0608b8100061e3c3ce8b8301422cfa0aec00302ba2bac1108b3f02aa086c55b422181822e0400187930f3a2e0c8f98b7e84370574575800306fe02841ac8b83072e154c5688b6921421f943ec868f061e2c620aec0c11702000c0ae8ab702aa2cfc3c98371068a090c5c1818d86d22b4446d8b2d05ea0a020aec0c11702000c1a8815d167e1e4c3ce837104862e0c5bf81ef06c643a458c867d0cf20bec232838b16ba20c432c87d904f206320f7c00301822e043c98b830ab21e745bf8bb70efa2d7431e82e082bb03045c08003212a02843398b8316d2383458c86d715a2154c0ea90a104421f943ec88af12ea42da060c15d167e07bc060839d06650306001823b03de03040ae826708722e0c5818aeb03aa2cfc12089c3165a2b4410d80ad16d110e6903816f0d5a0e5638b839e83df2b4400180c1160607bc575815d167e0e745c18b690eda270c596839516320bb4135834306de04bc8509005105e0e2c07c83a18fca1f9c3d4881f21950e760608b03000608ec2ad8e29042e2b445bf8b5d16d20b062ba82c0818308ec0ae8b3f000615e4060838511f62e0a0f7c15d167e000c4e18b2d072a2c64176826b068608ec1b78243071620c4402881503de2e0c3b690c1025e2b420f7c3430bae481c369863d051e226c0f743958476057459f8003138615e460f8b8301821e5c5818b7f072a090c5758a4f0c4a0c4c3aa88c108a60e7a1cac00313862cb40ae8b3f15a203e408482f306263bc2199cb830f2e09845bf428586ce18b2140c3330715091631288c10ed108ee0ab815d8006057411d8b0304b2000c84a8579213a08ec58185a701422e0c1bf89c3165a237c58c826b05de36245b983150a1232fa11dcd9f15d6075411d8b7f048a000c84a867315a208845b4423b8006270c596837501422e0c2a9828082bb055455b400396fa0a145c18395156e05741ce8b3f0f3e1e845c08b7f00061c3c4848e2d16e62c6411d8b2c873b0a145c1815d042e2d745be839523da2adc1bf839d17021e6c5bf8e1d1c5a2da4294855f0ada10fc3c4878b16e617d433c84ed026a124458c439d9b3e0572160c675015a428482b8bfa82bb0e54575815d16fa0e548f68ab7050a2e0c1608b810f362dfc8fa8b5d16d217fc34a843f0ada1f6431e887f243616142af8f7485830a145c1835d05823b9458142c1873a2dfc1608ad0873b0a145c1839b86ba23aa1cac28517062df42eb920706d2159c56885cf0ade0e545758c1b042e193c5bf8b5d0f421e6c2a1844d167e2e041bf83270cca058c3c38b7316d21a14277855d16050e561428b83240e175c2e78ad116fa0e5459f83730f3e1e841a28b8116fe307c484864716322cb40b182ed03162da452f8b02872b2df41428b8315a215bc90385d70b9e2da41cd8b810f362dfc8fa864716ba0e748508b030d021bfc1ca439d887e150c802887d091a16121cdc28517062da45be8ad10ade481c2eb85cf06d20c9c60f86df12922dcc58c8b7f189213bc06d8b0324be169c3848b2c850b2df43cc8b3f0f222e043ca8b7f12920562140cad106aa04b45b4837f0eda082485080ad03aa02f43f287a90fb222bc1328df5062a33841ab8b1905020a1474189750ee50e6686290a286670ccc4174395a1462cb2199d00521422da2198c1d7070a1a0412b818b204e01e436685fd05b632d2160cc4916d106366bd8b7281bb098c7b340c18f2e489c5bf405d8d221b84266401f8af611b42af87770efa1bdc19683330e3e49443c5400589d60374160837f098e1e6c02e867307360d7400f80c1000a151c4b789530cfa19e44af831f0e3e25842c7886d03190376160837f098e1e6c02e8673003e0cc438f86790d06296c06e89b88663131c2b7879b00ba19cc1cd82c1018200142a3833114f247d433e8679148a0c7c52b843f10da220a198c4c7000a151c48784c709c20c9407d84c70ade0e741cc884680bb007c16080c1098e0e8402e837f08321c7c37f870b072a1e6c4b78a79066227f21cac97314fa0cc4500405d87360b0406084c7000a47d484885291c3a486c31e805d149a297434a899880bb0b0420c83a107360d748488529009e17ec2f7921b0c7a38743858569003e0dfc38f91f5000a131c2a3812d073210e427088cd00ba360421d87450d820e546ad4439898e00144c58a450d2a295a02ec4c709c201721d0c39b0582030426380050742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c2bd90910ce60dfc3c48727214e385c4ad87c3119e159c3dc895d0a0a1d54438808d0a7217fc5bb87dd0fb604e406c884910be148428f840f0c721202282ce170af6233c3dc87c30ace029c3bc87870ada10fc282858510fe1f648de495da14e029c5788adf15d22a943cd82f115de1de456e495b92b21414423495996e21e445b74953957a1e4455d48b781f20bdc51046398c7a18e2412c82519461e6c65048258f2a1e4464f41f186a619143b685ff011a1f5c3ee88b7104a0b340f842298ade254c4ac879b045231b24accc51073231ba4a9c56f0f2a1e446358399189925465e38791179114162b785049193159c3e146398da644ea266c6390809067e0cf84cc910f0bf444343db87b62a9a31cc639068121663d08858803b00740f341838626060a45dc76d196d14b61a688c880df14b403742998b520a62243c37b090d1f2e45d87ca929b029c001424f83ae093a4a3c74d14b1251617692649287138c88f45b586d216d2486c79f0f42327a3bcc8d706c6234409a852b0ef2194c0b686a5121913fe27f85149267035c92048d186c604d43bd483b907631cc21f8c789077111c2268c7089ff244433c84fe83b307640ed84048eef1e7c3d08c368273150c09c437d86fa309a379c79518e516e60ed871e8273023409c437d8f363092149c3630df21de2128cc730f3631d2047c211011d080666f86f3004d06162dc81e68077061401e803b03cd068e019877680f703bc03d81e682d307247a281ce814f0804451819b0402029c80182170e29029e10088a3214e066c10080a70afa2fdc0b440a7833608042be8bf7200609541ac837d03ae424c12885f9014e0a4c41d858f0e29029e128909304aa0d641be839703ae23440d187af0af61e244048145014d2476000891d1f1d168649a80ad0f222dc2100c19b0b4224cc236857d04c615ec848892b02b2195c0bf8145040124fe5998791166924f65848791161524ee36b8af4926f17c42664935961202b45b749338336385c2d0857b212224ac32b857d1986186c0bf8159018224c633885d4908f2b5c3c88ad88f0f2dbc5b38b2915660bc458a45af8f0e1d8a0f9c217071e481c0f985ae8d2b446c34a45a18afa05642be819b19860d6412f8dd702620d642bd837f0f121e2c39385a108ea211a45cd10721ee22e2497c091028248723bfc77f0c55211e0a2884682d30df40eb83590f5a0d04604830f06b209546eb837d223608f2053c30f04aa075c1ac86cd2236404c3d782030346029c0b4492b8cf2248a2d0c7890b421e2a494c61b004d249e765810f1e210a4e1ac8293072d248e1bf871e85130dec83b42298732313a04dc2891939020e0eb809b03ae198c0c985a71cfa020a0cec25504a20674114491d8c7a468a25fc529097d211e8988846922f15ec655407f80fe48ea1f8c17b07e2406a487c46d122e243c03a4917806a1252423c8470d0d243e02b805b23d5067e0cf84ce920f14ac29488312396133a43dc1cf10f6071a481c17f039523e687780268e3b1da438e876a91ef1e5461948f19ba6373c090811f1b6923be2cf8f3a8ecf46bc88d876691d304cc83248e595164522471c315225d237675e8f7b02223bda38ec5d30e39234e295883123ca1332101c2030ba207f2468d0210681149e30d852689ef13dc2c248cd98521e4461348cb8cba2f0a464c26b01ae42b2460c3d31bc50916189824489ff16cc27f417787fa02b40bb48bb91761e7c3d08799195d22ee45d879b0f2a322a45dcc870f223222451c57b244d226e37986190ed5225e87a80a891131a94515450b8dfa34fa27fc4ff0e321d84311850a910717c4269450b89fe11b42bd87190a1628ac80a84cc90f717343154827a186209c5bc4095826634ea041c083012a0092439c0b1156a035c58b487190e2111c21f8b6090e32db42268b5890db15bc2b68acc909b2be48508b3a908f076c101480983ae28b2391c2ff1ab1168639185a104fa202435245a18b3e168c2d0827d215d1ec642687b1108e3162435d2730f1521363d8884c90b31e6465047df82f609843ef48518ade2f72426c2ff05f230f2423c2fd1875210e5ad843f16cd20c62958f54904f2e3c36d8b1e90032b1c56b87bd8f262b623dcc4ef09ee2de23d8c2f70f79020e04180248f5f075c12981fc853f1d8414f87688f573f0c4b18fb28c27184c30e80268f4711cc26847878b3e1c1a041c8510105025e0eb8253012d1dde01a81e68eeb11cc3684773803611d48e4417d801603bc0f3409786ca05f2048c091012d108e02d84228eab2ae43cd8aba8e2b1c545c7879b17191c563ca879117151b8e56b879b15a91ade35b8bf50f362fca35bc7950f222fc234ac8510681182626a818a8bc3005400480ee8533058c33e8418818f1c2c1cc401d8ace0df4098835d03ae3024847801d018e0a62037c56700dd0a66098904d211d07ce2b3813106ba486c2eb85cf0c9e07cc3ba801d05321c12224c25f089116be0fb81e68a5b1a0429692270a52062c38b871105ae05b472e459da23a058a16bc1632471025e04b802480df166c1c283690262307c16b85d7240e1b7c37586050b4e2224384806f04fa47e40f342d786d2175c73a80b30dbe0b5a2cdd11d0cca426c16bc5a70e2e48e211fc2d7047d166638885a68b2f036c092458f8cc2193c01345838cea) (ReplayFast.packedGroup 6 0x1ca433c89290d8518263f688ba8adb135408645438c7a473a287c80322f91416373816c80c301841da43958cfa0e5227ac92112ad13b6495920888bb1544321808d0bfe473470f406180c21172230d1ff1c1229da22ec5f7220a08e2224c13106ca20221d5c719073d0a661118047089211741d584e309da209414c8669200a21f42b7887111721612224c047044613b4631882505320d6c09c87090ada19cc001887109c603ec2308ee5089111861bc82a10a3a1514282429997c21e545f2417da40e194c60d856711ae0da40988383076218240be422380f6066a060c619004d01ee6318047027215f400184e308c2030414c807b0212102c27a82231e2513d65658b2716c63674589407b89ee01ea230c04718c60d6c1bf8df508c113b642c86f288cb03ec0f0446196c61e445b2445d98be1e54630444d85de0782224c8f7186107860f0868e85770aec347443f8a361eea205c0fd01f62efa1d8c8d711a20ea62cf83a8844b0c0c38d8f670e12089431b890c875704e4001407b8ace0da4304807a85271c9426a816d05250ea633e86fe863f0ea41d584ec8577035c17e8d8e85070be41a1838a847f401c0cec34506e213d2055c46707c9011e0238c63063e066c09c800309c621c42be8461240e175c2e780ab15aa08fc335862f0832067414182af0e9e233c562423f86fe11240cec79b15ad02ae09c800309c6150c2b387c70ad221c42c2887f108a21f44339005240e175c2e7863d01f60a841bc8377029a08fc3cd80ab0cd618bc20c870b095e149420540ab8006138c2b387c70ad2161443e9005029a02ac1bf92070bae173c1b4819d08920ec20cec131033a202484982bb06790ec649a814c847f02ac1bf92070bae173c1b4813116622c1c037819d0cd618cc3179127047e106218fc04718c6066c18f83b10f2a2b621d8cad5063f150c09c831f089a1e5400184e301f60a841bc83b106b63b9458543b18f2a1e6c5c7431f8afa2a5409c800301f6138c1ad854305420de438a8ee5160d0a0e1ae8d2f186a1c2429486eb2266486a0f0c0d71b1d02e65908791163d013e1ac8464808f15f40af837f027215f4631835b008e306c46b85670bae0a640f086810316097402785ef0bf617f43608237047211740ee880321b602e40f3805520fa0fd20f0cc630ace235c60d857d0272000c27180bd03c20a0c11184f711a20424562867d01fa10647988e670bf617f478e8eef085a0ec2141c1e118c60a6409c80030a8601ec56284e30ad62b5c5618ac1153609ac1ba858510c60a0a0f0cc630532306c09c80030a8603ec0f090a909ee256421f884316de0a6c59441e181f60a642a1807b12b210fc58a80f196de3674594407ba40e194c46b8c1b06b604c41bf86ff0cfa2a7418f816d05120784005807a808f318c1ad81310272000c271856b06fe1c3c45392270d02062c19885290e1603c46fa835b1aea0bac12e85430a1e161443e888110361f5409280d1028e354486a8047047222144a840f198c60d6c6ba8131066204e4001837f1bea09740c5868109c615ac2a181390a1e161443e9005029a02ac45482391072351c0d780f0914f318c1ad88a711d6211a453c70f18c60d6c09c800306fe37d4453495989c615ac2c282a110fa0de480291aa914f138c2a1850f05420de449e470f98c60d6c09c800306fe37d402380fd01f62542287c43f12b105f637f867d153a16ec0b690771dd205f40f042238e1e088a191c0fd01f62ef2183c71b0e12229c18386790cfa0c8c287922e853b0d6c02341858dde0a7418386530c8e0814692401b88f2006c00a91f90309257e07e870d180d257636d90c692b71bd46c54943848e2e3249cc0fd179124ce1828cd88c13235c30486530ef9243693986870bf205e2467c0fd1e4d088607e822090a30c0c73b40c181820562198c33110111be607e80fb158913de2eb86f9240e04c41ab8eb3132a18cc27b86ad0dfd0a6690385671cf6173c14c816e8b2f03f42cb4849961e0bf45a2482b8db2431a0f7c5f503dd094606d894284531ab49034139905608a409c922d04a115b62b6885084a315ec913890d04a11bce3798c769057385c415822916c21e6c5b1483b97c21e6c5f1455f8abe495c00f482b914604e23e5c6d31271165e17785968b03119c41543e788e64692114c1390afa08a42bd8385245a228c66d87890d6e1a0c34285b502b108a605381390afa15ec1c2922d1146336c3c486830d0a08a43e585b507cd08a609c88a30afa15ec1c287890e1648b4853858104521f0e1ab830f1a9d1ee62be82590c711e860ac825d152d18e683d8f668b0323240ac453f9546023455f44f78ace481c30288d087cf13dc1f38bf10f3e2f2a27bc7a10f3631ec602896b174d0f9e2b790a707ce1f5c80290a318ae1e7c63543e7a14e0f9c2b7854309ee1e7c5d785ff183113de8d0883b09ed0f9e2b783e70f3616021f3c56f10fa14fc8028ba707ce2e8a2c0c87d200a428c598453f90fa21fc80287d9214617fc600448181f20ddc4994139827212040cd41398336385c09c893c8a730d740234139833604e428e853f0a32150c2a285810af642443e1867317ca14164ff8c9a8273066c09c857b06fe1e243939091214e385c5b18b270f361e445b08b650cf21de446785b516262d6c1788ab089031f0c2b38c628273)) (q (ReplayFast.packedGroup 6 0x10620f4c8c90006029c24681e917162dbc19284070a5e2de20f4c0a70f36101c07d82fd16c209e45bb85411056036c0f442a19192000c053848d058a0a8429a42c5858a2c22150c5d7240e173c053857d0f362db4583840701f60bf4850837916c245743f3864d01a21f5481b86ff03ce049c150915907721b843fb806b07e62d4a29ac79b1b3a2cc2297c27916c50b165c58af118922dba0c5c0a70e29054612f8a96814f066c03d80a6818f2bdc6ce8b08814f066c2be80a70f42031c423819b014e21b449e854506f205443f287d9203a0a744a940c7814e066c2be8639072623aa053c19b0a5e24fc42380a70316228c3858003222e14d417581870589029e0cd886d0a5e24f449f8375108e15140a887e5017a0dfc0538547000615ec06387888a8f0dd4097826b093e3674081810915e2339486045458b4224f2053c375017a09ac4a680a704c6013c6ce810302120bac5c7893519ca0d3c0a58e5e8a5f15f429781588a6b09ac1bb86e48a5f25240cd4529847e2c22292c3b523c216ac2d7451d86862fa2253c61b094d146e915833504620cb438c85150b3a20c4375877a8a2319ec38e44e3915a11f20a4c3550eda03ec096846901b233b492087d7200a219c3dd814902990b962a384e308990666197920e81670b94173832f033202ca237c58320ae054a060c16b0d7e1b0c33c80c087431d6c081812f068622c4176826b0741113607e844c888719f436042a18ad6110c1d3846f054113de292842e89eb336c341871e897f259c152422586ae0892256c57513fd113e71c84f4860f270c183442b8a9a33a21f3d1f30cd109f62a5895c84631c4c1f340cd819a09f202ec05d0ef9020e118808287430dd41d043f78a52234a099c1330ee50ca6194878487cb3dbc7e68e711e250df62e7870086e30dc45dc432b811a2b7a14cc26b06561d6a111c53b112508362b392070c8e23420f9c29b164505260a4842b095906266a881e682731004309401184fe00442be87c302bd048e87c818e81cf11b407340e38c12054a008c19b03e600442be81888023066c0f9837d02721ddc111837f11be127c084820d05320c441ab857d17ee056407186f501ca0aac0db8763017a0042071cd9f06fe237c07d831109c60d5c2b580bd0022106493086731182038c21d84be81c70de4150851d13fe14d2008c0e30aca0de416787e7206e1f5407d84e30ad61c2c1f284b308ce146c1d282a10876113c3148123012605044d88163080214f43c080111972068447383f6802300447338eef04323cc2008c74f11ce00440da8068824715940a380d1024601ac1f9448791fe3722111c20d15b21e5456a41f38336088c288807b215226542438c6303e613da111c19b044614463bb8714844704e424f81090336088c2be90a90a2201ec09c80fb09c60df405e8e67015a15143cd8b6e8447088c3bb86b6844714bc1118047808e20ea297d1f50dc506261ab83070311121e1bf83570ac614bc90d848711021062203c407008d04e609c8002894f1954361413983361ddc09c857b094e385c38a481d8c4a1daa3bbc3570eed067e821819e8f3f02b45b8420199be1c6448885150cf2080401386190ec1161685087e50fb225d47104545815a2db229ac5450a823292277cc4916cd111e5708c4916750b5656a8447159906265a78d2f0312089429a82d486fb0df457a432588d203ec27785410ade04bc2238585054221f443f8325200a219c414881d029901ee8fa807a86fb066c1be899b0f3e1e54583479f841a2c2a3ccc11f02324902183d0a7060d0df61be879900f647d449e421b8482086a3cccb070f362c223bbc30f19f10df63cc877706f91e661118ca9119a1e7c3cc427d8d9e09f2471c6d517350b660e482d9226d235e18782a8919f06048d44487921a18dc243481d8856260a3ccc79918711bbe37a80e512f9083637785d718c5052e09780f90742052c107820d103923068a090288b6f0dcc2db42c58d020b1245cc7290e4a05ac20e415386f2054a454d1310b3e40a2453cde5111f223c4608fc2911f0f341e78de6910b01940834815a2b2269438347bf8b9e48cc337400fa2ee003c75381171b6916e619b85b88d2317d4013452f8a5e14d4348925c8753002407440a391ae0ea4051443f81ae049421f81e086a30d4490c46f788da380221fc43f0fa11b960818cc50eb516ee851839924be1f9439985ba8cbf03e417b898c8b772054296446f8a3612b213cc27908de193432f86e50b4e1bfa13cc7bf08de09e437b86850dfd0b5e34186850b75077e1c28e7505ae02cc19788850b4e077c01348858dbe421216bc5a90d0a0b5a440c64d0cbe1352438c4df24c5210e417852323251a46348878880770da42b3920d00751de61fe87ba8147235c13c80a30ca6210c0b6423f847e42821d8c9150ef10a4e46b83b117561ca4149459d89a620c4370877c8b0702b42c1459b870a166c294912d0f121a0c2ce455f88da157a431c3550db635ec3db8d1490b30d9c00f864f0b75210e26a888e904b11a426e892c8f7715c491447918bda1dfa387c78b0f1245642fa92730e5a12e492846f386c618b2347c3a71de919a62ec83af0dbe05b430786470ca6480c18a82651b1a1f8c2fe89850b22238a0f8c1d503e118ce19590a0892f155424b4427870604343c584270e4a) (ReplayFast.packedGroup 6 0xc30484fb03ee2d0c092895511b6157c00f8811160e2cc421d81478b06051c6cb46b783ee2d0c09286090a62482c5bb87e7064e207c5c58a7b11b62cc20fbc0a10c11051e3048579042e193c5b086a502ee2db2092c6e50e2a2e2c58e86090dc62ae42ad815506c22d0c17f87010f262e344aa92070df61b9c46d8b0716ee2cc4279829b0d6e000c3f390050faa20bc0928127033a03440358aef028e07dc0fd858f24ce2ff2380c60901f22cc446d871c8dc71b9430485790e2a2e2c58e870116620bdc4a78b430142424451c86e3171a1b1458383550b4e264437e8b768e031c0458e471d8f262e32372cb1d0e3a1b945a1471d8c122c7438d8b8d0e2a1e4c5c5471b8ab2286a38acb1d0c12270c59887150c121b945a182f30a0648b438c8b07062619ec3b286290dea2d4c5bb84f116da02f40568e8a8e2b1824372815720f20d843808b310e2a039437a850909311c563049203171a2ddc0018573025e1b945a1920b0fca11a453183fb06e627ac38584df06920bcc2db8e2301a215e427782731afa0c4c8fd470982aa2ae2380c60913860e0c5c586f3171a1b943c98b428dcb1f0c58386e395aa18242bc90910ce60dfc1ab830f072e090412f8aef1c422db235bd0a30aea2db233dc3130ed119a67c583c91f1919963cb879d193114c626f85308b0703e40638843128914c617c80db1c450b161628c16894303341a0448784b2087412c848701422c2a243c48704be096456d4487890e1e3c12f826504b2055425085550c821dbc84a837f237215e445492731ae6494423680030af22bfc5608aa7161215d418a85091a5e2bdc157837702063c24797811f2481128612c84870f1e05542bc8b0115fe2b045538b090aea34bc1998af68937167c69e448784b2099458344578b22047608e84870242047c6d9411d9b823c1408e8ea885df03ec07e8bc485431164361428f8076072a10ac5990c26160c10a82d5051e15bc87b859d0ace1f1c46485690006137c22b428f8b32367415042158b06184c2cc837f0afa15d4147894904290a3e2b783991b3a1c2c11ec23d0005085630485990c26160c10a859d0ede09ac1bb857d0aea19a4456828f01a2428c1cc87e50e164984298849b05de199432088a50afd126e304878f0ade1db42cc812f0b060d6c2a785f3114a15fc8608ee504390bbe2b080d1216e1b4c24d428f8c121e3c2b78e17000619a440987d10b3215d410a859d05de03e41a7826b025e0a3c369812521460e6426c84a10fda1c2c45d92610be614c469f46698b3215d48c9421585de0d3c3b6826b0a96036c36d828f1026206440d882d152248dc3858003042a18243c78e170add085607c9005214608542b48aa90439199630482d50c7e17ca330d0a70005195e2ba814e85eb15cc07d82f480230044492464d80222152309c011165d18260088b848be700445af45af80221e922d0c0110f4d16760088b748b330044569458380222c6a2bfc01115d915f60088b6a8adf00445c3456b80222d422b2c30d0ed1158e38584ee8a9b141c24c45478d3a3f120cbc253032e214c80f854506ca0d640ab4533955e151c558424f8cae41c20cbc53307020d940eb813120ee094c80f824f0b4e43540bf8cf30b92065a299c533049d151e21e8ab28a8b075c82990228a830bf421f4535899e462c268446f8aea11ba297c72718c9149627988b68a3b17248c044db89b613ba28bc5590cc913be1c291b889b71664911448d865a3cfa203c05b07750dc6453888f1f9a0f447e04251802209440f4434b99061c7a128c25117110cf64a18b0a864b004446342ed84a63652172c73b1fed0b5e1da85f10a490a662b381310bae481c921897905310b560088b88858b304c320863f18210946008825085331b1c0b642518f2e2e1210ec011160907a60088b40833700445ba8b3d01422dea0c5c259061236420a8c24915d1041e191800281c70dcc1b840b9a252361203dcab3015a2a9a008c0110335007609780e28023004403d801d158501ee00e80b900f62c743cd8b1f21ee2c5c70b8003064a2c5205cc07b003a2c743ca8b2080f7004403d8c6306b60dfc6fa801d017103c62f982e6818f0bb428e40b3a4024522053c79f1615007600e819a808f1a0c2ca857f0ec9007600e8d9f003a318c1ad8ee5003a318c02387951c2e000c053827f018e43dc2eb803b0da602cc0788acf05aa0942078c0f115d20c9457340f18ad603c426d832508ae2ca2059d20706b6385c1bf90ff06161c2438d8a9d24fe45b41dc80b3039a015c08340f189de2c02063cad915e601e65858c4916e1011e00e8d9f008e007428b80a71572011c00e8e17000601e41728b3080f31ee400e4047814e2bbc58381d515aa0de41a5801d1c2e000c2be8079059e1f9442e804721ee175c5bb86d31231011e70b800315aa0de416787e910161f94097837f171a1db402387a916620c2c384871b0c7219cc120821c80f3029c5838ad5003a385c00191ed137e2ae2023c12f053100760cd818b03d2085c1bf80a704fe318c2eb92070cc2054402380c704aa075c224801d067a01e2063c18b03d205440538217129a0b1406380f117160b045b142c5814e14d20a8c1e902a2318a150c8c9000507a60c5835d014e1b8c2b78eaf0eaa232400182a103d214d4599848d08ae0e645bc870b05ae))) (q (q (ReplayFast.packedGroup 6 0x4941508385040a458c5a48b5711f62abc22e8b4a8543458c66e884283bf0e148b18cdd040a2f645e9879d0f2e2d545ed81df11f62f4422e8aae840b458c2bc8cdd070a1e243858205057e30343ce879716aa303c901922d13862fe41508c0a857f458c66e884322c60e141428b56854318ec5924205a2c62ecc5ec8285105907e632e82a08313062439e873105c906260c48ffd0e6e3fd20c4c7350e863fe20c3c0fd05e621c20c2c52b22a905be29f8aca80771a2448487a90ab200ec0b790e90ef505be34489090f5200ec0b78751073d05be34489090f5247cc90181850312481c2eb816f02ba1ad42c881870ed106261cd8156830f17f46c6418580761a2448487a9130a0f9c0ab8689121210e43d4417f967a1c8458741619bee37cc2528df880771a240fc87a90076183c358816f02fd00ee0fc81870d1207e43d486ad21fe196c102818502c2159c1b4803b031205bc66385f90f71081634481f90f520afc3298647040a159215fc1f9030f481c0c389e30d850a3e186810883f30b8c3568653057e47cc0fc87c50dbe242c1f39203051e055a0fcc1f906d20d740ab41f983f20b8c32c91f3240643441f381570312454492441f985c607e43e286df07de05b2171c5d9240e055a15fc60f0d5205bc4c041f983f21aa43ac8e7883f31f14284850d030e1c048f992030ab21bac36f874f0eba464415f82290d5a03b43be832f065a07e4001867703520b8c3aa810b082e02cc20e44178f4e14cc3d084a901fa2c3406b8ec883f31564356877d045247cc20b8fff083a1f8c0fc92012292073220bc85701da47cc46a80a51bfd0afe0c386df0dd61d748f9920319ce1b0c3f182d8830f1aac9038689030e26043d441878d56481c35990ff02ad05fe87f8160818719fc1ca85791386156c0b7913f00c6030c5ab4063a44e1c6428a8201030e1abc33c86b300c643d43b08133216604140e58065246205fc47c40c38692156c89f83950af2489c4e18b2505e6000c06186ab073e1c4416d8ae3159246ec2db41878e32145426984d10d5e19e43599105231211cc3b080270ba6072a061c55b227e10ec33f8579244e270c59282f306de000c5a48349159216dc167857304821fa431287b50d7a19cc57d900d23d22d2a060c5910ede20ec2bc92270a06000c4e1810910f213641a48b2505e60dbc56485b7059e388c12087e701a2189467b87d5103e049c30480bd00d603043ab83130f120cb492480c3030e072a060ce611e023c1c3268f0280d301a43cb80690d12270c59280c10a06000c07e82f3070e04245ab806f101a085c81582671de101a64e18b250182140c00180fd05e604240348b5711f601bc4068e3900e61bb4730406986920304281800300d22b22060c67f082d01a64e18b2501f20bcc2ad813106de15e424f85b7059e042412087e70faa207c4238b53072a19fc22c8625076a02f426c80c119ee388c093871101a201ac3c4832d2492105429e86c708ee1d8c489831300d2061e0c382bf04d62c42423c24119ba136c807809d03ae0d9410148438f2e049220bc83b0193156c89f8131138615e490185d7247a481c36f845f0822105c29e81e70192178423c81050a3520ee09288318f2e2d5a416c79717b520a6050815690330ff425640638af6018c0cf80cb0209204e44a8e708f8f1f1c24347f78f3a04923e8c35710a10dd61b6836f06ea07a424388de8f6f366c09e447d9af61edc23e47c7989215f215ec2bd1cc1123624682348f7702041a043278026159c9038e390c8e354420281e703ee14f20c4c369064e38e42f081888f73071c0e481a311891eae818852c8f5304940af8777042b08540ac40b981724282116c33b04591e9e38f8f988f4b1a4c79b47a19e2a0f0c78746e781f603f45e0440b8dce102c62e479f97621b645d6422f845e46321f7c62308b617dc1f7479b8ec207043b2401791ba005c75381191d751e5618782a48f0345247a047738c2224a23aacfbf1fb60f0c7e547278ce203b443988271d8d04860908f1d1f4a04546f7412182423c0408b8dda824304640908dc48e3f3b2c0888f108e3b1c8c5a282f316651c561b290aa8e130c146d047018aee140c4a046fb821221e408e46ed991a30b40568bd88dcb494447e43e387c64512251c4a31f4d19de37286770f551b9e20580f917bd126633386fd09311ade35b8bf10f2e2fd2372c7ab1bce0f147db46e397961e3c5e646b78f3a1e4c5f946098bc646441cf4153815a478c0a9433f867e1bb2291c2fd22b913ce4808cb284370d5c10d443f99aa0fd20edc579066e075c0ed886b23710d3e1da91e10bee0e7a0adc0fd028f10fc28c81e0824b2b540928609028e2e343b6815b00060d3c5a187931716270c598863b07421c2c2778b06869f056c00180fb0ae60494304815514722ae438583991662270c5c584e90a81056e304815b16861c248538b3101f20ddc0ad8b43028e2e3409286090aa622cc3858a3883ef11b423a80ee82b7056c8538b3082b7049417c8373028e2e341a7876d04d61e4c5c5922d160e052e0a58582828f07dc0ab84f3171618241b486b7000615dc28189410876175c375815b168604944e189551662051c58344f386d204940fb8b4305f20dcc1a186090dc62ddc06d84f312aa236c3808b07166228842c1826b0a46052a371c3690d6e) (ReplayFast.packedGroup 6 0x133429e4105818a18a4082831502aa35e44ad9268820b14341fa80c5077a01943b4830b0209053e1b08156823b09e4116811c803715644d9858706d2175c3ac829100360f842f8862b041a0a641f085f12492178482f413590920be417f8b1e81032d8c17f8b3880370a442eb8759240e15644d98587010214043138617026a19ac8d985b10c62006c29e41358ab2175c903858f0d8e0da41468559240e193c46881348103481c2eb8759029e0a4428985591366161c04081a300ea2ff4903862b0cb60834193414f8d521e42040c59102aa0da42eb8759004602040a788db0e3904d6771840481030a442eb87590a26481c1b481550b0e156414e82a10c8e184409a87730b6a0c5c23986c90d8e135c165808106810a86302877e853b47cc3bf85ed17f90a462eb920706d2161c2478489051b25e49244289926a2b5a13ece510226398213cc11d1962044c08b8db684d7053c011426386e20fe401142518896008a11ec23d0d461a847bc423d9f521a9c7be422f979603ec63f422d8222046408a8dbc844b2c7417e82f9190d08862048f98843f130c0a5421d843a1a8c3d2421d9dfa1a3477c41eda1c245bc11a41e98d1e008a0eec5610745074e1d3802283a30e0411b823903ba454c116417389d2221a0b5c28d03fd0566878816a829f3e646ec83c51f2d05362fd814b87e619dc01140c788c2008a008c011018e052c0a6856f03d2053c14987f6829f052c192814d818e0564008814b183e0c1c128414b82b21664063801106060d840988eb303a6052c16a8e1b052615f4120848719f604920a5c14b0ade0534063414b82b2031c008836102623acc1838224827b12cc28f84b0802304f4309814b0e1600442b783250e1a0dfc11e401182be184c0a5870b0b320ddc063837f0622385c20c926111be004408486730ad20904243814f0afa08ac3f480ad1016398415b821e829704f416a8613018e05640e88375042a000c07e815f06fe0c442cc88df029615cc0a789eb090e04943f2859d100a039437a82ab02e605ec0f6857e842b385c0af41d1827a0b54063856f064a05363c787770249052e0af8159018e0d846ba857d021200442cc8613018e087405e80ad1cc20bcc3bb81e8827b056430980c7183e15bc09e90a9119216642ce829b000504f60638159183e15bc3d4879d03d1031e063815e825309ac1b982f90686052a063c0c7024a085414e8158818f031c2b7821502b20d6c098868902521e3c16a85671cf6481c8cf85cf24861bfc26a87050d0e0a24184822e825315f409485f30882056410a8599214e000c07d91d1090e2a5a094c57d018e15bc10a85990f1e0b5410b82790afe312410e40c7818e097c31c8214818f031c10a815906b615fc7b381250f8e1662063c15907aa0852034c8b90219008e034856b0142008a060c0d70a45008e06380c1155e008c6c28b5680472c442b580a1159204a40608aaf018e008c2288b4c8047031c2b580c1155e324467680d900460c7418c8c0f027a2c9451c870b13d6325470b8b550a4a15d4647413d918630bc4ca824104c6325c67d8c8e825304f40948995060609c41ab80c701822abc670824d0f6e03445aa8ccb0fa234b4374814d02f623520a6c0c1155e031c12680850ad615e484a81710b4e06dc115841d0b222624746412981822abc063812901a2338409ed0a916ad04a62b580a1212a04a45aa813d20121bf4495820516ad04f651c8357221e1ba413a88d68253155437a8311027a1424685876b055606f437d40c78ad602840948b55018e2d5c3c781d10fae40145ab8221029a2d2a110d0a7164a428c2ba8b4a829b04a45aa856b029a3374102c78f024905363eb9005214230ac4c4814c83a307445dd4189a31e0622094c56b0fae40140948205159107463bb8bd88253385c00140c78fae40142b58129018e074400182058eb608120e8c0c70ad61f6c42f81d117b604a45eb827d17aa14243eb881b147242544e1870b164a08845da8315008d08164e18b2483a302842b540c7825215ac3ed87d516aa031c05081d0818f04a406380c1155e154c3c78c9305fa13a42328bd883a303045578c9509d2221c07d8bda8253030455787db102e429c5928e1716aa14b42b586d30dae0ebc5ab40c7818e429c00180c70ad60a840608aaf01ae0814063834d0fb61ecc40b87d50ad61b5c17e84e9052204a451c817300d61c2c3a5860104ca0c240e842a193862d52102c0c70a720812040c081080908163eb90050ad62f6c66e8c8f214230ba063cb250ad61f5c40d8a390e162a4456440c38cc6169a034c069166d03062b5806902aa2cda034c0c10d12458c3ce8b5513862c9410292031622030c06080692056031c41987d522c613642848503169a165c001420590620302061c0c9105103060608b5505fe01a457d8ac90186081458883430b0616dc3308b24840b458c060894f155e04945648b55040a2d5c854844f02fa2d34001829b1649081606082a0818701a457d9163024a03045aa824315c647cc3c98b56818345ac092803b16ae458c06080c283bf15e4213406980d2458c66e820503c6403c0ef8373068a0afc00182e3164a131c3ad42e3a2c6270c15042bf80d248b4150c79316a901a615f82a1070a458c8b588fb00d2199215fd16319ba0e141c38c9711f6055a150d16319ba)) (q (ReplayFast.packedGroup 6 0x12ce0e98fe8889717b44d2862a82f3019c0bc41a38896068a258c63f02490c861908fc4894719c44138fa0886f3f5c7dc82e31f89071e7e78fd706063ee20d5c5090ed500b6251802d0b92186c00881c703563f1426a8f82805b00b40d881c700210f8619691da805b00442c88621086e441401685c90b96186c30f83e11cf2111c3b884b1195e1cf439f8f9a8963188421b91050b92172c73c83e1035600b430f869d0ee23ddc39f8b8e886f186c2cf802d0c3e188443d8e31038f186c092861f086e1e3c3cb81c7168910de2e485cb1cf2186c30f81c709490f867e98deb060e3ef20e3c02d0b9a186c3109095134a09646a781c70a1e10da0e0c4371a9d06be2aa8010805b12cc016904507c206bc0e085cd0b92172c30d861f002239e42c884d709ba3f3c7b885e71d361cf41078b09171e0494258879720d62bc45a28013001207940aa809f1c75137630d84d507c1135e7af84d58d3a0492016c01109660f840e285c90b96186c30f8e7909aa00b47de8fb90d3a1dc4657873d0b223ed226ace791bd637a434e8771195e1cf42c88de4805b18842e484b3060e00b42c88fce805b1884183861b0b9617242e683e10966135473c85911eb6493434e802d0b161fbc3f980bf117a17a44a185ae89ab06bc0e28dcd1ed60c1c1e88f6e899b1a4c40744cb924e378a263cfc11bc60c1c7d944b38b92128c1f0861b0a8e04921f0c1c109463e0c0e083d1038a18841f08f84894b04942528b8e896310dc67944ab968a2c241238124894b1e745a344a38b92172c310861f002239e4251834f16e20d3c3c78b6e8947186c0924439994e1e4c63e43219f720b946f441739f32376415f8f9c818303ec2b984e90182035c17e81730a820c843e9873121610d1617f8344827310e4286841d2082098c2ae81388873107481e849b0aba10041da8439004d12368c891e10f1912163cf8b9e88c33f3c1658fd688971eec29e44479bd23f3c1838fb8888b0c947e742219f3e088471541ef83de1e220bcccbd099605e20c4d0690312417a218c1d3086110fe0978632887b109c36143a78aa217fc8e683a6887317240a5437586ea3e1a21bc32d229510ce1ae85a110ea2242156c99705590746184819103a1109e22d8010883311b419f40cb8196335220bc38103ae33aa143c2871db1027604e815688271b44013440f932e075c24644099d2e3a4c1818e9887cf38dc1818e3280fb01f41f343f98a0a08c21fbc56d0cf200621f7cfd506063f6a1f0c3d707c237421f3c41308090f8688c81171de50f664bf801087af3e041838dd087ab115400843d3830a0eda0a0c1411aa50f462c88010879f00443ce812523e60f363c98b64879721dc1e58fa509523eba1e5c4a509450f260aa8010878f1b54667414996022a9c5608aff1616152c2b98148878b089c90084aa878727540a543c182aa2a921dfc76b0ed20d8c36043ad8622013a105c20b0a1a12141ce862f06c616b21a9c35506a62a921a2c3450b6d0ea62bc8010874f0234322840e86c71b14348417f80220ea400183ad0752000c26e83a708f60da41b1817f15590eb623484dd11b62c8c46c8ac6875300448538b2305162ab422788fb024a2b1c1c280f915f20ea459c83ab88de2cea1d4c01111f60e1457c8ac7089e049410b8446874f1b4c36c86d5161e08c45a341ef83de1e2a1d1cfbd1f920b547e9439b85c63f221bacf8506063e021b8c3bf07590d761df860a80470f5c011435b87b2008a036c06d00450d3e2228022867310f4011432789f2008a192c3cf00450c7627380228633139401143138796008a183c3c900450c0e1e3802285cb0f1401142e38786008a16ac3c100450b2e1e98022857f0f4401142bd879a008a15cc603004507c609681f08107094c04141eda0ba07b20efc26103bd032601d80c8856b177c40941538aea054a00ec57500390a861ab8794853f003c1a7428d8d521472127c261049d08c638d8010842b15ec29742078de6004204ad2030021020e1c2808280c745149108262802b00541d4400f8e32385c2bd8095042a140c1d5922d24560cdc19c828d0ab6018c33f82e1040e45644d2802301921c1c3b287610f3617b41dc81c50d0e1f0492881251afa08c466b829f0c8219a48c184c90bc2003a14fc79715c108c605e8231053b029c56c42319d0e13c45bd4063842a0a342ad922b065a0cd491683ab0a06270c2bd8063053a175c903851b0192192c11886eb00ba0ee423a843e80c708542bd8503051a156c2c989c312220a04031429d842a48b41d58503012a1c6414e80230c521d841038814853b08542bd8503051a156c2c983bf08bd0a66545918285230494587879716410a3670b8156840f08549158339245a0eac2bd871909fe1554103846d134a1b92100c4370a4210ca04ac095002106de7bc8f7f0d323df204ac57b0e32270c28181b7012a0fdc2c940958e32140c0db829f040218a41d5922b065a0cd4916857b0a06117c2ab89a519be0c4c33d86150eca0ee401386f50c6a108404a8d55226909e613c828d1cde0ad4748428d856e0af213cc2b91d0106de915832d066a140c100922d0756385c38c81b7062619ec15283b9030606f46be88f0836f0c4c33d81b7054908b6278802283c3035c1bb80f903c214642dd41e185fa1eac0f087331165083638987a28347) (q (ReplayFast.packedGroup 6 0x2042a89235059e1f943ec85ff1b3e2b72002c00f0006004451c870b01420e1c040804d000a066c56c837713d500161bf801111be0994092831106ae003c0018a390e161cbc0028acf08a21f741668d9f090e0d4455f404d862242542bc86f5083e06ac314869a800b0d543b680fd04fe04b41bb85730eb60bd492087e50fd21f9c06880d501a61f6445781671082207c81b824d1a2a022436982a904d235dc1638799023612bc09e846b00a601342f5800508de20fc44f83710dba09441ad408180222b2c0408b13010e2ce41e48ab10af202841bf8a3916ca03045b183111386003c46f82af164e000c20583770ae60bd49208b5b01a21bd420f8457038606aa060c011010e2ce40508b6507922ac43c78154810f03045588087024a08440608ab1010e04940408b13012a0972060cacb002203045b189c302062c9a060c081162600441b08acb02062c9c46d83cc8103049c59c8081159600440608ab102062c9c1c188fb079905560438124824f00440aa8ab10183020456581e1164e0d3406086608103049c5b2808103ab0284008408195962ce40938b6501022d8c00889c3001e2c9c00181d5222e158c57e412796c62b2c00889c3001e2c9c001857309022ac409381551671020659c808105f20254589412795962ac4081c0110ab60dbc1228b6504da000c08187490fce0bcc3c987d50f2e2d8c092828100520c74093862500d60f0a136c24516ca003c1364245802223ec1c28afd03aa000c227800f04890756179801124164014417819d15ca47cc09282470b062c4c1e781d4810f0a2c565801119ba05540508ab10eee021a136c79316c509763cb8b64848b0494108c79d16c508066a9915083e3001c0168385116a112c3c241d18022337457c81f1167a152c415885b200a07420f8c3a9002220d40088cdd15f213a456380fb1b3a45c459d8b230fce074c08690370e1604f20e8d171158d057e67383be82b705245708af102b605240ab8af102922b8400880a30006113c3fb4149802205240508af282932bc40518003002205245748155214e2a941a98adf0cbe2afa0a4c0a300062bc455f801112fe00a410240a395e2028c570814915d200440aa80a1154a0f1c579414995e2028c570801102920494050878f15e5001e016800682932bc40518ae102922b740088265132a127c2bc909519ba20d48c88adb15ce02f40e986f9157e042447940a395e2028c0adc79315e5028e0518add15e21e74854812515d20a4c56f829b157d028e0f88af315e20044051815b02be238456f415f86de257a0adc8210fd6482c55f40a395e213a417d8aa501462b7c386815a829300441e0834d01822afa051caa515e21e4c4128af315d2028c3fb40b9965202b457b40a786562aaa047cb65157a023457940298052337434487a900523374340815f04ba0742014c0110052023c0aa80a7001e113c05c40a7829200442c88029011e05542138003063a2cec57f837324164014417820122b606740688ae723e61c2412280a684030bcc17f8b2913862dba0a4c0110b220044014808f02aa109c59d8aff162a0be40a48003001e429c5b7831716520c9c6b0812882930be41a185790b6e090c57391f316e21db43c983a116de34bc594412b81f20c9c89c408f84de0dcc04789a721420b3c136408f84de00a4008857908b2109c21d87e90fce1ed481b808f15fa0ff40958003001e113c0a4412b8aea0c7407d81d3027a4534217408f84de00a400880bd08b2109c056808f02562754001831d03a6164474f412b801e113c1e68b62811f02b43f3881f0fd21ed41378011005205542bc8427087620640bb82010ce61c2c0018019001e113c38e8211166a03e4047812a8423401441787e7103e0d246c1879304224844599426f8aea004401481550ab615e422c84270876213457c8b390fca1fa41bc83fd103221143da867304021e2c00c8003065a2c8c007844f168a2d1c19388b70a9e034420640298052055a136c003214e2bda100c573015a0ff421841f18f262bc20eac09516c505ae57c8149961203a63c98b0a81732cec053cb6f01171e4c5b840298052004451c870b212a19cc0508459084e10ec0458003063a05241bc89eb014d022e21d801108b2425433980290142003c85387770115029e5ad881916cd022e27380870f0e20645808b0915ea0bc457b404f8aaa15e4236892309f604cc37b883d080a106c00586fd01d100a63bb843b0022116484a867309ce1554355837f04ca02842bc812f0052029c272876d0aa6022c2ba83fd10320e9c57a8adb06b2013c48e82eb1b0a05ac3eb8581067d022e2a9855506fe09942bc8b1515fe0de40f88ae706b2013c48e82eb017100a621d801108b2425433984e70aaa1aac1bf8265014215e40148359009e247417580870aa2022c58a8aff017326fc0b584190005022e2a8857507fa206421a8af5206a213a043cb5916262bf405c8b64805310ec0088459212a19cc27385550cf219f41328a39014215e401491b1069a0f6c5ac8afd11da2d9457290a1095a0de40ea876d0aa61614043808b0fd20fec1ff843f00021ed437b824b04de09b410080030b7a0c7a1edc3db011a206457344e795622a9c40c8ab289cb2d640568afc89bb1abc35a8fdc82a703e40a944d7a11a04f226acf83057a3e1a244c4890bad) (ReplayFast.packedGroup 6 0x91645f80108477337400842398cfe004211bca39002108d631680108467106c008421190220042106c3af0021082e924801083ff1094008410d821a00420fec5d9002107ee8f98010816f02dc00841f7a21e00420ecc807002106e684a8010836f410400841ab8aee00420cdc4fb0021064e284801082cf141c008415f8a0600420a9c501002105162868010826f116400840ef8b26004206ac58d0021034e2ad8010819b156400840c58aae0042061cf850596374204bc587002102461c28006811b00442ab85ed07723ffc343408391320042039c08d155901868dc8010807b004466e8011007a06441b28131101203340309249244600442bc814480c30044030813106ca20241c2857912aa00f40c982530322075c47491c1012215148414061802204c41b288090af200f40c88083114a4704841403d81860f2401e8317018a01cc0b3802d00c2047409b810880c3004406183650262025a01ec01101de15dc03080c500e6030c1e483650ab6164c01e889d04a6004406183650792057c03980c500c203bc2ad85770b2600f487a80d304720354452816705da1a6a06ac3c906ca450c0fb902302a6151201ec0110aee075c106811d2286066c12981fd0406408c11c803d0dc203520cdc7af023a00f40b3904501a9034e008825708b6066c44e8803023a034c06a419b8022116c12b825b03ae265c11c81ff0d361442077c0c302120184062807306ca04c408e8011012f13bc8e0880880c30044062807304a60184452809701de240c26d40ef8c52189422f406180c2031404bc9050021018600880610c52116c22a801100e6094c4818097018a057c1e483650ab604c48a18589204615144778667047218c429e81f722de031a030c3c90186094c04b80c500e60d940eb914303fa408c0dd80c701a6117c0a981f700c1034e00885892286103c030889d13e607dc26840c580221644039815f01860f2406287b1062e03bc0cd80d3002213ec25140d3914a0d9409881091542020419880d28337004418b87b1033503be00880c30792031418b87b102be03bc0cdc5010a0e000c0cac6710212209c37c8f0a81df030c1e480c5062e1ec4129807302be0d94077823b032a21ea077c17322860044811828d244503160088073018a1d5c27740c582ce00443a984ee80e7004403980c30792025c12980c50a1a14041f4850707da0c5c0e4815f018604241e4800306ca075c0cd80ef070a23a20cdc011062e1ec41b2924903f61b0c0cd8ef1036e0bba0cdc671104e3c2c7d58fb10d3e0bba062c253012e075c06241979e2a3f6c2548fb681973b3c78a81131f9901ce129836503ae01cc3d78d41033501ce04b81d700e603168be819a80e706f40dc8073012e0f240658003018603141b281d7026201c4739819703370e1411a419783ae08cc3d683410d2a1d9c0cb407383ae08e40398236832f1ec41e540cb8022030c062855b0aee032c01a81f7099e108c2c940cb84a600441b292490ab635044528577018603140eb8131047208d48d38335125e14f4239801100b601c406581b907a633c44cb845e8197004411c83d308be1a6c29382ac818b00441b28109019633541298577018a1eb4924814504710356008857701aa04748f580ee82cf094c0e740c38186057e008836512a905560698080818f0fd406341538022156c09884111b45030e09881d707020d9483b81970186407a09ec02d0c5504ee1eb8f84826f0e1427a412783a63c72081c611088503c6130843c81af11a426f891a81ab11d41db40d384a20492053cf59057a3d72052c08901e218aa050c32505aa3782044c02d1169021e6b2837d0d85014e102804f80a6013c002801119ba02f40438ac5159e0bc43bb8ac2810f004466e83550eee04dc43988270ce203b472b808703c202e2043cb0d0cbe2c5a027c011000a02042a8804f005225fc001810901f613a415d801112fe15540408579212a0dfc51c8679106a20e488783630d9a1b2c04383390eee2c52043cd191e56068c39f83911e05013e008855504ca001409b80810af242541bf8a390cfa19e441a8acd06720ff41d3815b06b224740278839221e092c36681d90681014e008800501022ccc2bc909519ba19cc5848b6f07fa014c41a833902a62b5a029c00516de2de42488ad6800b030400880530a1243dc2aa8005010215440968ac5166a4254007804d00062c342b989bf01ae04ec57b87e10b2a2ca48fb88ba80a700ec09280050022020402980c116562c3443180a11669014e00889c3012a00440028b2b166a2b1422887d710ce28e4007870b00061be42b98cb2807700140088137010200ec132808701120eb402988df132a2b1405280a706da2cac59a82f5045a000c2818e368113021c01d8005026e21cc04480c116562c3459a822d0db6120c43287e11b0903064e180108113021c132803b000a00442868623073a18f4044830b01ba1efc3b5408996562c3423e8b34810f00442aa82810076001404080870de202240608ad9159a2b141fe833901ba0e9c55f40c18022142413280290c4a057a044c0110ea228e2043c0110a120c5440e405384ca0c44286889b04150016040801101420014029808715b22b0c8ea8d9f157d021e0408551000a014c567800f000600442848ac3089a1eac3e5831c80a7003c0018377000a))))) (q (q (q (ReplayFast.packedGroup 6 0x9aa119c03102be000c07d8ac6845b0f440a2820d02be000c1168f1104b6074c119425b87a23eca119c0c10dcd08b6158822701f62b32113c2331e1d086659880dd81ba0c8a106c15f018204220ddc0c1021505e67908f231cca1dc414e417384b6371209cc1bb1e3e0afc78d40e781fa03763cb8bc8813717848a8403181ba026c01883d1028a039c10c40dd81ba057c0a2922081cf026c1e881450326039c10680950eb205cc08881151b720f2407640e782be000c37c814502be03740c9817905ad037604d83d101ce052a054cf111b860b94787409b828a057c0c980dd07920804033809b093a06f4054409b8136039e3a982368137057c0a280dd00ce064c1e4820107a2026a033c05b1156019c0b440dd8792057c0a281c3032608041f180a980620f440a280e7024d026e43981128063057c0a2910d07920f440a2815f0326089c08480a906f608b40a587591996057c0a2810906f608b41e48193044e02a401880dd02aa3d341e88145029609ac3ac9225041a3d64336809b08c6010a06ec15f02120dec1e8814504ca3d9c1978f690c4a052a018c15f02120dec1e483d1028a00c41328f6701ba0cbc1e28f69064a10740a5853708020ba430783ac8063057c08483d11e9a057c1e48145078a04e410680310eb2052a119c3811e21039e089871f02220e6a070c2e905cd01ee1338d7d0185009611986e908da066c0d78ee101c2142c07381ab07aa04dc487835b018e009429e8cbb1ae20b2c6b740258802100c01383b300490016002807a84ef06ac0a980ee84b7372c1718dc68227044c765422d910a042413b8f688433370c78a82bf1e2107ae1028ad883770b941898f28831f0ea40f74127824e3e6209ec6310cdd049e7ce82e31f2d045e85286c08087010c190804307a2111a057c027033601b41d78775066a0cec1a5406d8b721f7a022c0090026481c10b809e8087049c6f48fd722323c5c03681271fae17c488c8f17244237a40218045026e04f40af81171f9d01160938fd720d248840218de91f8a1074222819b0281010e0938de9220a3f5c7b885f1244241a488c90ed00263a6c0228fc5088a063c202863500850116022845f0d121ae426e8f890ff213340f183891aa23e7c71d81bb03ca3d7a036c10f1da1010e7ee82190bca3c5c021806d021e02bc7688077227a38ea0c7cd7301aa12f2093cde9057e180423083d11f89044e76782e31d91029e7ed80a71f960b8c7df40a7814e0f441f78fee814f13640c780a702260fbc7f8411386063efa053c18f014e0b2c7ed40a79bda0e540c784d9045a016c1ce914900ea00dc71e8127037e044c3c08fe1060e096c05382ed057a07ac67b82c484b70f7c35e825a860f107409b918304b70f040924113872a136402d91511daa044c78c84c9024e06fc03a800b035618f411b800104b6033429e80ef08221692176c0a705da0af212dc4d9031e016c8a88127037e452471e8075006e0e740ab80d30e2a0f0c4a5849b026e096c15e80a6831f13640c78f391bda3f540c7811722323c620c7cfd5031e3efc1838dec831f0714093cfa30232047c78c917f1da9048e7e58ded05ca3efa07bc5ed0b92024489840f5863a049a057c0af01ea03dc09140af82ca13ac27087ff0f9a063c07c80ae878f3b346f2810f1e250f061e583c1078d0f2e1e583c11f210f2e1e086931ff50f1e351868d1f290f0e882918903950f06345869d0d2e3e4a1dfc5ed02790ede0b18280875f1d6433843ad8eb2186420941d1968a2d1c0e88b0e86730ce47de82e31fb10e967c18f8705c63e021cdcf0f07030b8c78a40e981d22be219ccff307363f9a180cd7d04ce0dd2143c2871f2d030e0618f86857b0c9c11684d503ca3052006c2b1001a0af400181ab05bb41e407742b186720202006c387057a000c0d580a1009a07140de81c3069a3d641ce80ef0a56033406989070106239402b917f128e01d4155809b21760e8c00690e50fea208c16e90f5072e0ac41ac830123620e021cec1ab035e243a15ec31d03a63f8a026c2bd00990b561098afe8143131c05082d51bc90e5618e800285ab131c1728fb481230ea41668090848f091c56042879f3a0e941ce409b81360a1a028c41d00a2020215ec2d5057a0e5216acfc305aa3eda1d0cecf06063b221cfc1ab01dd0e767cd83031f2d0e5602683031f6506060c0802d039901ee03d8aa2869f0d3c09243819c8e39143a08e2e86fb02040928441167508461088373824a1e5c25243718d6e0d8e3718bce86b706ac09e8089126d0d4e2e7903e865711b41954351827a0224441434d9f363e6416a8f96809b3f047da82e31f9900460268010869340ec008406980d2004209cc13900210d0692d801086630f4c008432d87ee0042195c83d00210416082801084b7096c008401b80360042192d03d00210c7e8b480108623125c008430b8ada004217dc8f5002107e60fc801083bf077c0084185830a00420d3c1a700210326064801085eb182400842f1883e004214fc29f00210bb6380801083b7076c00842e191f60042167c94100210b3626d8010858f153400842bb8a2e0042156c4ef00210a361ca8010850b0a14008428b85c20042140c39f002109be4ea801084db236c008426992aa004212ec80d0021095e89f801084a3113c008424d906a0042125d2230021) (ReplayFast.packedGroup 6 0xa64109406183360e72024c0bd084e0f440ab8409070e03ca015c6d90dae329200ec139084e00740388061012600ac18b80490c7a0ea400c86ad00020cb432981df021a08ec0fa8144809301840388139084e024c01583170c4e00741d4832d047602f400c86ad021a0b442e881cb00920b4c2e7865303be000c126882702b6074406780b91d11033e8bd81e501f6381a049d07904ed00ae00e802b0d5a0a041d4801900c201c412681391a8e055c067867100061ec411d8092819f175c92185b48057189c0308071003a109c06f81c905b217440ef802b0212033c00140df84760ea421380df02a6429c0c2819e81bf189c21386c10476000c87080df08a60fca06fc23b00c201c400e83a9049a04e419686530b9e04d4049c0bd02e60262030c09302a601c400e83a9049a08ec09c800300c2195432e8659065a1c740ad880101be03c65b785291689037e0749171200a20bc0ce81f31679018604980d500c102e614487930539018605c801d084e098408182db0c7a00040bd835f0126054c03883a9027201840c7901b12f2450c363919880c30ea419b833f0d96018205cc09302a6000c11d862709b201c400e83a9049a04e405c80df19a2252c0788281021a01843568d1106da466417580d102bd03c600e80b901be252c1d4824d027233448e1809302a601c4396830504e2053c15340df8126054c001862700e2109c01b82930cfa040c08482810bf6052c0df80cf82721c7437c8efe8173189c0498153003a04e421385d1017200dc33e8103050206d40a640b987520cb48e1894b21ba1cb414040a385ee314c5de89eb18a9017e02f818d17d9024e21383a901de41e4038c77707920ea41268873075209341e480ed0476007409c823703aa0d4c0dc86a904ca0e1c2138689104e02f476e8ebf1cae3b6432682891dae1d0c7a88edb1d72054c870401d8c4e0072015c42704ee13b483c4027847602f200ec02703b200ac00e8427004e0884040401d804e109c361814102a6000c13283a9049a08ec09c871d021a07643858081026a0d24038801d158e0bfc56b401d88d203ec2b98cb310de1fb49058b4715f2007459d407196f20bfc59e4027884e1b0c02084270d86099411d80f10d7603fc015814102a6000c120867d0cf219cc1d4824d0272034c90380bd2286050c06f8093004e168c1858109017209d48bc82a5034201c413c80a3166620041a28b2280e30a2414e8793014603a44008e211675009e038823b017a000c1d4824d0272109c01383f30b7a438403281cd0302438c0b986890132209c7528e7f1cda1d1415a4099904e3a3a049c0990126050c9038e731226033c01383f3036a175425f8670819f168c23b827b0616033a06fc0030752469c8fc853d242611e408686c70d9e0aa405cc7b1032900ae21386c30056481c020402b81be109c36182650d7608ec09c826101fe3ba4020814300560c5c164810c8057109c36180df02720ea412686bb0282054c00182610082050c132914304763ba407f81bf036602f4344827f060a07bc0848783032600ac144870d01722002015c117005636a40878dae822f393472a810f8e6a017a015c10f005639ac72d8e690b8a1cd408b4193817a064c72c8e6f021e36c20c9c289053a1e4c59e81f310010516182836b0591037e21386c30282054c26c82650752093409c81b3028a481c0ec80df065a0c14498417385120a743c981d081bf034c09882eb00060ea418b8361048a034406f829502be0db403092130345057e8ad8800828b109c02086c28283109c361826507520b7209cc4270042188c007828d0fe1048e1598b70822f3b9c1ae40f38d5e00a40dc8ac680e702040398ae081c306ac29a40dd86560d048bf80c681af1e4c563408d824e1cfc19c403787f20d22019c021059d00c60ea81568043057c0a282f50041008e0df805b022d0086011875f07a2052c01880210eae057c0cb8002804305141e880230ebe052c01982e30bba1d7419c85c1011a1a243978607111602fc01081ad1ed900860a280230ebe0f443ab8fcb02be0082019c0230ebe1d741e881450672052c0df808d0d121d5c39780328043008414782268067052c7df83a50bb61704303888d111641b405f8033035a45f47b5860d1d2500ce01980371c66171c7ab408d804609740a2815f05ea02341e880230ebe052a048c13902e502361e880230ebe05140af800300620c3418a822701f603f410c4031804605140af830d0215008e1e88031028a18940118753005a0244046828080630514018829f029500c60a2815f07c600c40dd822681370364089403182be0f8c0af8145004600c40c981270222044c04d809501ae01640a08003083a03ec07e80e10182037405440e181e6038437c40d7828a049c0889151022502a61778c6701f22faa011c14502be0bd40188145041a0f441168753004602a477f80d703863c447798f190d4e18940d882e71dd60adc62b40d781520e240e18ef28047057c11980230006064c07d80fd159e035c0608b90804708b41e8819302be000c07d8acf0eb2175c1198753041a0514091840b17ca152c01141238ea6057c001819301f62b3c07e87590bae05142a4802317921e5c3128b30804711a430084d905ce0664105847f10c221040d8826b02460454254802284170344088820b1eca)) (q (ReplayFast.packedGroup 6 0x1dc0ea82f7024a1e3c59a407785fe006439787b100ee081c1b690a90e72028a03bc05905fe0bdc62d878f18ad006600c8077070601e402bc2e102ad006602c80770706081c13883a90032043439487250e8e1cfc39c82eb05fe015c0ab827102620d8407287c91d66233c384891f1dd1015e3978371168e1e3c21c8c7f045e11a42a58573095e015c4348ba510ba0d8491b80d1135901e602c872f05fe0bf4112878f188501de02c812500b2075417e807700f21e3c56c407983aa1cbc092878f1e9a1f0c03c814880ef2c743c78b2080b30bac02c801d00ee09940dc8dfb05ee0bf433c826f161a1c943b9803080ef1d1c39c8077003a050411d82ff05ee021a03bc01d04de01dc018408798aa30741918bbd09ae45c203bc3a9005a0cb202cc739046e0bfc17b83a9003a1e14086867d0282315408483b506463c9202bc4f3085501560268e671d160444729404d84fa047c08c8e4c80774434018802d038a00ec022c003063a0424789803f8df2000a01dc0c1014900d61e480c700b6003c06480c10006042418e8f1301f60c8c07380a8806300c41e88003005f0c7401880c7221a00d40148ecd1e2600bc08880fd01f60a1c184831507220e3411a8044805f00c4063910d1e2600d4766802f048200a40ab80fb0df200ec1b8836904d900ee063830d050e1da40888f1300760b7c0b44035805e00c40148003006a031c8bf831d1e2603ec8a882410792049437c8ac7048e092420b8abe806b031c8a8801502ae086c017c031009a015c0638087000602340da831d018e454402c917f037e0a1c78983e5017e222c06381bf050e3f348a88013006a00a401783e71bfa071c2df8fb50bba1d14889402f818e454402a840900b200fc7da80770ffa1f3c3fd906d03a63dbc7ad81650b8600bc27090b50202078c05a8209060102360018057018e013418e81bf050e4434046408780ae031c02681bf050e021c886808d023e0e82046cf1302223b32043c057018e01348bf915103520f241c780151266000c37c803a80bf1b140fb405787a200c2026c03107a20dd2018c04d0042144c0a58031221a089c02b8141000605140ab80fb027a2b5c0a18fe500be04dc083405f809a00840a587450e6a1cec09380a7067206fc18286c50d861b0404385f502d9015e0a5804d221a089c018802100ae017c00180fb06e20ea400c8383050a45b40ab405f80ae00c40aa804d0042144c0a5910d1e9a0c2411390d1024e0f2471a81111c9e044c247808c80af0134010814b0216089c054805f0f3a041c001802101f603f40ea80448063000c026814b221a089c02b802101fa03ec01886b7008a0d8c1e481b9046e17d47a680b3083a143c0c59130808b02a402f878f179100c6026814b012e0084289804500620a5c0f34045842e452402280b3082a04c424440d7816601a613081f880af00a40a08069229201547498057044e0514079800302ae38e411d8289053a03ec06b4069828a03cc014804d0a26051c3e4806901e600a43d88317024d051e0ab81458052000c1328ce7221a089c0a284a706161be20a2c003005244341138141028a0f24472414581f60f24719816f1e9a1be20a0c141000504f60fd85d706d243440ee4043810204f40ad86450085050e158802a8283074c015413780be1e4c49c8bee822f0f5408b41358f1e129208bc0c504ed043e8f085e3073d040e010825681ff099418783f104ca0d5c1cb8335093a34b40de90df09f90036006802a8143429c87a90b3043d026e31482cd0d0a1a0c2d98cbf03661752038c21d00e201f603e869d0d463cd203ecefb0d2e3be2038c3a901a600a4477866d230218bc89881db06ca1124101807d007a450c24c827280b702241df828080a3121438188e3173900ae050805b00a203fc397802900e206e411b81d50a2624ac2f18777005a026c338802b0671026e014805b00a2028407f872f00e2144c0dc892b046e178c1e48777005a03b4625809b1731028602d8777162a016c11b870b00520f641e4805102ce09bc00184d901fe0bf4050808b028e2e4c6ce8ba081430ea4014832d061200b4093408b8dce2f9a02dc08b02ae38e402d408b80b6022c07f81fb04762acc59d808115ce267457f408b80b607ec07f823b04a22bfc59d8acd15ce000c121834480b703fc0458b3a80a3007407f805103560c9c01483d901de034c0d3872f0142016c13190692232354c1e3405b8e5e016c8e5818881430f640c2833101060134050917f128e07140de82ab104e0e8a028c02901fe040c9108239014207140e181b1064e0d34287810f07920704472805107720b52087c0ff05fe2cea081c02904c6451402640ff96de03d600780f481e704e4010802901e503d609c80210052018c079c6250099037e04a80ec819f36ac74a82e51d25024e014845e80770c7402b8f12805308ec01d802901260f24563409380520e1c566842700922b5c3de8acd0076109c0fd815d02fa09448bd800304de042437c81e880930084007829f0182000c08486f901e900ee0148157026e020456683fd154600ec21d800500920a7402783a71e9a056a024c13701022a8c2a88acd07fa10ec0fd81fd02de150c8de403b809202f409b842702ae09940148ac1154600ec56b8327012605bc0fd8ad9009e429c1374093884e441409b83d11bf2) (ReplayFast.packedGroup 6 0x240148d6d0a7a11cc33c877280170ea401582b1001a035402a80090c22186c050847b01ea00a429b853b00a2018492891a702661014005801301d601d476580d9016200dc64080431579014601582b100a200240148079247601fc005801300ea3f1c067842d1f650036028802900190156028847b0052028c006c2390019014623d802900a2028c031405180a2002430880a108f600a40159069231244641588d530995014600480a1005241a4028841d00aa48041d481fb0c22031430d802903fe043c05740518012186c03c86491111002601580a108f60024100802900da0ac476583a90142002403688e500560ac423d802901b601a402882cf014600a471a83b12361014603680d9014201a455280510012239401582b108f603d4014918f19a2462421b8e3501021914047406980a20284004806d11ca11ec10080f503f6093c33890fb02f60a840ab405180da036406d80a10012239401582b108f6080407a802900d209840fd8cad00a23f22034c47b005200ac03682b10142002447282011c6a46c411880ff00d101b6004806d2312472c2fb828080db00a4050800901ae107432a83250c6202b4018406981ea023c727879300e50026050847b001200ac03482b101460294036808d015b248c0ab40a581420102034c02904c500261d480a108f600a4131814b01aa028c25b80a50a764414056918324a200240d280692402107435681cf0396055c1879136815b0ea4014814b04c611ec05184c10f0902960a582631ada12f2050c47b002e01361d48029059e09440514023838a008a012c025009902660cd80dc811b00a4253408b868e061a043c19b0abd01f601080a480bf001402f40798d5203da036c02919cd01ae2ca824a80c300a435f4055818a3ffa026c19b0655011e1d4801d214e0cb430d8383007f1234018402f80421d92016c0210ed1006e0628420802f0ea400a83c901a600a407780210a26006c853823b0e3a05ac016802b017a428404380170fce232c3ea815b01e208fc59180f9025601ac73184c3019d00b61d483c901a600a40778021002a144c853801b005a2c8c07c803f075208ec069802901de008400a8513214e0f2426190f5114242cc015808d019d00b61d480150792034c01480ef004208ec0b58513214e006c098802f171e2ccc04f876d007e04a425d84c5014243d458f8785005a1aa4859806d008500be1d480d3005203bc01080150a26429c00d8793166a03e4017803f8052050c788402f8476008428990a70052130c87a88a121660a74067401b8792200200bc6710f620c5c04c4015875204c4017819b002e00ac15889c5028209bc00a4017805e066c1378e39005e066c0a080030042136400d83c90056011c11d80bd007e005c6d640478282000c01084d9221a143c0158e39079208ec01f80fb1cca005e49a8017011900fe563801715ad00be1d480d3005203ba00dc02907b20ea4069802901de09bc0358131005200bc71c801b029500be0158141002a0ac40108003063a08ec0178017017a00ac03583c90052025c067402f847602f4010806b00520a24067401785fe1e4c56c8b0b01c6456c11f80d1114a056a00ac02b00420f24014823b017a3a7405c8096802303648af4005862a030405f800f0752008400a82fb002e001405e82f1005243dc0d780c1046e32fc0dc837f0e22058c0b88629002218dc3b58081007e00bc092829d00fa18fc1c98d7309424942017c3a9035e0154671848b24a1005611b80150006011c010874d23c200ba00ac005008e1bd401083c908da018407080150239011e00780210eca030400191e1063a011c09081d30dce3c4a023c3a9000a00843b2876b0bde0bc40148078802f001401080470371001601080b30ed20abc007808b004202b4059872f070e06e400180cb08660ea4056802101160bec06083c90d46005c37c82590456001402640ad8752008405987690ed6022c17d80c1079203b46a982c305461f0c86c8cc1039a097c93480bb07520414056802105f604e41e4800f0006412406480b5010103261e48004816b19b40b086f9011e12c473540b38c52022e1e480b30c4a02d41008d530182413c0108615001e000c1dd831d02423c4c0e9808a816b02d406080bf801e042205ac0b30042047430a800f00f102ce0108769001e4784018404d809a399a056c3c921ee037a054c25903220702053c493058e11c46bc40a5808a1daa051c0210a25027e59980f915ad025e563808d815a2be2043c289015a03a2041c00f07290116007830d0042011203cc407007501de0008158807300e490a809e80a701dc00c87470e5e014c0d7819b07b211b4043805b07ba020c24984950b961a946b7846d035e06ac03c92510371021e00c80530e8e066c3a28fcc80f3429c3d880e502ad016639781350249014e03b8019214e06ac3a3873f0e8a1cbc17b82fd00f208dc0ea83c9037201641048087134a40fc04680ef018a014a046c1530982016c19c4087846e0dfc0dc83c903aa429c0d580870119014e55580531669023602d845f134a031481f8ff51b261c3a043c153134a40fc7fa83eb1be2045408d8f33112e3b6a02cc0590f1e2c743e18c2080b3016461f40798032429c39140778032429c397871d214e0bac1328dfb05ee0bf458640598f86308a00cc0590032))) (q (q (ReplayFast.packedGroup 6 0xe1c0068009002a48f40ab4015800200340048095002a2c5c17c8343024a003c001801702a216dc5674017800200240068015000e0204092859b16ce2c041608ace80130004004801516f200341c390a9163e2b5c00b836904d209b458484ab0b062cca00bc00900362dba00ac015002e45aa00dc00d0012004c00c836704d1005e006800906d209a400c8095002d006600080070102049456b82c11611005e00685d70da60da4136800701020ff42a48021001e000c08484df0ae21be468f8d1b02ea0acc06d8ac2802b00340048acd16de02540078b150a62000a009c001000e02040928abb08ba056a006c001024a1e5c1d4800100122e3c0068b7b070e0bc4697800f166a000c1b782f3129e2af456c875b200a20bc009833d07160a0c8ba86ef0521004e00083a9070e34bc00780210212000c07e82f3000e049415682cd0e16024c30e8d7700e20c6c12085b6801b0034004800701022e3c01080c1001e2cd4001810915b2137c07e8d1f0245002e1d4836708da066c0668859010e16ac02e8bfc801300043fb40078002001c1c3800900160f5414582108017000400b800b002a003c004801306a2001c1c3807b070a055c1708372802f000400a80172312167c2d488fc802f00040098015002e002c0038387001e00241a88300802f00540048013042a462400b84d2802b002400a8001228a00ea00ac3a90002002c0048007070e005400c848d070a01ea00cc007070e002400580c7002b488400d80188027002c0048007070e004c8e28015003a0066156800100310076063801b8002022430f82cd003335f4133813a802b000400991c5002a00c40dd8088802b004c8e28019002a00c200cc0c11a91005600083bf20fe042a009c001001600240038387024a003c0ad82490026005400b805b0002001c0058009070e0ab4180401780020494003800b001e056c1248009070e022439583750e3a06fc14340158002001c1c3800900160494007815b0492004c00a8089018d0056000800f00120a041df80c680270004032911920be460c10a891704ce352c061400b8002001c1c382170016005400080130016085c0048007024a0064060800f0006005c01a8797157a2dec0458b34802f0064007800b00620ea400780030016030410b80070c3e0b3400d81c3037a060c1f087890e16005a00dc61f0ca201e41db401387520004009801d001607c2009c01d0016004c0038387008a0a0401780790bda16cc200809d00350076009800b0032011401640198002001c1c3821706e5004e0008217000e0e1c1b980130e16085c00380c1001e01ac37a80170005004e000800b042e002400381250026022406080450f2e2cd404182f31f35005e0008387024a1e5c148833d106e2cd200ac29f06e5004e000800b042e001c1c3807d06e50036000884280170ea417d80098002001c092879d0002001c0108387024a0dcc10b815b049200241c28056800f002c85383a90002000c0058013001a04940608383168a2cec17d800107520ae40038319091a12ca006c0010016004c0608b450706003400083a902ce001c01f40138002429c001801309d20f2411b81d506f6001409283091e9a006400a8167002e0d5c13887c322f2088c01c81b6802b00041d48125000a000c2748019046e1c2c84881d5018a0ae400380150f1e014c12c848715b2358c82d837901f602ac29e40198752000417d82b9000e014c7d6401780321c9a00ac3a900020f44002800700a608f2009c001000a3d340ad8309214e049456b8b6f18922c24054804b0851004600082048017004c0058001075204940ea8011022e0bec0b380030f1e2b6459a829b16f50046000800500b608dc0088015077a352406340158002049415c800500b607543c7832715b22cd407c8f2c802308dc2f1800109b2001402d8125046e1c2c1e481d5006202643c7805315b22cd45bd8abd06ee03e4008400b875200141e48abb03aa2e3c5998ad7013e2dbc005857505f60ccc0b38b7880170ea400283c9157608dc38581d5171e154c56b837711662c7c848867316de15d432b83330fd21f9c5bc87b5206e002c001802507b1004e0098b450516012459d40138002004c0018b23158e0a6c6ce8b3d161e42a402c4013822e004c000800f168a066c0064013801e2d141938015070a004a00ac3a90002049415c871d000e3eb402c8207062d004e0008125168a0ae459d8af9017a025c33a8ea3077e3a82006cb3d02fe0162005c001069e074c27b84b480130004092815b15ae2c246918b6e80030074005800d0012000404684ec801b0ea4005800d001203d40a08003002a4434009850f244e08dc3bb80472122114c02f86f91dea39947768f23053a0a24107893a802b0ea4005800d000605040149227046e011c848802704de017c08486f902f21aa40484013801200a40118066800300a400083d904de00a400083d900060504023802b02121be41588f1a8003003400583c900022dec55a8047009d00360ea800b82ae005c00a804c80130ea41328157002a00a400b82cf240e08a432386531112028a000c0a10082015400486110c36028400680d50002002c20080ac80170ea4014831f0c7a01da000c3a9001a035402a80090016004c31e8079000214f425c82808027002c0068061075200ac15880d500aa) (ReplayFast.packedGroup 4 0x2b1c000800902fe2cf48548b0f000e0204092845d1b3a2b8405b8b22801b00240bf8b3d21522c3c1708ac707063674591400580120014060800f1646000c0068017168e0054563857321461f943f68845167600042b9812f000e02042a781250c7e002416088bb1c3e2be42348085007a1f2459e4017875200340028009000e0204019859b057610ec59d8af90e2e05dc563401580020014004801515f2003c00180c1000e02040928ac706460eaa00ac0010752001c0408125000a00245a3863f155a0034007800300420e1412582cd03ae2cec30f8015010a005c2a281ed06be2c3c00d8b3d035e0bc40358093014e031a00dc76d0aa204b43bc84e2802f094c00640158002003c001800500122cec2b8800701020ff41be8355024a18fc3b68551025a008470f91471096119c23487e1167a04fc03580d106210036002800915c2003455680010012001c040812508ba2cea006c001001e03040028009000e04940838109001a19b4037916d0bae099c140874d0439003600080c1001e001c0848009000a041c0068081024a2b84321800300423bec79782670106137c125809b16790036000800f018200140108009000e04941208d7d070a0b3459d861f001a034c1708103020e0424038400d8002001c040812500122b8422e8aac8013)) (q (ReplayFast.packedGroup 2 0x1456b8b1f0032004c2ba839906b209540ed8c09123a0b245994003879207540088abd16422b6400581e10006429c59a400b89d2001c0408abd16422b642a882fd08c90026000800500122d1402c80010752002400380cd02fe2cf40068003001611b40ab801f22da1814194400d801a002459d8009155a) (q (ReplayFast.packedGroup 1 0x1400180070f860062003c0010012000c0ea80070102049400582c100221f0c585400b800200240ea81ea800700240018001001208dc38583c9000e) (ReplayFast.packedGroup 0 0x20014001800903aa04943c78b70800b00145b780038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30329 : (runProg 6 (evenMask 217) (s30329,get4 s30329 0) p30329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h64 h72 h76 h79 h80 h84 h98 h103 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1144,Z4503,Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z5451,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6908,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,Z4694,Z1310,Z1310⟩,⟨Z2159,Z5743,Z2159,Z2159⟩,⟨(R u127 Z2822 127),Z7105,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z525,(R (R Z4026 u8 8) u72 72),Z525,Z525⟩,⟨(R Z1435 u20 20),(R (R Z4819 u8 8) u72 72),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2273,Z6182,Z2273,Z2273⟩,⟨Z2994,Z7344,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z924 84),Z4328,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),(R (R Z4891 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2449 64),Z6579,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u127 Z3254 127),(R (R Z7643 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,Z4544,Z1172,Z1172⟩,⟨(R Z1975 u98 98),Z5528,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u84 Z2670 84),Z6975,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1351,Z4724,Z1351,Z1351⟩,⟨Z2192,Z5812,Z2192,Z2192⟩,⟨(R u64 Z2857 64),Z7152,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4123 u79 79),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1473 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z6270,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3035,Z7365,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1016 84),Z4371,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5130 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6722,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3284 64),(R (R Z7694 u34 34) u98 98),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,(R Z4591 u103 103),Z1201,Z1201⟩,⟨Z2033,Z5605,Z2033,Z2033⟩,⟨Z2749,Z7003,Z2749,Z2749⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z3978 u8 8) u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1383,(R (R (R Z4770 u8 8) u72 72) u79 79),Z1383,Z1383⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨(R Z2891 u128 128),Z7240,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4174,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4854 u8 8) u72 72),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2330 45),Z6426,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3068,Z7494,Z3068,Z3068⟩⟩,⟨⟨(R u84 Z1033 84),Z4415,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1823,(R (R Z5250 u79 79) u103 103),Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z6768,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z7741 u34 34) u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1240 84),(R Z4643 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5678,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2778,Z7057,Z2778,Z2778⟩⟩,⟨⟨Z495,(R (R Z4006 u8 8) u72 72),Z495,Z495⟩,⟨Z1407,(R (R Z4802 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2248,Z6102,Z2248,Z2248⟩,⟨Z2975,Z7307,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4223 u79 79) u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z6507,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3099 u128 128),Z7532,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1091,Z4459,Z1091,Z1091⟩,⟨Z1852,(R Z5281 u79 79),Z1852,Z1852⟩,⟨(R u49 Z2586 49),(R (R Z6839 u34 34) u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,(R (R Z7761 u34 34) u98 98),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z4515,Z1148,Z1148⟩,⟨Z1940,(R Z5465 u103 103),Z1940,Z1940⟩,⟨(R Z2651 u20 20),Z6946,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨Z1322,Z4699,Z1322,Z1322⟩,⟨Z2165,Z5748,Z2165,Z2165⟩,⟨Z2840,Z7115,Z2840,Z2840⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4031 u8 8) u72 72),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u84 Z1444 84),(R (R Z4823 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2280,Z6206,Z2280,Z2280⟩,⟨Z2998,Z7348,Z2998,Z2998⟩⟩,⟨⟨(R Z957 u20 20),(R Z4340 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u64 Z1624 64),(R (R Z4896 u8 8) u72 72),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2470 80),Z6606,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7647 u34 34) u98 98),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,Z4555,Z1181,Z1181⟩,⟨Z1987,Z5540,Z1987,Z1987⟩,⟨(R u84 Z2674 84),Z6980,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3866,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1356,(R (R Z4755 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2209,Z5863,Z2209,Z2209⟩,⟨Z2867,Z7177,Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4138,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1479 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u127 Z3043 127),Z7371,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u84 Z1021 84),Z4383,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1782,Z5150,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6732,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,Z7706,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1216,Z4607,Z1216,Z1216⟩,⟨Z2041,Z5623,Z2041,Z2041⟩,⟨Z2763,Z7016,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z3983 u8 8) u72 72) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R (R Z4774 u8 8) u72 72) u79 79),Z1390,Z1390⟩,⟨Z2230,Z6038,Z2230,Z2230⟩,⟨(R u113 Z2928 113),(R (R Z7248 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z741,(R Z4194 u79 79),Z741,Z741⟩,⟨(R u29 Z1504 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R (R Z6454 u34 34) u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3072,(R (R Z7502 u34 34) u98 98),Z3072,Z3072⟩⟩,⟨⟨(R u84 Z1037 84),Z4430,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1827,(R Z5256 u79 79),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6772,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R (R Z7745 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3718,Z139,Z139⟩,⟨Z1254,Z4659,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z5695,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z7062,Z2782,Z2782⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4011 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1411,(R (R Z4806 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u12 Z2252 12),Z6118,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2982,Z7311,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4231 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,Z6526,Z2382,Z2382⟩,⟨(R Z3103 u128 128),Z7571,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1111,Z4472,Z1111,Z1111⟩,⟨Z1862,(R Z5298 u79 79),Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R (R Z6843 u34 34) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3464,Z7776,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z4531,Z1155,Z1155⟩,⟨Z1953,Z5474,Z1953,Z1953⟩,⟨(R u84 Z2661 84),Z6953,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z281,Z3797,Z281,Z281⟩,⟨Z1333,Z4710,Z1333,Z1333⟩,⟨Z2181,Z5772,Z2181,Z2181⟩,⟨Z2847,Z7126,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4035 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1452,(R (R Z4828 u8 8) u72 72),Z1452,Z1452⟩,⟨(R Z2291 u76 76),Z6246,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3026 127),(R (R Z7354 u34 34) u98 98),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u84 Z967 84),Z4354,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1644 80),(R Z5061 u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2479 80),Z6658,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 Z3276 64),Z7673,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,Z4563,Z1193,Z1193⟩,⟨Z1999,Z5555,Z1999,Z1999⟩,⟨(R u113 Z2713 113),Z6986,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3875,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1360,(R (R Z4759 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2213,Z5907,Z2213,Z2213⟩,⟨Z2873,Z7203,Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4147,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6374,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3053 64),Z7379,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z1025 84),Z4388,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z6746,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,Z7724,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4615,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2053 u8 8),Z5650,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2770,Z7042,Z2770,Z2770⟩⟩,⟨⟨Z459,(R (R Z3994 u8 8) u72 72),Z459,Z459⟩,⟨Z1395,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1395,Z1395⟩,⟨Z2238,Z6058,Z2238,Z2238⟩,⟨(R Z2942 u125 125),(R (R Z7252 u34 34) u98 98),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4203 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6470,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3082,(R (R Z7512 u34 34) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1041 84),Z4436,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1837,(R Z5268 u79 79),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z6819 u34 34) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,(R (R Z7750 u34 34) u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3733,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1281 93),Z4667,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z5717 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2786,Z7082,Z2786,Z2786⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4015 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1417,(R (R Z4810 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u12 Z2257 12),Z6134,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2986,Z7332,Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4240 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R (R Z6546 u34 34) u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3169 64),(R (R Z7592 u34 34) u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1120,Z4487,Z1120,Z1120⟩,⟨(R Z1866 u98 98),(R Z5307 u79 79),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2604 113),Z6866,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,Z7785,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z4539,Z1167,Z1167⟩,⟨(R Z1971 u98 98),Z5503,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2665,Z6966,Z2665,Z2665⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨Z1343,Z4715,Z1343,Z1343⟩,⟨(R Z2186 u98 98),Z5786,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2852,(R (R Z7131 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4040 u8 8) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1468 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6262,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3031 127),(R (R Z7360 u34 34) u98 98),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u84 Z971 84),Z4359,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5119 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2500 49),Z6694,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3280 64),(R (R Z7689 u34 34) u98 98),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,Z4576,Z1197,Z1197⟩,⟨Z2003,Z5584,Z2003,Z2003⟩,⟨(R u113 Z2726 113),(R (R Z6995 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3881,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1370,(R (R Z4764 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2218,Z5986,Z2218,Z2218⟩,⟨Z2885,Z7224,Z2885,Z2885⟩⟩,⟨⟨(R Z693 u16 16),Z4162,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R (R Z6410 u34 34) u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3059 64),Z7489,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z1029 84),Z4407,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1814 u103 103),(R Z5233 u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),(R (R Z6754 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,(R (R Z7736 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1232 84),(R Z4632 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2070,Z5660,Z2070,Z2070⟩,⟨Z2774,Z7051,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4000 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1403,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1403,Z1403⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z2962,Z7269,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4211 u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),Z6498,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3092,(R (R Z7523 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1076 93),Z4454,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u34 34),(R Z5273 u79 79),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2576 49),(R (R Z6829 u34 34) u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R (R Z7756 u34 34) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),Z4679,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R Z5728 u103 103),Z2133,Z2133⟩,⟨(R u127 Z2815 127),Z7089,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1425 12),(R (R Z4815 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2262 12),Z6154,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2990,Z7337,Z2990,Z2990⟩⟩,⟨⟨(R Z907 u20 20),(R Z4248 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z4886 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6562 u34 34) u98 98),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7635,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z1138,Z4495,Z1138,Z1138⟩,⟨(R Z1870 u98 98),Z5433,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2614 113),Z6894,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,Z7830,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3527,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1145,Z4506,Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z5460,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2645,Z6919,Z2645,Z2645⟩⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨Z1316,Z4695,Z1316,Z1316⟩,⟨(R Z2160 u34 34),Z5744,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u127 Z2828 127),Z7107,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z531,(R (R Z4027 u8 8) u72 72),Z531,Z531⟩,⟨Z1440,(R (R Z4820 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2274,Z6190,Z2274,Z2274⟩,⟨Z2995,Z7345,Z2995,Z2995⟩⟩,⟨⟨Z927,Z4332,Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z4892 u8 8) u72 72),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u64 Z2452 64),Z6586,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u127 Z3255 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1173,Z4546,Z1173,Z1173⟩,⟨(R Z1976 u98 98),Z5530,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2671,Z6976,Z2671,Z2671⟩⟩,⟨⟨(R Z296 u72 72),Z3857,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1353,(R (R (R Z4751 u8 8) u72 72) u79 79),Z1353,Z1353⟩,⟨Z2197,Z5814,Z2197,Z2197⟩,⟨(R u64 Z2858 64),Z7154,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4130,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),Z6278,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u127 Z3037 127),Z7367,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u84 Z1017 84),Z4379,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5135,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6724,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R Z3286 u63 63) 64),(R (R Z7695 u34 34) u98 98),(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z4595,Z1203,Z1203⟩,⟨Z2035,Z5606,Z2035,Z2035⟩,⟨Z2750,Z7004,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3979 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R (R Z4771 u8 8) u72 72) u79 79),Z1384,Z1384⟩,⟨Z2224,Z6022,Z2224,Z2224⟩,⟨(R Z2892 u128 128),Z7241,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4175,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6434,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3069 64),Z7495,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4416,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1824,(R Z5253 u79 79),Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R (R Z6769 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R (R Z7742 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,(R Z4644 u103 103),Z1242,Z1242⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5681 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2779,(R (R Z7058 u34 34) u98 98),Z2779,Z2779⟩⟩,⟨⟨Z502,(R (R Z4007 u8 8) u72 72),Z502,Z502⟩,⟨Z1408,(R (R Z4803 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u12 Z2249 12),Z6106,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2976,Z7308,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4224 u79 79) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6510,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3100 u128 128),Z7533,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1095,Z4462,Z1095,Z1095⟩,⟨Z1853,(R Z5282 u79 79),Z1853,Z1853⟩,⟨(R u49 Z2587 49),(R (R Z6840 u34 34) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,Z7769,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1149,Z4519,Z1149,Z1149⟩,⟨(R Z1945 u34 34),Z5467,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2653 u20 20),Z6948,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z264,Z3793,Z264,Z264⟩,⟨Z1327,Z4700,Z1327,Z1327⟩,⟨Z2172,Z5750,Z2172,Z2172⟩,⟨(R u64 Z2842 64),Z7121,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4032 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1446,(R (R Z4824 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2282,Z6218,Z2282,Z2282⟩,⟨Z2999,Z7350,Z2999,Z2999⟩⟩,⟨⟨(R Z959 u20 20),Z4347,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z4898 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2472,Z6614,Z2472,Z2472⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7655,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1184,Z4556,Z1184,Z1184⟩,⟨Z1990,Z5545,Z1990,Z1990⟩,⟨Z2675,(R (R Z6982 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1357,(R (R Z4756 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨Z2869,Z7180,Z2869,Z2869⟩⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,⟨(R u29 Z1483 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6358,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3044 127),Z7374,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u84 Z1022 84),Z4384,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1783,Z5175,Z1783,Z1783⟩,⟨(R u113 Z2512 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,Z7709,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3679,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4608,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2042,(R Z5625 u103 103),Z2042,Z2042⟩,⟨Z2764,Z7022,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3990 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R (R Z4775 u8 8) u72 72) u79 79),Z1392,Z1392⟩,⟨Z2235,Z6046,Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R (R Z7249 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4196 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6458,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3076,Z7503,Z3076,Z3076⟩⟩,⟨⟨(R u84 Z1038 84),Z4431,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1828,(R Z5264 u79 79),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6773,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,(R (R Z7746 u34 34) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R u29 Z1255 29),Z4662,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),Z5702,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2783,Z7063,Z2783,Z2783⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4012 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1413,(R (R Z4807 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2253,Z6122,Z2253,Z2253⟩,⟨Z2983,(R (R Z7322 u34 34) u98 98),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4232 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1552,Z1552⟩,⟨(R u45 Z2383 45),(R (R Z6534 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3104 u128 128),(R (R Z7588 u34 34) u98 98),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1114,Z4476,Z1114,Z1114⟩,⟨Z1863,(R Z5299 u79 79),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R (R Z6845 u34 34) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,Z7777,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z4534,Z1158,Z1158⟩,⟨Z1954,Z5490,Z1954,Z1954⟩,⟨Z2662,Z6956,Z2662,Z2662⟩⟩,⟨⟨Z282,Z3799,Z282,Z282⟩,⟨Z1335,Z4711,Z1335,Z1335⟩,⟨(R Z2183 u98 98),Z5775,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2849 64),(R (R Z7128 u34 34) u98 98),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4036 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u84 Z1454 84),(R (R Z4829 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2292 u76 76),Z6250,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3028,(R (R Z7355 u34 34) u98 98),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z968 84),Z4355,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1646 80),(R (R Z5065 u79 79) u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2482 u128 128),Z6662,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 Z3277 64),Z7674,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,Z4567,Z1194,Z1194⟩,⟨Z2000,Z5557,Z2000,Z2000⟩,⟨(R u113 Z2714 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3876,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1362,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1362,Z1362⟩,⟨Z2214,Z5958,Z2214,Z2214⟩,⟨Z2876,(R (R Z7205 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4151,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3055,Z7380,Z3055,Z3055⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4392 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1811,(R Z5212 u79 79),Z1811,Z1811⟩,⟨(R u113 Z2516 113),Z6748,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,(R (R Z7733 u34 34) u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1228 84),Z4616,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2055 u8 8),Z5656,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2771,Z7046,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z3995 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1396,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1396,Z1396⟩,⟨Z2239,(R (R Z6062 u34 34) u98 98),Z2239,Z2239⟩,⟨Z2946,(R (R Z7254 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z750,(R Z4204 u79 79),Z750,Z750⟩,⟨(R u29 Z1509 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6478,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3086,Z7513,Z3086,Z3086⟩⟩,⟨⟨Z1042,(R Z4439 u103 103),Z1042,Z1042⟩,⟨Z1838,(R (R Z5269 u79 79) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6822,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,(R (R Z7751 u34 34) u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3735,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1286 93),Z4668,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5721,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z7084,Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z4016 u8 8) u72 72),Z512,Z512⟩,⟨(R u12 Z1419 12),(R (R Z4811 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2258 12),Z6138,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2987,(R (R Z7333 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨Z883,(R Z4243 u79 79),Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R (R Z6550 u34 34) u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,Z7598,Z3183,Z3183⟩⟩,⟨⟨Z1125,Z4490,Z1125,Z1125⟩,⟨(R Z1867 u98 98),(R Z5308 u79 79),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2605 113),Z6885,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,Z7805,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1169,Z4540,Z1169,Z1169⟩,⟨(R Z1972 u98 98),Z5504,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u84 Z2667 84),Z6971,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1346,Z4716,Z1346,Z1346⟩,⟨(R Z2187 u98 98),(R Z5794 u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2853,(R (R Z7132 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4042 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1469 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z6265,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 Z3032 127),Z7362,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u84 Z972 84),Z4360,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),Z6713,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3281 64),(R (R Z7690 u34 34) u98 98),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1198,Z4579,Z1198,Z1198⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨(R Z2731 u125 125),(R (R Z6996 u34 34) u98 98),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3887,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1374,(R (R Z4765 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2219,(R (R Z5990 u34 34) u98 98),Z2219,Z2219⟩,⟨(R Z2887 u128 128),Z7227,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4163,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3063 64),Z7490,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z1030 84),Z4408,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1815,(R Z5237 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2521 113),Z6756,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,(R (R Z7737 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1234 84),(R Z4635 u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2073,Z5661,Z2073,Z2073⟩,⟨Z2775,Z7054,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4002 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1404,(R (R Z4799 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z2965,Z7275,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4215 u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1529 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6499,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3093,(R (R Z7524 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1077 93),Z4455,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,(R Z5275 u79 79),Z1849,Z1849⟩,⟨(R u49 Z2577 49),Z6830,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R (R Z7757 u34 34) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),Z4680,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,(R Z5729 u103 103),Z2136,Z2136⟩,⟨Z2817,Z7096,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4022 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1426,(R (R Z4816 u8 8) u72 72),Z1426,Z1426⟩,⟨Z2269,Z6158,Z2269,Z2269⟩,⟨Z2991,Z7338,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z920 84),Z4314,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6570,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7636,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z1140,Z4498,Z1140,Z1140⟩,⟨Z1871,Z5434,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6896,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,Z7833,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1146,Z4507,Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z5461,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2649,Z6920,Z2649,Z2649⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1317,Z4696,Z1317,Z1317⟩,⟨(R Z2161 u34 34),Z5745,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u127 Z2831 127),(R (R Z7108 u34 34) u98 98),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4028 u8 8) u72 72),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u84 Z1441 84),(R (R Z4821 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2276,(R (R Z6194 u34 34) u98 98),Z2276,Z2276⟩,⟨Z2996,Z7346,Z2996,Z2996⟩⟩,⟨⟨Z934,Z4336,Z934,Z934⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z4894 u8 8) u72 72),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2457 u16 16),Z6590,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7645 u34 34) u98 98),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1175,Z4547,Z1175,Z1175⟩,⟨Z1983,Z5538,Z1983,Z1983⟩,⟨(R u84 Z2672 84),Z6977,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3860,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1354,(R (R Z4753 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2198,(R Z5821 u103 103),Z2198,Z2198⟩,⟨Z2859,Z7160,Z2859,Z2859⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4134,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),Z6282,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3038 127),Z7368,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u84 Z1018 84),Z4381,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,Z5144,Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6726,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7698,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1205,Z4599,Z1205,Z1205⟩,⟨Z2036,Z5610,Z2036,Z2036⟩,⟨Z2754,Z7009,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3980 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R (R Z4772 u8 8) u72 72) u79 79),Z1385,Z1385⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z7243,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4179,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),(R (R Z4856 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6438,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3070 64),Z7497,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z1035 84),Z4422,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1825,(R Z5254 u79 79),Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z6770,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,(R (R Z7743 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1245 84),Z4651,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2082 u72 72),Z5693,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2780,Z7059,Z2780,Z2780⟩⟩,⟨⟨Z504,(R (R Z4008 u8 8) u72 72),Z504,Z504⟩,⟨Z1409,(R (R Z4804 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2250,Z6107,Z2250,Z2250⟩,⟨Z2978,Z7309,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4227 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6518,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3101 u128 128),Z7535,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1107,Z4464,Z1107,Z1107⟩,⟨Z1854,(R Z5283 u79 79),Z1854,Z1854⟩,⟨(R u49 Z2588 49),(R (R Z6841 u34 34) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,Z7770,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,(R Z4523 u103 103),Z1151,Z1151⟩,⟨(R Z1946 u34 34),Z5469,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2654 u20 20),(R (R Z6949 u34 34) u98 98),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨Z1328,Z4702,Z1328,Z1328⟩,⟨Z2174,(R Z5764 u103 103),Z2174,Z2174⟩,⟨(R u64 Z2845 64),Z7122,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4033 u8 8) u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u84 Z1448 84),(R (R Z4826 u8 8) u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2285,Z6238,Z2285,Z2285⟩,⟨Z3009,Z7351,Z3009,Z3009⟩⟩,⟨⟨(R Z960 u20 20),Z4350,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1638 80),(R (R Z4899 u8 8) u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2474 80),Z6622,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7668,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1186,(R Z4558 u103 103),Z1186,Z1186⟩,⟨Z1996,Z5547,Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z6983,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,Z3873,Z320,Z320⟩,⟨Z1358,(R (R Z4757 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2211,Z5866,Z2211,Z2211⟩,⟨Z2870,Z7181,Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3049,Z7377,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1023 84),Z4386,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1788,Z5176,Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z6739,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z7712,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4611,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2044,Z5647,Z2044,Z2044⟩,⟨Z2768,Z7037,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3991 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R (R (R Z4776 u8 8) u72 72) u79 79) u103 103),Z1393,Z1393⟩,⟨Z2236,Z6050,Z2236,Z2236⟩,⟨(R u113 Z2934 113),(R (R Z7250 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4199 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6462,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,Z7505,Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1039 84),Z4432,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1835,(R Z5265 u79 79),Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R (R Z6808 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3384,(R (R Z7748 u34 34) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3721,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u29 Z1260 29),Z4663,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),Z5703,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2784,Z7065,Z2784,Z2784⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4013 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1414,(R (R Z4808 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2254,Z6126,Z2254,Z2254⟩,⟨Z2984,Z7323,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4235 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2384 45),(R (R Z6538 u34 34) u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7589 u34 34) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1117,Z4479,Z1117,Z1117⟩,⟨Z1864,(R Z5300 u79 79),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R (R Z6846 u34 34) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,Z7778,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z4535,Z1160,Z1160⟩,⟨Z1960,Z5491,Z1960,Z1960⟩,⟨(R u84 Z2663 84),Z6962,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨Z1336,Z4712,Z1336,Z1336⟩,⟨(R Z2184 u98 98),Z5777,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2850,(R (R Z7129 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4038 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u84 Z1457 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2293 u76 76),(R (R Z6254 u34 34) u98 98),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3029,(R (R Z7356 u34 34) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z969 84),Z4356,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1649 80),Z5092,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2490 49),Z6666,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3278 64),Z7678,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,Z4574,Z1195,Z1195⟩,⟨Z2001,(R Z5560 u103 103),Z2001,Z2001⟩,⟨(R u113 Z2719 113),(R (R Z6993 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z326,Z3878,Z326,Z326⟩,⟨Z1368,(R (R Z4761 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2215,Z5966,Z2215,Z2215⟩,⟨Z2878,Z7206,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4155,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6402,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3057 64),Z7383,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z1027 84),Z4395,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1812 u103 103),(R Z5225 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),Z6752,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R (R Z7734 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,(R Z4623 u103 103),Z1229,Z1229⟩,⟨Z2067,Z5657,Z2067,Z2067⟩,⟨Z2772,Z7047,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z3996 u8 8) u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1400,(R (R (R Z4780 u8 8) u72 72) u79 79),Z1400,Z1400⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨Z2958,(R (R Z7255 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z819 80),(R Z4206 u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1510 29),(R (R Z4865 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z6486,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3087,Z7516,Z3087,Z3087⟩⟩,⟨⟨(R u29 Z1044 29),Z4442,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1839 u34 34),(R Z5270 u79 79),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2574 u98 98),Z6824,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3434,(R (R Z7752 u34 34) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3737,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),Z4675,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5722,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,(R (R Z7085 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1420,(R (R Z4813 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u12 Z2260 12),Z6142,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2988,Z7334,Z2988,Z2988⟩⟩,⟨⟨(R Z905 u20 20),(R Z4244 u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2397 45),(R (R Z6554 u34 34) u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3202,Z7614,Z3202,Z3202⟩⟩,⟨⟨Z1131,Z4491,Z1131,Z1131⟩,⟨(R Z1868 u98 98),(R Z5310 u79 79),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2612 113),Z6887,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3493,Z7820,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1170,Z4542,Z1170,Z1170⟩,⟨(R Z1973 u98 98),Z5521,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2668,(R (R Z6972 u34 34) u98 98),Z2668,Z2668⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1347,Z4722,Z1347,Z1347⟩,⟨(R Z2188 u98 98),Z5798,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 Z2855 64),Z7137,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4043 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1470 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z6266,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3033,Z7363,Z3033,Z3033⟩⟩,⟨⟨Z979,Z4362,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5124,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6715,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3282 64),(R (R Z7691 u34 34) u98 98),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1199,Z4580,Z1199,Z1199⟩,⟨Z2031,Z5595,Z2031,Z2031⟩,⟨Z2734,(R (R Z6999 u34 34) u98 98),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3889,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1380,(R (R Z4766 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2220,Z5994,Z2220,Z2220⟩,⟨(R Z2888 u128 128),Z7231,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4167,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6418,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u64 Z3064 64),(R (R Z7491 u34 34) u98 98),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u84 Z1031 84),Z4411,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1817 u103 103),(R Z5247 u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,Z6757,Z2522,Z2522⟩,⟨Z3351,(R (R Z7738 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,(R Z4639 u103 103),Z1236,Z1236⟩,⟨(R (R Z2078 u72 72) u103 103),Z5674,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2776,Z7055,Z2776,Z2776⟩⟩,⟨⟨Z478,(R (R Z4003 u8 8) u72 72),Z478,Z478⟩,⟨Z1405,(R (R Z4800 u8 8) u72 72),Z1405,Z1405⟩,⟨Z2245,Z6086,Z2245,Z2245⟩,⟨Z2970,Z7280,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4216 u79 79),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1530 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z6502,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3094,(R (R Z7525 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1082 93),Z4456,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,(R (R Z5277 u79 79) u103 103),Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6831,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R (R Z7759 u34 34) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,Z4683,Z1304,Z1304⟩,⟨(R Z2157 u34 34),Z5734,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u127 Z2818 127),Z7100,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4023 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1429 12),(R (R Z4817 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2270,Z6162,Z2270,Z2270⟩,⟨Z2992,Z7339,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z921 84),Z4316,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6574,Z2435,Z2435⟩,⟨(R (R Z3208 u125 125) u128 128),Z7637,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z1142,Z4499,Z1142,Z1142⟩,⟨(R u45 Z1873 45),Z5439,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6905,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,Z7840,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1147,Z4508,Z1147,Z1147⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R Z2650 u20 20),Z6929,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z255,Z3763,Z255,Z255⟩,⟨Z1321,Z4698,Z1321,Z1321⟩,⟨(R Z2162 u34 34),Z5747,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2836 u103 103),Z7111,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4030 u8 8) u72 72),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1443,(R (R Z4822 u8 8) u72 72),Z1443,Z1443⟩,⟨Z2279,Z6198,Z2279,Z2279⟩,⟨Z2997,Z7347,Z2997,Z2997⟩⟩,⟨⟨Z936,(R Z4338 u103 103),Z936,Z936⟩,⟨Z1606,(R (R Z4895 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u80 Z2468 80),Z6594,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7646 u34 34) u98 98),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z1178,Z4548,Z1178,Z1178⟩,⟨Z1984,Z5539,Z1984,Z1984⟩,⟨(R u84 Z2673 84),Z6979,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨Z1355,(R (R Z4754 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2199,Z5847,Z2199,Z2199⟩,⟨(R u64 Z2860 64),Z7176,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4135,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z6286,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 Z3042 127),Z7370,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u84 Z1019 84),Z4382,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1770,Z5145,Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6729,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7703,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1210,Z4603,Z1210,Z1210⟩,⟨Z2038,Z5621,Z2038,Z2038⟩,⟨Z2762,Z7013,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z3982 u8 8) u72 72) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,(R (R (R Z4773 u8 8) u72 72) u79 79),Z1386,Z1386⟩,⟨Z2229,Z6034,Z2229,Z2229⟩,⟨(R u113 Z2927 113),Z7245,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z722,Z4183,Z722,Z722⟩,⟨(R u29 Z1503 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6442,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3071 64),Z7501,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u84 Z1036 84),Z4423,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1826,(R Z5255 u79 79),Z1826,Z1826⟩,⟨(R u49 Z2531 49),Z6771,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3373,(R (R Z7744 u34 34) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1251 u72 72),Z4655,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨Z2781,Z7061,Z2781,Z2781⟩⟩,⟨⟨Z505,(R (R Z4010 u8 8) u72 72),Z505,Z505⟩,⟨Z1410,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1410,Z1410⟩,⟨(R u12 Z2251 12),Z6114,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,(R (R Z7310 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4228 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z6522,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3102,Z7546,Z3102,Z3102⟩⟩,⟨⟨Z1108,Z4471,Z1108,Z1108⟩,⟨Z1861,(R (R Z5286 u79 79) u103 103),Z1861,Z1861⟩,⟨(R u49 Z2589 49),(R (R Z6842 u34 34) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3463,Z7773,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z4527,Z1154,Z1154⟩,⟨Z1948,Z5471,Z1948,Z1948⟩,⟨Z2659,Z6950,Z2659,Z2659⟩⟩,⟨⟨(R Z270 u8 8),Z3795,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1330,Z4703,Z1330,Z1330⟩,⟨Z2178,(R Z5766 u103 103),Z2178,Z2178⟩,⟨Z2846,Z7125,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4034 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u84 Z1450 84),(R (R Z4827 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2290 u76 76),Z6242,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3020 u63 63),(R (R Z7353 u34 34) u98 98),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z962,Z4351,Z962,Z962⟩,⟨(R u80 Z1640 80),(R (R Z4901 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2476 80),Z6638,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3275 64),Z7669,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,(R Z4559 u103 103),Z1187,Z1187⟩,⟨Z1998,Z5549,Z1998,Z1998⟩,⟨(R u113 Z2708 113),Z6984,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3874,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1359,(R (R Z4758 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2212,Z5869,Z2212,Z2212⟩,⟨Z2872,Z7202,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,Z7378,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1024 84),Z4387,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1789,Z5187,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6742,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,Z7716,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4612,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2047,Z5648,Z2047,Z2047⟩,⟨Z2769,Z7039,Z2769,Z2769⟩⟩,⟨⟨Z455,(R (R Z3992 u8 8) u72 72),Z455,Z455⟩,⟨Z1394,(R (R (R Z4777 u8 8) u72 72) u79 79),Z1394,Z1394⟩,⟨Z2237,Z6054,Z2237,Z2237⟩,⟨(R u113 Z2939 113),(R (R Z7251 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4202 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6466,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3081,Z7509,Z3081,Z3081⟩⟩,⟨⟨(R u84 Z1040 84),Z4435,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1836,(R Z5266 u79 79),Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z6818,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,(R (R Z7749 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3724,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1261 29),Z4666,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),Z5705,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z7066,Z2785,Z2785⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4014 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1416 12),(R (R Z4809 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2255 12),(R (R Z6130 u34 34) u98 98),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2985,Z7325,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4239 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R (R Z6542 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R (R Z7590 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z1119,(R Z4483 u103 103),Z1119,Z1119⟩,⟨(R Z1865 u98 98),(R Z5301 u79 79),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,Z7780,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,Z4538,Z1165,Z1165⟩,⟨Z1966,Z5492,Z1966,Z1966⟩,⟨(R u84 Z2664 84),Z6964,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨Z1337,Z4714,Z1337,Z1337⟩,⟨Z2185,Z5784,Z2185,Z2185⟩,⟨(R u64 Z2851 64),(R (R Z7130 u34 34) u98 98),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4039 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1462 u76 76),(R (R Z4831 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2294 u76 76),Z6258,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 Z3030 127),(R (R Z7357 u34 34) u98 98),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u84 Z970 84),Z4358,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1654 u128 128),Z5117,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2497 49),Z6690,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3279 64),(R (R Z7688 u34 34) u98 98),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1196,Z4575,Z1196,Z1196⟩,⟨Z2002,Z5581,Z2002,Z2002⟩,⟨(R u113 Z2720 113),(R (R Z6994 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3879,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1369,(R (R Z4762 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨Z2882,Z7210,Z2882,Z2882⟩⟩,⟨⟨Z671,(R Z4159 u103 103),Z671,Z671⟩,⟨(R u93 Z1490 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3058 64),Z7384,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u84 Z1028 84),Z4403,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1813 u103 103),(R (R Z5227 u79 79) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),Z6753,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R (R Z7735 u34 34) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,(R Z4627 u103 103),Z1231,Z1231⟩,⟨Z2068,Z5659,Z2068,Z2068⟩,⟨Z2773,Z7050,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z3998 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1401,(R (R (R Z4781 u8 8) u72 72) u79 79),Z1401,Z1401⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨Z2959,Z7262,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4208 u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1527 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R (R Z6494 u34 34) u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3088,(R (R Z7522 u34 34) u98 98),Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1070 93),Z4447,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1842 u34 34),(R Z5271 u79 79),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2575,Z6826,Z2575,Z2575⟩,⟨Z3451,(R (R Z7754 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3738,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z4676,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5723,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2809 u63 63),Z7088,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u12 Z515 12),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1423 12),(R (R Z4814 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u12 Z2261 12),Z6146,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2989,Z7336,Z2989,Z2989⟩⟩,⟨⟨(R Z906 u20 20),(R Z4247 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z4885 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z6558 u34 34) u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7633 u34 34) u98 98),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z1137,Z4492,Z1137,Z1137⟩,⟨Z1869,(R Z5423 u103 103),Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z6892,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,Z7821,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1171,Z4543,Z1171,Z1171⟩,⟨Z1974,Z5527,Z1974,Z1974⟩,⟨(R u84 Z2669 84),Z6973,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z294 u72 72),Z3849,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1349,Z4723,Z1349,Z1349⟩,⟨Z2189,Z5811,Z2189,Z2189⟩,⟨Z2856,Z7138,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4044 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1472 29),(R (R Z4835 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),Z6267,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3034,Z7364,Z3034,Z3034⟩⟩,⟨⟨Z988,Z4364,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5125,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6718,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3283 64),(R (R Z7692 u34 34) u98 98),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨Z1200,Z4583,Z1200,Z1200⟩,⟨Z2032,Z5596,Z2032,Z2032⟩,⟨Z2748,Z7002,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3890,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1381,(R (R (R Z4769 u8 8) u72 72) u79 79),Z1381,Z1381⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R Z2890 u128 128),Z7235,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z696,Z4171,Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨(R u64 Z3065 64),Z7492,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z1032 84),Z4412,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1818,(R Z5249 u79 79),Z1818,Z1818⟩,⟨(R u49 Z2523 49),Z6767,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R (R Z7739 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1238 84),(R Z4640 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5676,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2777,Z7056,Z2777,Z2777⟩⟩,⟨⟨Z491,(R (R Z4004 u8 8) u72 72),Z491,Z491⟩,⟨Z1406,(R (R Z4801 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u12 Z2246 12),Z6094,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2973,Z7284,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4219 u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1531 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z6506,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3098,(R (R Z7526 u34 34) u98 98),Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1083 93),Z4458,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R Z5279 u79 79),Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z6832,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R (R Z7760 u34 34) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨(R Z2158 u34 34),Z5739,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2820,Z7104,Z2820,Z2820⟩⟩,⟨⟨Z524,(R (R Z4024 u8 8) u72 72),Z524,Z524⟩,⟨(R u12 Z1432 12),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2271,Z6170,Z2271,Z2271⟩,⟨Z2993,(R (R Z7343 u34 34) u98 98),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z922 84),Z4318,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z4890 u8 8) u72 72),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u64 Z2441 64),Z6578,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R Z3209 u125 125),Z7638,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z1143,Z4500,Z1143,Z1143⟩,⟨(R u45 Z1885 45),Z5441,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2617 113),(R (R Z6907 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30329 ok30329)
