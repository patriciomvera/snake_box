import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28589 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3473695) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1269787) (lf 8264925063722461151272) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 8707529810309797806088) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 7969741127546529169444) (lf 1810635) (lf 1810635))) (node (node (lf 92918464454789) (lf 3490133) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059360903) (lf 112161863598126) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 8781713103371979554824) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 8560172056890246201400) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 7084333429808762830864) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421238057828838834188) (lf 138552827412566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980293) (lf 738668407435853838) (lf 13758980293) (lf 13758980293)) (lf 68726792233005)) (node (node (lf 7822230218758660702340) (lf 94568469331996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 13154607172) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 135250937036836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852565098911132447113276))) (node (node (node (lf 2483200005) (lf 3457325) (lf 2483200005) (lf 2483200005)) (node (lf 990878240020267148) (lf 7896161319033439420456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 129751499767816) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 8560262117887677497380) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999399) (lf 9298113875234985246772) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922748) (lf 9395634188) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 9003083072441500418116) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225005488064806924) (lf 138548129792016) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 61026184060943) (lf 828747552714588168) (lf 61026184060943) (lf 61026184060943)) (node (lf 1504262754990112838) (lf 9076870019049658892302) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 1135037413930401964)) (node (node (lf 118207768879251) (lf 116558702215196) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 972867689868099620) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 15570108464) (lf 135804250415303) (lf 135804250415303)) (lf 2105473))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 7527082324569524437036) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 7969741112153366380552) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 9002893904764476096550) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049483) (lf 3211639) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160359) (lf 123157516910646) (lf 128105521160359) (lf 128105521160359)) (node (lf 843847) (lf 7231871351402665394188) (lf 843847) (lf 843847)) (lf 7449927719)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 891797947766325260) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 972858889278455828) (lf 14430134419) (lf 14430134419)) (lf 68727329415253)) (node (node (lf 7896026202252887867526) (lf 7527055295275178770462) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 891813891691561016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 129755526299716) (lf 53332287348821) (lf 53332287348821)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 1026915284316102788) (lf 9298113870836938735660) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16980091061) (lf 8707745983091911983112) (lf 16980091061) (lf 16980091061)) (node (lf 1585337444088905816) (lf 1044942872669356080) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 7527046286980976582794) (lf 83572547584016) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452171) (lf 116561923440716) (lf 11745452171) (lf 11745452171)) (node (lf 7046995977) (lf 82472901722126) (lf 7046995977) (lf 7046995977)) (lf 128108541542568)) (node (node (lf 99516339626131) (lf 7822131141761518780444) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 1044920335231418382) (lf 3691405331) (lf 3691405331)) (node (lf 134704470319301) (lf 140747555733526) (lf 134704470319301) (lf 134704470319301)) (lf 1103514964915290292)) (node (node (lf 84122774184073) (lf 9298113863140357341214) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 630578717843881992) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638552) (lf 140751984918616) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195157)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 1302683) (lf 8264952085320225423400) (lf 1302683) (lf 1302683)) (node (lf 101716973658265) (lf 6124994647185017716744) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 9445480653445977653284) (lf 1826971) (lf 1826971))) (node (node (lf 684626317392527492) (lf 3178841) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583082487942) (lf 123156980039726) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1564831) (lf 9445804897225986129928) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 8560262128882793775160) (lf 1876069) (lf 1876069))) (node (node (lf 711647915559436422) (lf 95667175669776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739076749) (lf 85221278965768) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8707610878401625505806) (lf 112713566560397) (lf 112713566560397)) (lf 110016824868412175078228012)) (node (node (lf 17044108140563) (lf 6715425576528734748700) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987297813) (lf 14496784472) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 107763280150566) (lf 65426915254343) (lf 65426915254343)) (lf 1153060609204256956))) (node (node (node (lf 10000343173) (lf 3506479) (lf 10000343173) (lf 10000343173)) (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 6125057697579801018376) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 9003074047650059616292) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3211625) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727649128485) (lf 138550545711156) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704884293) (lf 118756651761676) (lf 5704884293) (lf 5704884293)) (node (lf 15906676933) (lf 8707836089169320017990) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956877) (lf 86871619387416) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 1044920334828765192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101173905) (lf 9932505108) (lf 15101173905) (lf 15101173905)) (lf 16040911023)) (node (node (lf 100615582834823) (lf 1277980) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 1107975678689460260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 16509747248) (lf 118211661586583) (lf 118211661586583)) (lf 17249050817))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927599102173188) (lf 9297969755648862617644) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4094074925) (lf 891787497708060680) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 9002902911963730853926) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447385737) (lf 112163071557696) (lf 128104447385737) (lf 128104447385737)) (node (lf 14362927238) (lf 891789696731316236) (lf 14362927238) (lf 14362927238)) (lf 16577798375)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189333009) (lf 1071941932861472780) (lf 26941189333009) (lf 26941189333009)) (node (lf 46734814781461) (lf 8707908119275567382548) (lf 46734814781461) (lf 46734814781461)) (lf 13724904574675183108148)) (node (node (lf 13745439023113) (lf 9297942726354516951070) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 891820488761327684) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 140750642741316) (lf 53332287348761) (lf 53332287348761)) (lf 3211529))) (node (node (node (lf 1677795335) (lf 3408201) (lf 1677795335) (lf 1677795335)) (node (lf 30239724216359) (lf 1409068) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808193998979228) (lf 8560181037701221892104) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 1153029265336860720) (lf 17248821469) (lf 17248821469))) (node (node (lf 25839664226315) (lf 6346436645261274316816) (lf 25839664226315) (lf 25839664226315)) (node (lf 26941055131685) (lf 117661435084876) (lf 26941055131685) (lf 26941055131685)) (node (lf 630859) (lf 91268994875406) (lf 630859) (lf 630859)) (lf 15638233256)) (node (node (lf 99516339658901) (lf 6346436651858344083484) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308936883) (lf 747682760227078164) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 972859988790083606) (lf 134705007239381) (lf 134705007239381)) (lf 16577880279)) (node (node (lf 119307280507017) (lf 1294366) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558569) (lf 78074452492296) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 135255500439656) (lf 778333) (lf 778333)) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 10478020865789331144716) (lf 7896026211044618059816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992472) (lf 90169080578056) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999920077649821850) (lf 1098968476816900132) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 756688309946753156) (lf 3391835) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 26940786663461) (lf 138550143057966) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268288241712) (lf 9002650696090946486284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258149) (lf 9002902928456405270596) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 105562780467216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763674252) (lf 698139315229851656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758931085) (lf 972855590743572494) (lf 13758931085) (lf 13758931085)) (lf 130307900154029)) (node (node (lf 47832447000599) (lf 100066027552796) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025196665124454420) (lf 16375832692) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 130853024677926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249001711))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 138549740404776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 8707601867903835865096) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 972868784883105830) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957888517) (lf 3195245) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339370061833) (lf 9298023804341949300790) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747289221) (lf 135249326424076) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 9445705852119044259910) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 698136016963354636) (lf 131403384938639) (lf 131403384938639)) (node (lf 1835152) (lf 118757188632596) (lf 1835152) (lf 1835152)) (lf 16577896691)) (node (node (lf 118208171532435) (lf 7822176178857304195102) (lf 118208171532435) (lf 118208171532435)) (node (lf 1499191) (lf 1044926383417786406) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 118759604551736) (lf 135804116066455) (lf 135804116066455)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 125905692598437) (lf 100067101294636) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107757) (lf 1098953083654111240) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 8707908129171172032550) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 9298113881832055013440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5973270597) (lf 1152998479011119116) (lf 5973270597) (lf 5973270597)) (lf 16040911047)) (node (node (lf 29139004465157) (lf 116558433779736) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605713) (lf 698140415144149006) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327403610133) (lf 101165136543766) (lf 64327403610133) (lf 64327403610133)) (lf 134706483601589)) (node (node (lf 48929945346057) (lf 7822284265248361283614) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 1098986071620747332) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 134153707094086) (lf 5973385241) (lf 5973385241)) (lf 3244301))) (node (node (node (lf 1677860873) (lf 3457357) (lf 1677860873) (lf 1677860873)) (node (lf 10847144907794660253702) (lf 7822230230848925761582) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228309039) (lf 8560262102494514708488) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1098987168514752560) (lf 876645) (lf 876645))) (node (node (lf 25840603750411) (lf 7822176171160722800656) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926403964965) (lf 117661971955796) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 108861181181966) (lf 15772246155) (lf 15772246155)) (lf 15906726091)) (node (node (lf 117110136316053) (lf 7822176177757792567324) (lf 117110136316053) (lf 117110136316053)) (node (lf 1089971177462849682) (lf 10403102742) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704738771093) (lf 91270471270436) (lf 134704738771093) (lf 134704738771093)) (lf 16577650871)) (node (node (lf 119309428007061) (lf 6641602578033813061672) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 7969633025762309292040) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 140753327095916) (lf 778323) (lf 778323)) (lf 3391773)))) (node (node (node (node (lf 4630585349) (lf 3260711) (lf 4630585349) (lf 4630585349)) (node (lf 85837127663780156267462668) (lf 105564391079976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516157) (lf 107761266884616) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 7969885242734605287460) (lf 8389402717) (lf 8389402717))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 31339370061863) (lf 105565196386356) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806492703664571351088) (lf 675616913140924428) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852564549) (lf 9002983993249698086980) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 117657408552976) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189349415) (lf 747682759421771784) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 9445561706144642564110) (lf 121509793800333) (lf 121509793800333)) (lf 139104127393965)) (node (node (lf 84023517438318590189256710) (lf 9298023790048298139676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322573477) (lf 90170355744804) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 12348489776) (lf 135804250415315) (lf 135804250415315)) (lf 140753999085758))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459926) (lf 8264925065921484406828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466523) (lf 747672308155727880) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 7231952430489609371686) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168335525) (lf 116560447045686) (lf 101716168335525) (lf 101716168335525)) (node (lf 125358554259588) (lf 7305649320498383061004) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047274567) (lf 8707908156658962727000) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 1071952929991475342) (lf 738675560435449868) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 135249863294996) (lf 14430150867) (lf 14430150867)) (lf 16577880243)) (node (node (lf 118209782210711) (lf 94568603549726) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 108862053597232) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 140749837434936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 7896125292435443646508) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 9002839845076273135624) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 972878680487821360) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020251147) (lf 123158187999296) (lf 3020251147) (lf 3020251147)) (node (lf 5973270537) (lf 8707836057283482812428) (lf 5973270537) (lf 5973270537)) (lf 15503777959)) (node (node (lf 83418980840614172431630340) (lf 138548666662936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215908654132681342992) (lf 85221681004558) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632852) (lf 127553416003606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134705544077493)) (node (node (lf 48932092846101) (lf 112160789856286) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 1071965573368102982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 129756868477016) (lf 119311441764505) (lf 119311441764505)) (lf 3244303))) (node (node (node (lf 84122371432583) (lf 3408207) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218610196615) (lf 100067235512366) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 9445705818034183798792) (lf 12953575599) (lf 12953575599)) (node (lf 1594336947366314084) (lf 1153040260453302320) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 87420906365067) (lf 7084324422609508073488) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 138552693194836) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 130851414065166) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 117110136283269) (lf 6715389547731715719196) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864371) (lf 1044920335768289302) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 108862657576996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70926889558125)) (node (node (lf 972878684850667668) (lf 94569274638376) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719541) (lf 6051198663690790535176) (lf 106115288719541) (lf 106115288719541)) (node (lf 679963) (lf 747687701318516772) (lf 679963) (lf 679963)) (lf 3522845))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 237595) (lf 95668786282536) (lf 237595) (lf 237595)) (node (lf 101717107875993) (lf 8781316786604770230280) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 8560036937906308562980) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3539285) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875364007) (lf 9298077843139431333934) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564855) (lf 9003074032256896827400) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 9002893914660080746552) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 7527055287578597376016) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125925) (lf 1835104) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480331) (lf 8781388847497343172622) (lf 15906480331) (lf 15906480331)) (lf 13429788191944845590572)) (node (node (lf 7822230220957683957892) (lf 9297933718055750565916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 13154345028) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 140748495257636) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 141304224719085))) (node (node (node (lf 4630683653) (lf 3522861) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873428) (lf 116559507521576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007679) (lf 134149546344456) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 8707836070477622345764) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241161) (lf 123157382692916) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441922744) (lf 101164465455116) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 9445804930211334963268) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225005488064806920) (lf 85772107743256) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 25841409253391) (lf 882790748243132424) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504253957554880526) (lf 82473304375316) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 1135037413527748780)) (node (node (lf 87421443301511) (lf 9298113862040845713436) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322458773) (lf 1044925283906158628) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 15838576688) (lf 119311441649815) (lf 119311441649815)) (lf 70926889394241))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 10773132750418941878276) (lf 7822230229749414133804) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4362575917) (lf 8707610875103090622472) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 9076680881059448520742) (lf 778327) (lf 778327))) (node (node (lf 112710479093899) (lf 3252619) (lf 112710479093899) (lf 112710479093899)) (node (lf 128104447402121) (lf 1490998) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839052807) (lf 9002758782482003574796) (lf 5839052807) (lf 5839052807)) (lf 7986798631)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 972862741059141644) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 7969885233938512265236) (lf 16309182611) (lf 16309182611)) (lf 68727329169461)) (node (node (lf 7896026205551489900678) (lf 8264925058224903012382) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 1044936279022436408) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 130855037943876) (lf 5973401685) (lf 5973401685)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 1026919682362613892) (lf 117659287601196) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12684992669) (lf 9002893888271801679880) (lf 12684992669) (lf 12684992669)) (node (lf 15101321433) (lf 1062957271447273520) (lf 15101321433) (lf 15101321433))) (node (node (lf 7527046286980775231620) (lf 85771570872336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15772016811) (lf 116561923440716) (lf 15772016811) (lf 15772016811)) (node (lf 7047159817) (lf 7969669057857863204878) (lf 7047159817) (lf 7047159817)) (lf 128108541542568)) (node (node (lf 117108525670547) (lf 86871887822876) (lf 117108525670547) (lf 117108525670547)) (node (lf 11289920813158069854226) (lf 1071941932995690510) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 117112149942421) (lf 7231871356900223533078) (lf 117112149942421) (lf 117112149942421)) (lf 1135041811574325428)) (node (node (lf 101715094462613) (lf 117658348077086) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 8707493781512778776584) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311374647448) (lf 129757942218856) (lf 119311374647448) (lf 119311374647448)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 1269907) (lf 98967321215016) (lf 1269907) (lf 1269907)) (node (lf 106115288604825) (lf 675614714117668872) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 828752495148138532) (lf 1728715) (lf 1728715))) (node (node (lf 756683911430455428) (lf 3211609) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1035927981128999046) (lf 123156980039726) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1581121) (lf 9445831918823750402056) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 7969885260326791331908) (lf 7315726437) (lf 7315726437))) (node (node (lf 783705509597364358) (lf 98965710602256) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846771849111306380) (lf 108862054031430) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 9002758783581515202574) (lf 130305886871693) (lf 130305886871693)) (lf 13429788191944442740780)) (node (node (lf 30238247673875) (lf 98966515908636) (lf 30238247673875) (lf 30238247673875)) (node (lf 93089501971846011145191444) (lf 15570526312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 108862791794726) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609204125884))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 123156577386536) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 738665108900970504) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 828753594659766310) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3228009) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833158153) (lf 7527136373262611120182) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167947781) (lf 127552744914956) (lf 5167947781) (lf 5167947781)) (node (lf 15906676901) (lf 8781623065464292442182) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956873) (lf 6641584554839210524696) (lf 9731956873) (lf 9731956873)) (node (lf 96218744414351) (lf 1071941932593037320) (lf 96218744414351) (lf 96218744414351)) (node (lf 1835212) (lf 101165002326036) (lf 1835212) (lf 1835212)) (lf 131407344877742)) (node (node (lf 118207768879239) (lf 138548935098396) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002839869819446395028) (lf 91269867372582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 17180917808) (lf 135804116164759) (lf 135804116164759)) (lf 17248821441))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 10773348927599370608644) (lf 7084369473998944649260) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4094074909) (lf 972852292208689160) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 9445624769733565399078) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160329) (lf 112163071557696) (lf 128105521160329) (lf 128105521160329)) (node (lf 15436669062) (lf 1062926485121531916) (lf 15436669062) (lf 15436669062)) (lf 15638257863)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622097) (lf 1098963530625744908) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 90170020102166) (lf 64327135158293) (lf 64327135158293)) (lf 13724936101521842143284)) (node (node (lf 31337759301653) (lf 98966650126366) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 972885282054144068) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 118760544075846) (lf 5973401625) (lf 5973401625)) (lf 3293449))) (node (node (node (lf 1140924421) (lf 3375437) (lf 1140924421) (lf 1140924421)) (node (lf 30239321546759) (lf 138550008840236) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362592311) (lf 8707754990291166740488) (lf 4362592311) (lf 4362592311)) (node (lf 17248821465) (lf 972886377069330480) (lf 17248821465) (lf 17248821465))) (node (node (lf 25840603766799) (lf 6420223621556246741008) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941055131661) (lf 1671244) (lf 26941055131661) (lf 26941055131661)) (node (lf 876619) (lf 9529851918) (lf 876619) (lf 876619)) (lf 1925227)) (node (node (lf 117108525703317) (lf 6420223628153316507676) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 882790749048438804) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1062931982679670806) (lf 121510599237781) (lf 121510599237781)) (lf 16577880247)) (node (node (lf 119309428007063) (lf 138549069316126) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558553) (lf 6051171642093026263048) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 140753058660456) (lf 761939) (lf 761939)) (lf 3408153)))) (node (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 10478164980977407000588) (lf 100066832859176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 833265998702641304) (lf 91268592222216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810525) (lf 8560118002699601379364) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 31338833174565) (lf 7084369478396991160372) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806492703664705601592) (lf 9445372553860781031436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 9445624786226239815748) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 112159850332176) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 698140414741495816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832738445) (lf 1062927584633159694) (lf 14832738445) (lf 14832738445)) (lf 139104127590605)) (node (node (lf 30238650327059) (lf 7822284264148849655836) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740197) (lf 16510050422) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 134151559610406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249001663))) (node (node (node (lf 13221601413) (lf 3326257) (lf 13221601413) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 6641611587432091074604) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 8781388844198808289288) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1044926379994775590) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217674757) (lf 3244397) (lf 42334217674757) (lf 42334217674757)) (node (lf 57728186064937) (lf 112162400469046) (lf 57728186064937) (lf 57728186064937)) (node (lf 125358554316997) (lf 140746884644876) (lf 125358554316997) (lf 125358554316997)) (node (lf 9003074085041038983332) (lf 8707908146763358076998) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (node (lf 131404458745999) (lf 698139315498287116) (lf 131404458745999) (lf 131404458745999)) (node (lf 15034056848) (lf 127553281785876) (lf 15034056848) (lf 15034056848)) (lf 16443662547)) (node (node (lf 118209782145171) (lf 92369580261406) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796967) (lf 1071947981182058534) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 127555697705016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 105564659515436) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107741) (lf 1107960283043069960) (lf 8389107741) (lf 8389107741)) (node (lf 1826975) (lf 9003056034351061729318) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468488) (lf 117660629778496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047012421) (lf 9002839847275296391180) (lf 7047012421) (lf 7047012421)) (lf 16040911015)) (node (node (lf 46731190509573) (lf 117657945423896) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416572945) (lf 10403037198) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 107762206408726) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 48932092846103) (lf 105563719991326) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968320663) (lf 1153029267149291588) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288921) (lf 135253218738246) (lf 6510288921) (lf 6510288921)) (lf 3293453))) (node (node (node (lf 2751602697) (lf 3490125) (lf 2751602697) (lf 2751602697)) (node (lf 10847144912192706764806) (lf 98967723868206) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228309023) (lf 8707836055084459556872) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 1153030364848504880) (lf 942181) (lf 942181))) (node (node (lf 25840603750407) (lf 92368640737296) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941055082509) (lf 117661971955796) (lf 26941055082509) (lf 26941055082509)) (node (lf 128656552321162) (lf 118756785979406) (lf 128656552321162) (lf 128656552321162)) (lf 15906726059)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 738675561106538518) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 11006246948) (lf 134705007206597) (lf 134705007206597)) (lf 1112522164304265398)) (node (node (lf 119309428007049) (lf 7084324435803647606824) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339638497305) (lf 8707502788712033533960) (lf 31339638497305) (lf 31339638497305)) (node (lf 778315) (lf 135255903092846) (lf 778315) (lf 778315)) (lf 3440925)))) (node (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 103914386137229) (lf 105564391079976) (lf 103914386137229) (lf 103914386137229)) (node (lf 499763) (lf 108860778528776) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 8560181053094384680996) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 26940786663433) (lf 112162266251316) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304824) (lf 7969669056758351577100) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 8707908145663846449220) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175837705) (lf 123154966773776) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189349391) (lf 74770012135432) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 7305793436785970806798) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930598604)) (node (node (lf 84023517546404981246148614) (lf 112160655638556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 828752501791981604) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 13153894448) (lf 119311441748119) (lf 119311441748119)) (lf 140753998954686))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999903581552459918) (lf 95669054717996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 6789149491433807593480) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 7305739406784581795878) (lf 16980353181) (lf 16980353181))) (node (node (lf 86321394720907) (lf 3482023) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919941079177) (lf 116560447045686) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964839556) (lf 9002749775282748817420) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274535) (lf 8781713147352444665944) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 9297933715856727310360) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664260750) (lf 747682759690207244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 140747421515796) (lf 16309199059) (lf 16309199059)) (lf 16309182643)) (node (node (lf 6715326495144419672198) (lf 94568603549726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 127553751547952) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 108864805060676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980123837) (lf 7305793433487435923464) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450695256) (lf 1044936275599491120) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 1572928) (lf 11745468587) (lf 11745468587)) (node (lf 7047012361) (lf 81373390077966) (lf 7047012361) (lf 7047012361)) (lf 1908841)) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681310224) (lf 882790748645785614) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 129752439291926) (lf 119311307530437) (lf 119311307530437)) (lf 1135041812513980628)) (node (node (lf 48932092846089) (lf 112160789856286) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 1044953871208480856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 130856380121176) (lf 123709622509721) (lf 123709622509721)) (lf 3375377))) (node (node (node (lf 92918464454791) (lf 3457359) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 105564793733166) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 8707908112678497615880) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1062977062656868400) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387275) (lf 7527046280379342618640) (lf 96216999387275) (lf 96216999387275)) (node (lf 90671650296583557193433100) (lf 138552693194836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285601153092) (lf 134149948997646) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1071986469458493610)) (node (node (lf 6641530511650192507012) (lf 7527046286976412385308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 11007123492) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 118758262374436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 114852675792889672658419772)) (node (node (lf 7969822186296669536392) (lf 94569274638376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974313) (lf 6124985639985762959368) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608356753915930) (lf 6789149506826970382372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359007))))) (node (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 253979) (lf 6715425583125804515368) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 9002677715489687502856) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 8707610890496253411364) (lf 1827027) (lf 1827027))) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (node (lf 819750800968704134) (lf 116559910174766) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819226783) (lf 9445795890026731372552) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 7969885253729721565240) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 7822203192758487072784) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739125901) (lf 138553498501216) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980237) (lf 9445471634152094990350) (lf 13758980237) (lf 13758980237)) (lf 13429720636300764741676)) (node (node (lf 7822230220957885309060) (lf 95667980976156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661720085) (lf 13288824902) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 11140464678) (lf 1761367) (lf 1761367)) (lf 139104664527037))) (node (node (node (lf 4630814725) (lf 3359023) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873420) (lf 116559507521576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 135249057988616) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 8707908128071660404772) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339370061861) (lf 1474612) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441906360) (lf 107761535320076) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 9445831951809099235396) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225005488064790536) (lf 85772107743256) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 61026049777679) (lf 891797947497889800) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504262754990112782) (lf 675621311187435540) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 1957999)) (node (node (lf 100615985504407) (lf 117658213859356) (lf 100615985504407) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 1062939682415673380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 15972810800) (lf 135804250415255) (lf 135804250415255)) (lf 211114890362944))) (node (node (node (lf 4764803079) (lf 3178809) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927599370633253) (lf 98967589650476) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4362575901) (lf 9002758780282980319240) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 7969885243834116915238) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 3277175) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168319113) (lf 138550679928886) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 9445480640251838119948) (lf 127008023044231) (lf 127008023044231)) (lf 6912794663)) (node (node (lf 15944596496403) (lf 7822239225953552613400) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189365777) (lf 1044920335097200652) (lf 26941189365777) (lf 26941189365777)) (node (lf 1089988771796639890) (lf 8707836061681529323540) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 13724936101522781798484)) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 1062950675384467512) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 134153572876356) (lf 48934106603545) (lf 48934106603545)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026919682631049348) (lf 117659287601196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16980091053) (lf 9445615746041636225032) (lf 16980091053) (lf 16980091053)) (node (lf 17248821471) (lf 1098986069003108400) (lf 17248821471) (lf 17248821471))) (node (node (lf 7527046286980976582788) (lf 85771570872336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1053937981860438154) (lf 9298113888429124780108) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1477237858288320580) (lf 8781325797102559870990) (lf 1477237858288320580) (lf 1477237858288320580)) (lf 128108541542568)) (node (node (lf 117110136283283) (lf 86871887822876) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 10403086356) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319253) (lf 7305658333195195957270) (lf 134704470319253) (lf 134704470319253)) (lf 2023543)) (node (node (lf 119307280507029) (lf 9298122870339612098590) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813353) (lf 9002641686692668473352) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687640) (lf 130857453863016) (lf 123159866687640) (lf 123159866687640)) (lf 3162391)))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 1269899) (lf 98967321215016) (lf 1269899) (lf 1269899)) (node (lf 7084382990303170461848) (lf 7305586267904576503816) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1728667) (lf 891802890870849572) (lf 1728667) (lf 1728667))) (node (node (lf 756688309476966532) (lf 3277145) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1035927981531652230) (lf 1425454) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 70922862534705) (lf 9445840926023005159432) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852597349) (lf 8560181070686570725444) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206245908618) (lf 100065222246416) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1062952877763674276) (lf 698134917183275016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832738501) (lf 882783596853985294) (lf 14832738501) (lf 14832738501)) (lf 139104127639757)) (node (node (lf 30238650343447) (lf 9297969746852769595420) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 15838961772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 118758396592166) (lf 65426915254295) (lf 65426915254295)) (lf 1153060608667254972))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 1376296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 7305649318299359805448) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 882796790993518630) (lf 16980386013) (lf 16980386013))) (node (node (lf 42333143965709) (lf 3342697) (lf 42333143965709) (lf 42333143965709)) (node (lf 57728185999397) (lf 105565330604086) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940565911115702276) (lf 129751768203276) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547845) (lf 9002983994349209714758) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940489) (lf 6715371531134182948888) (lf 9731940489) (lf 9731940489)) (node (lf 131403384971431) (lf 1098963530357309448) (lf 131403384971431) (lf 131403384971431)) (node (lf 1671312) (lf 107762072190996) (lf 1671312) (lf 1671312)) (lf 1990771)) (node (node (lf 118209782161559) (lf 138548935098396) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 882796796832153638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 107764488110136) (lf 135804653068487) (lf 135804653068487)) (lf 141304224555201))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 99517413531813) (lf 7896026213243641315372) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107765) (lf 1044909887320358920) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 8560262118987189125158) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 828755251310133384) (lf 116561118134336) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126458200121478) (lf 1098955282677366796) (lf 126458200121478) (lf 126458200121478)) (lf 15638257831)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 1107970729880502284) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327403610181) (lf 91269531746326) (lf 64327403610181) (lf 64327403610181)) (lf 139104664576213)) (node (node (lf 48929945346069) (lf 98966650126366) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 1044942876092203076) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 127556637229126) (lf 6510288981) (lf 6510288981)) (lf 3326217))) (node (node (node (lf 1677795333) (lf 3391821) (lf 1677795333) (lf 1677795333)) (node (lf 10846928735012546469894) (lf 138550008840236) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592303) (lf 9002902895471056437256) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 1044943972181000240) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 2080514063) (lf 6715371526736136437776) (lf 2080514063) (lf 2080514063)) (node (lf 59926672416811) (lf 138552156323916) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 101164599672846) (lf 15772262603) (lf 15772262603)) (lf 7449976939)) (node (node (lf 99516071190661) (lf 7084306414808068325404) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308953267) (lf 891797948303196180) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 8707836062781040951318) (lf 134704738771141) (lf 134704738771141)) (lf 16577781975)) (node (node (lf 101715094446217) (lf 138549069316126) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 6124958618387998687240) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 134156257230956) (lf 1007709) (lf 1007709)) (lf 3424537)))) (node (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 10478164998020038606868) (lf 100066832859176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495894168) (lf 9127198728) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321749) (lf 9445561718239270469668) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 22542605918217) (lf 100067638165556) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806492703664705601584) (lf 9002677717688710758412) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315693637) (lf 8560262135479863541828) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062952877763625100) (lf 10402988040) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 1098956382188994574) (lf 15906480269) (lf 15906480269)) (lf 139104127590573)) (node (node (lf 47830836371475) (lf 105563585773596) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025331) (lf 17181139072) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215052822) (lf 135251071254566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577847487))) (node (node (node (lf 11074183301) (lf 3195187) (lf 11074183301) (lf 11074183301)) (node (lf 855771350710796430) (lf 7084333445201925619756) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 9002749773083725561864) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1062940778772693030) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128457) (lf 112162400469046) (lf 57727649128457) (lf 57727649128457)) (node (lf 116561924366468) (lf 738667307924226060) (lf 116561924366468) (lf 116561924366468)) (node (lf 1892455) (lf 9003074066341757288518) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 6715389545532692463640) (lf 10134659219) (lf 10134659219)) (node (lf 855780147877691534) (lf 698140415009931276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 129752305074196) (lf 1728595) (lf 1728595)) (lf 16443662515)) (node (node (lf 100615985488007) (lf 7527046288075924013086) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 101165472088112) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 129754720993336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 105564659515436) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 1152996279987863560) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 882806686598234160) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279962452104) (lf 117660629778496) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 4765294601) (lf 8707754992490189996044) (lf 4765294601) (lf 4765294601)) (lf 16577781959)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681343016) (lf 738675560569667598) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102762974726248130400632900) (lf 108861718052886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664461493)) (node (node (lf 31337759285257) (lf 105563719991326) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 972886381565771846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565912) (lf 140750776959046) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162383))) (node (node (node (lf 2751668233) (lf 3539277) (lf 2751668233) (lf 2751668233)) (node (lf 10847144912193109417990) (lf 98967723868206) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4228243487) (lf 8781623031379431981064) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 1044953867785797680) (lf 876647) (lf 876647))) (node (node (lf 3154370575) (lf 92368640737296) (lf 3154370575) (lf 3154370575)) (node (lf 59926672416805) (lf 123159530176596) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 127552879132686) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 117108525670533) (lf 92369446043676) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638579237) (lf 882790749182656534) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 101166076067876) (lf 121510330671253) (lf 121510330671253)) (lf 1024123)) (node (node (lf 828746454143238280) (lf 7527046293573482151976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953443865) (lf 9002650693891923230728) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007711) (lf 135256305746036) (lf 1007711) (lf 1007711)) (lf 3473693)))) (node (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (node (lf 121506572181645) (lf 112161460944936) (lf 121506572181645) (lf 121506572181645)) (node (lf 499755) (lf 118756383326216) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 8707755005684329529380) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 57727649128487) (lf 112162266251316) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151800) (lf 90169349013516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 9445777908613570691140) (lf 6778560549) (lf 6778560549))) (node (node (lf 1224988445433233416) (lf 1179664) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 26941189316623) (lf 85221278351368) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 8707836058382994440206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135037413930598572)) (node (node (lf 87421443301523) (lf 112160655638556) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 882795697320525860) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 13288128560) (lf 122610110881991) (lf 122610110881991)) (lf 140753462083774))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 95669054717996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295240175770) (lf 7231871349203642138632) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 8560118003799113007142) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743115) (lf 3195253) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402149) (lf 117659958689846) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 9445471633052583362572) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 9003074076237361938520) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 6715425574329711493144) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176664227982) (lf 828747552983023628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 747678905225494548) (lf 14295916691) (lf 14295916691)) (lf 1108019665060905138)) (node (node (lf 7895918115861830975622) (lf 9297933719155262193694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 130852286480432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 118760409858116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 810742502202318980) (lf 116559775957036) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12685058221) (lf 7969876220142187741192) (lf 12685058221) (lf 12685058221)) (node (lf 1585337444088922204) (lf 891820483057057840) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234443) (lf 138551351017536) (lf 11611234443) (lf 11611234443)) (node (lf 7047159877) (lf 6051198666989325418510) (lf 7047159877) (lf 7047159877)) (lf 1621353597059760168)) (node (node (lf 99516071190675) (lf 6198817663272125448220) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 891797947900542990) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 134150485868566) (lf 134704738771155) (lf 134704738771155)) (lf 1135041812513980596)) (node (node (lf 10330573028832560988180) (lf 116558836432926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 1071984265065775208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493337) (lf 134154915053656) (lf 123709622493337) (lf 123709622493337)) (lf 3408145))) (node (node (node (lf 92919001325703) (lf 3391829) (lf 92919001325703) (lf 92919001325703)) (node (lf 100616656707719) (lf 7822338317239982850094) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581247) (lf 9003056017858387312648) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 7305793459875714990136) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365063) (lf 94567664025616) (lf 87420906365063) (lf 87420906365063)) (node (lf 90673421238059478307651620) (lf 1753174) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249052438445024641036) (lf 135249460641806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1941613)) (node (node (lf 7822122132367603810436) (lf 7822194192156302082076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987412517) (lf 11141341222) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 127554355527716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 114852675792889672658288700)) (node (node (lf 972878684850667656) (lf 9297933724652820332584) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974297) (lf 666607514862911496) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 7231871364596804927524) (lf 1827037) (lf 1827037)) (lf 3408159))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 7084360464600666636328) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 82472499068936) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 9002758795676143108132) (lf 1827019) (lf 1827019))) (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035927981531660455) (lf 116559910174766) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1564847) (lf 9003083039456151584776) (lf 1564847) (lf 1564847)) (node (lf 133056612319460) (lf 8560181064089500958776) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 6420178585566483398790) (lf 95667175669776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884133) (lf 2064508) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 747675606690611214) (lf 130305886871749) (lf 130305886871749)) (lf 13429788191944845393964)) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 64325524299813) (lf 13288562758) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 101166210285606) (lf 48934106587159) (lf 48934106587159)) (lf 1153060609204256988))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9463472261) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 117659019165736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 140746616209416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 9003056033251550101540) (lf 8389369885) (lf 8389369885))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 138550545711156) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 108861046964236) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8560262136579375169606) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 86871619387416) (lf 79724190736521) (lf 79724190736521)) (node (lf 91276186993368266130636814) (lf 972862740790706184) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1504262754990080014) (lf 91269397528596) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 16040943791)) (node (node (lf 118208171548823) (lf 117658213859356) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 1071946881670430756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 16375513136) (lf 135804116164807) (lf 135804116164807)) (lf 17249050849))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1543626759) (lf 1543626759)) (node (lf 10773348923201055662084) (lf 98967589650476) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389140541) (lf 882780298319101960) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 8707755006783841157158) (lf 778271) (lf 778271))) (node (node (lf 86321394720901) (lf 3342711) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160357) (lf 138550679928886) (lf 128105521160357) (lf 128105521160357)) (node (lf 15436792007) (lf 882782497342357516) (lf 15436792007) (lf 15436792007)) (lf 16040927463)) (node (node (lf 29139004465171) (lf 100065759117336) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622121) (lf 1062934733606715404) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 9002983966861419020308) (lf 1744981) (lf 1744981)) (lf 13724936101522781667380)) (node (node (lf 1253401) (lf 95668115193886) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 1071957876786708536) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 135253084520516) (lf 6510288983) (lf 6510288983)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 7969885227341442498568) (lf 16980091037) (lf 16980091037)) (node (lf 15101305049) (lf 1107993268392067120) (lf 15101305049) (lf 15101305049))) (node (node (lf 1171471) (lf 86871082516496) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 90169483231246) (lf 1663051) (lf 1663051)) (lf 15638249640)) (node (node (lf 86321931657349) (lf 9297870667660967264284) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 738675560972320788) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 882787994900496406) (lf 121510599237829) (lf 121510599237829)) (lf 13798700558169410289718)) (node (node (lf 101715094462601) (lf 123155906297886) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 5460875831733246869512) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866671256) (lf 134155988795496) (lf 123159866671256) (lf 123159866671256)) (lf 3211543)))) (node (node (node (node (lf 80273610948740) (lf 3309861) (lf 80273610948740) (lf 80273610948740)) (node (lf 1286173) (lf 7084369471799921393704) (lf 1286173) (lf 1286173)) (node (lf 864792845495992488) (lf 8707538817509052563464) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1663131) (lf 1044925280483147812) (lf 1663131) (lf 1663131))) (node (node (lf 756688309946753158) (lf 3359067) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1384489) (lf 138550143057966) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 78074720927756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 8707755023276515573828) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206245908614) (lf 105562780467216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1062944631225090188) (lf 698136016694919176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480325) (lf 891790796242944014) (lf 15906480325) (lf 15906480325)) (lf 139104127639725)) (node (node (lf 47830836387863) (lf 7084369465202851627036) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 15973179502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 127554489745446) (lf 65426780905495) (lf 65426780905495)) (lf 1139544861982818492))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 138549740404776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 7969732104954111623176) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 891803990382477350) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217707533) (lf 3178861) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112224777) (lf 105565330604086) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 134149814779916) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 9076770970644182138950) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724123619464) (lf 7084306412609045069848) (lf 79724123619464) (lf 79724123619464)) (node (lf 131403384971407) (lf 1153006725885853704) (lf 131403384971407) (lf 131403384971407)) (node (lf 15034056848) (lf 108861583835156) (lf 15034056848) (lf 15034056848)) (lf 7986913395)) (node (node (lf 100615985488019) (lf 6420223629252828135454) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 891803996086911014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 108863999754296) (lf 122609976533143) (lf 122609976533143)) (lf 141304157438144))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 95119098552453) (lf 100067101294636) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094009373) (lf 1062924286098276360) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 8707836071577133973542) (lf 1827031) (lf 1827031))) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936279962468516) (lf 116561118134336) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 126458200121478) (lf 1107962482066325516) (lf 126458200121478) (lf 126458200121478)) (lf 16577847527)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941055115281) (lf 698139315632504846) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972254741) (lf 10066722838) (lf 48933972254741) (lf 48933972254741)) (lf 139104664576181)) (node (node (lf 31337759301641) (lf 100066161770526) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 1071964473856475204) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332377) (lf 129755660517446) (lf 53332287332377) (lf 53332287332377)) (lf 3195149))) (node (node (node (lf 22541666230281) (lf 3440973) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144912193109426215) (lf 7527082325669036064814) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4362592287) (lf 9445624753240890982408) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 1062958370958917680) (lf 843877) (lf 843877))) (node (node (lf 3154255887) (lf 7084306408210998558736) (lf 3154255887) (lf 3154255887)) (node (lf 24741897609229) (lf 138552156323916) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 107761669537806) (lf 13758980235) (lf 13758980235)) (lf 16040960235)) (node (node (lf 117108257235077) (lf 7527028272577902870556) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308920467) (lf 1044920335634071572) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 8707908120375079010326) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 119307280490633) (lf 6420241649148895789096) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 639585917098639368) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 135255768875116) (lf 761883) (lf 761883)) (lf 3375389)))) (node (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 10478164998020038606860) (lf 8265006128515753967656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845361676440) (lf 101164197019656) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321741) (lf 8560172045895129923620) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 57727112241189) (lf 8265006135112823734324) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806492703664705568816) (lf 82472767504396) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315693605) (lf 8707836088069808390212) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 116557896908816) (lf 26939175854093) (lf 26939175854093)) (node (lf 1433647) (lf 738675560167014408) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1152999578522746894) (lf 130306960629957) (lf 130306960629957)) (lf 130307497500845)) (node (node (lf 47832447049751) (lf 105563585773596) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 747687708499165220) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 140748629475366) (lf 119311441748167) (lf 119311441748167)) (lf 140753999085790))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 999886538786652302) (lf 7527055302971760164908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 9445471630853560107016) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1098969576328527910) (lf 16980353229) (lf 16980353229))) (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57728185999369) (lf 9298077847537477845046) (lf 57728185999369) (lf 57728185999369)) (node (lf 125358017388676) (lf 7231862344203410636812) (lf 125358017388676) (lf 125358017388676)) (node (lf 7449944167) (lf 9445795924111591833670) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 7527046284777389129752) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176664260774) (lf 10403020812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 134150351650836) (lf 5839167571) (lf 5839167571)) (lf 16577880275)) (node (node (lf 118208171532423) (lf 7895981169550786134046) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 107762541953072) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 135252279214136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 9298023798844391161900) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 7305739390291907379208) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450695256) (lf 891813885987192880) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154485291) (lf 123158187999296) (lf 3154485291) (lf 3154485291)) (node (lf 7047159879) (lf 9002902897670079692812) (lf 7047159879) (lf 7047159879)) (lf 16577781927)) (node (node (lf 83418980732527781374738436) (lf 1245208) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 747682759824424974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762089264516544363790356) (lf 118757322850326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664330421)) (node (node (lf 48929945329673) (lf 7896125284738862252062) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 1044943975603830854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 127557845188696) (lf 123709622509781) (lf 123709622509781)) (lf 3211535))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 7896026214343152943150) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 9002983960264349253640) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 1098997064119550000) (lf 942183) (lf 942183))) (node (node (lf 81604190059559036492267526) (lf 6420241635954756255760) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59926672416781) (lf 1736788) (lf 59926672416781) (lf 59926672416781)) (node (lf 59929625468997) (lf 129751902421006) (lf 59929625468997) (lf 59929625468997)) (lf 16040943787)) (node (node (lf 117110136348821) (lf 6641602571436743295004) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579221) (lf 891797948437413910) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 107763145932836) (lf 134704470204565) (lf 134704470204565)) (lf 2072701)) (node (node (lf 972861642219094152) (lf 8264916056523206393896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511025036863824265240) (lf 81372987424776) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 680011) (lf 140753863966836) (lf 680011) (lf 680011)) (lf 3490077)))) (node (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (node (lf 846763051944411276) (lf 9298077839840896450600) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 127552476479496) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 9002902910864219226148) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174537) (lf 116560312827956) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151800) (lf 91268860657676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 9445795923012080205892) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035244958226898321416) (lf 138548129792016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026184060967) (lf 74775045472264) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449665551) (lf 9445705821332718682126) (lf 7449665551) (lf 7449665551)) (lf 1067481769849749676)) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 891802896575283236) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 14496235568) (lf 122610110881943) (lf 122610110881943)) (lf 135255903944894))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 9297942734051098345516) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 7305658325498614562824) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 9445561719338782097446) (lf 794719) (lf 794719))) (node (node (lf 112709673787531) (lf 3277173) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716168335497) (lf 117659958689846) (lf 101716168335497) (lf 101716168335497)) (node (lf 712775) (lf 747674507178983436) (lf 712775) (lf 712775)) (node (lf 7449927751) (lf 9003074085033454960744) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161436819) (lf 7084360455804573614104) (lf 14161436819) (lf 14161436819)) (node (lf 8781505959233624260750) (lf 882790748511567884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 882786895388868628) (lf 16309215443) (lf 16309215443)) (lf 2007157)) (node (node (lf 7896026205551489900690) (lf 7084333437505344225310) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 882806692436803640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 127556503011396) (lf 1777753) (lf 1777753)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682631073957) (lf 116559775957036) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12685058205) (lf 8560172030501967134728) (lf 12685058205) (lf 12685058205)) (node (lf 1585337444088922200) (lf 972885277557686320) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 7527046280383705464964) (lf 3211649) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772000427) (lf 138551351017536) (lf 15772000427) (lf 15772000427)) (node (lf 5973254153) (lf 9002677718788222386190) (lf 5973254153) (lf 5973254153)) (lf 15638249700)) (node (node (lf 117108257235091) (lf 7084261378811794538524) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 972862741193359374) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 135249997512726) (lf 119311307530389) (lf 119311307530389)) (lf 1135041812513849524)) (node (node (lf 10330573028832560988168) (lf 116558836432926) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 76974940848136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 135254426697816) (lf 123159866687700) (lf 123159866687700)) (lf 3457297))) (node (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875314855) (lf 112161863598126) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 9445777875628221857800) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 7969876246530466807864) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387271) (lf 94567664025616) (lf 96216999387271) (lf 96216999387271)) (node (lf 90673421238059478307651596) (lf 138552827412566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 140747018862606) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 68726792478797)) (node (node (lf 7822230220957885309074) (lf 94568469331996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 1269808) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 129753378816036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 114852675792889672121417788)) (node (node (lf 972878684850651272) (lf 7084333443002902364200) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719529) (lf 7305577260705321746440) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 7305658340891777351716) (lf 1810643) (lf 1810643)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p28589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40fe0d386510b6d40f60b586350af940ee2d084c6a0731a8c36f5037888e11042218a48a06b120c3cd41c3838634ac0eb8db0838707540ed8d30837f070c00581bea06740cc81a8d7d055636ca81ac2af056e35d2819cc1f182e0ab46084df79bee360c1c48d3aa06300c412e502f88de19047d9502d87e60f941f78942a05725041fa8a98a05340a46988db10396355a814d0291a56074c691502983b207346a84763826a05ea3afc7630cfe1d7a391c00d01863bda390c7230cfa1c82813c4290f4e1e72812c7750c4602bc7dc870105fe408e46b882191762082411c85f1045408616b8328a03f1ac4132501d8ac6184280dc09b01b54066398875ca02f1cc4356875c847710bc214864d0475405624084850519404e23f83d4a02304d40de4f378d523cda807c01d05f2091a806c1350301402e0bb83a8a013026c06f50078e720dc2802c7310ec13c261048f090c21400e23c8f60897718a431584ba908723244214225840e0892800c09b01b93ffe106820701b93ff629d873c917b233445e4ffb813604227fcc2dd001d3fde23c849a9feb010c0278c6c917f203445c88be9fe70d9421e4ff1885e10ec1854fef806e05f27f6c10f0f8d3fae09e859b0a893fa621786109fcf0afc7f2c6d300aa0a22404c809119a1f22417c8c3105d20ae465882a9fc7002c00681089fc30b6c19a4fdf91aa21fe464887e9fbb00b425c4fdb8d8e1b827eccf4104953f5e7eb8fd91b1e0a446be4fd985520a746b84fd79ae6368414b8d848ef71dd43bd4fd580a602227e9c6c70dbd3f4636986869f9f1f444054fcd8e6618427e5c37f0d2200841244fc987ee204c46588449f8f1d5c3c54fc5826a05f27e1c4890471039632984890f390386070800501c93bb62408eec9f673ecc32d4fc18c9e1dc43cd4fbf840a11cc0c6822e9f7b081423a80f504613e4e2368f929f771d4c3a686869f731144380877e9f6f111c30c863d1f6b19747d9c4951f63227444f885a8473082411c4faf88fa192c3d5879b0d9e116c3168fad8f1a1bbc0c24fab8c961eac7d4c47d0f3916462c887bf0ffd129631b878c830b1e2c3c687310d4e1a1a0bfc17f000e0612251c02b0d5e0e7c16282628123129421484a2811f0244001808e8f6f00dc25a47b580021edc3da4fa78dea13ca7adc0611eb51fb646487ec9eb716c47ad4fa5890e1e7a7d1c6a309653e861e382c105153e7e34882469f3b120c3cc4f9b8b4213322b9c5610ae618427ccc36d08793e5e1b283d69f2b00dc0c04f93888e12527c8cf85108d3de67638f7913393e3e09a81c0909322e44244f8d8072003a7c5c5390c213e2616d830a8fc323343f04b6396c618427c3c6b1007212da432c89710c93e1646688089f071cc43b9492b87c624aa7c0c5a309913dfe36584ca9efb168c2664137826e10f27bdc03507460602408c5a10ee51ef63de8810814b08340524f79815e25fa446c8b911193d1e05181088ff73d1c3fd4f778da23dd636c8336900b093c00747c5900a19743e288a09ecb3d943fd45238a461f044004f738d561c7a7b8c28d0da63dbe36b879e9edb1b642654f6b8dae0a2a7b4c13503753b3e3178ece9ecf118c1114f6591ba22620b1c17502c6003a7b1c15f02de003a7b0c2db0675088e31a82229ebf18c42bd4f5d87c212727adc6d5099d3d662058f289eaf1b642674f45840e3d127aac6d905193d4e22c84a09ea314e42c047d191861f427a7c45b09413d0e1038f4290ef237443b47e391721f8a459c8c311653d36398875a90c723344314f4b8db20a2a442c8dd110921ee3f8889a8f831f0443d481f91a6207a7a4c8d111353d1e46e88ce910f1ea458347bf8f7e221a79cc2071e713d1631c8f4388b208927a0c865112e203a79fc4571e3d036631c80d89e7b20ec46487f29e7318ec79c4f3b841208340844f3988ce089279bc6ef0e393cd641d88c911a93cce16d83369e631b2436f46e98d421d7434186de8dcf1b9c33d86e89e5f1f0c46c4f2d814e1bf478f4f2b82f212c42c14f2988ae126a793c40b09353c962038ed49e4710dc19f4f2181aa089278fc2db06213c7627786109e3710b419b4f1988ca1c643c74ef18eea3bc278bc051011600140844f1580b2042277ac46b1de93c4e77d84929e2321543f8c8d30fe13c3e77d84909e1b093422e830a9e17041411d4f09827a08e241cc8d310713c1e29b85909e0b035c12b83129e071cfc2be4f0186ca3bfe16d845d08793bf6101862704293bee46888549df3117c0b484989def0894110845f03013bd61af83c09de7100c0fe4ef18c4e1df2777c17103fd3bb610481a504713bae35086de9dd31ab425c48a3900e043e4658812821b0434004810e90bb1f1442e47b38f66228c33c4ee780fa06a40fe48279176209a412c8dd10493b9609a800e9dc7082411d4ee18a7215f2468c8d311a13b7e02881089dbb214c76dc8dd0ff5200e44f88029db3029c1884ed7880a3b5622a849a9da70b6c768c45d0619036610380d91d9f118c11247c38f861fda766c2030156085c765c1211d931fc446987dc9d8f3b1c52d80ad11fd3b1e05580b512293b1631f865c8447081c0b582229d871a1434082090472069c0d287728933081c11144978932106424b46618406186c22282148cbf0814320846f045d17a633085e90cbd3b0637d843b0c21) (q (ReplayFast.packedGroup 6 0xf627c8cf9107ed446e88d81588fc71f8c40c46e58d961b928a4c6cd0dc9451e36c8288a28b0154046514383d23f528a0c01d05e6091a89fc3b5142944f6011837f04914236025908ca277168c85151398d5e098a89bc36508fe0f6289ac5fd0b6d44ce33d84caa263117478f512f82e23b82896c05303ce0232895c2c900560154892512988f23b5a893c02b061d449636686a51e030a2c14482631e020982891c6b104c54486016808aa23f1ac4130511d8056097288dc7e3101928461f083db076a284288cc16908be18e424c51179232246c2e08916a22b0cc4369828ca22704d418a90109d9b0cc476647458a861ce40a0456b8ad61d12182c4010935027618286f30139444623b849ca21f0d941d2510d85c61a1a885c58d0ecd4426340871a813b0274172489f8532227a883c47d094144164ab85c915f9440e36390fea20318e470950ff8d3e1b8287ec483087943ee3168786a1f31fc433050f7885a08921e2c3c50381430e02590c2a1eb1b4426750f38c5215ea878c48921df194c77150ed82ca0502875c42907bd43a601690e78d4612da709c4590931382e1b381409c070b0c02a808a9bf7380c7098dfb053a382a867c6390441430632682368aef15dc77450a380ae132246ec05711b941a627780a4a04b2e7c3084fb98f76206a7dbc049063a1aec1384faf8d3e1b7a795c6a9096d3c8605d800e9e17120477bc64d1dc53bd631782209c073bd470782991c053bd615082b31bf13b36369828880031f8c00048dd8d9613322ddc6a70b75234e3d18fb6919b081c77b48cb889e3b32464c4512049231602f90ce917700fc86048b98086428a337c04b0cdd227e0279068913b1dd47dc48979f5e3eaa44ac6311e5508561018214845708141154231840a08c2449c6391e411e063ba8780842f080c10b421984060862108c2030421084e101821291230f8c77a4233840a08ca117c205045d08b6102822c90bf1214785477d8eea1df23bfc7750efd1fe642f87f89103227c44e4873913e2202428c89f10e520ce42888328f9b21443e647bb912e1eea3e9c8970fa521c645d88708fbf22ec3ef483b919220ea41ac8d310691ee646987b890db234c436484d91ba213241fc8dd107d223e45c88c486c723341b147cf919a1f3a3d8c8cb0f6117ee44a85fa909f224c2fd484d911e17ea41ac8910bf5109e42784268f7321342134363906a0d8a000c7b900011ec63d880008f771eec000509b840e426a872c6d1098d410e0f99042a01f1a5c80750278c96409a7dec6471f793f2e1568fcaa1c711e47944f8180c23e027bec0611ef93b3e1038ece8283082c0a0421f840e087a110c2070441089e1038226846f082411b423d841208f211ac20904693bc62298ef09ed7017c7b54fa180be3e827e0c4831f813d560318f549e3318dc78c50e18a2212da86fc43708660f5a86ec5390b65411e0ce800e862b03e4007430f861e10b418a5045809642e48229046a1b71ed445450d980ae435e36884caa1ab16841ee50d38dde1c6a28cc6a90a313c0623f8f008fef1fdc213889f109d433e09a90cea1a3015415f9078a1870a8486150cf87a607027e4c2a11f914336002810a9ed70f4c7b550cb8dae0a1a391c6390e4540ee36a903a90fb234c43e50c986e60562863cf11091d43160318f56a03b04e430845758aea4072861c6bb2119430635d90a2a17f017426750798dae41e285ec6f10c2142ee3bc8b06a17304cc0e6819aa15707b485550b79fda01da7cdc5ad1f35420e03090828e8b157c30846ff8dfe1d1285ac6310af942ce36590b180ae132a458c8cd11611f5646587d4a1130bdc34a84f9211142be4098356a11707ac84550ad83de42ae014808ca15315b42f1506b8d4615bc835484b91ba212c21350a78d9640e2852c133039a153c0118158a1470a6c83250a18d3e41f284fc6850e5541a61da9068a13b07bc452c029011120763b388a51039160e0f0808c8aff15fc2ff8582a13718d411050998dc2425e33e872aa12b1b2437050938c16181c2d9482b886e0cd21adc27106b6204e4158812a12310b419a508f8d9a0b0c84047e591961f92337c66f211b0ed4139451980661462845c5a5079606fa844c6ed0e09421e39c843ca10b04cc0cd50838d963df228cc51b096d142628c85090c213e6e2d38610918f1b247cd43d18e6a10f21e6c3cd07a210f2452c851118d19e646688a50cf1420635186e4a0ff0034071507d8dde1c7a83dc487087941e61e4828aa0ef1bbc3954f8f83c63e3a2ddc5bb0f060b6c786875ea0eb1fc43fe507385c610f2838c21b030541be36183bb04e541b63508760a0d700dc25c50698d8a09ca7d0c6cd1f41419e2468910a0cb0c741385063891241863298238915b22b440e4fc9876a0e0c7e49046a0bf000c356856d097141762b7817c8b3f1dcc3678faa8b37167c2cd8610a0b70c7c13845bb8f061c74342875a8b7316e430285baa0b3018c7b650578bb2415629c85b6a0a71ab42b68fdca0a30eec82348ad90a222b436e47cb912e1f2a1eec6d500ae13321edc3db08620f72827c027024e4022826c6a10dc9230e23e8f248fb303dc40b88c30fb1412e00380030375412600181bca08f1aec0258272a08b20643f4c8b90fd1410e165808ea083017426543af84a605e41d5c3af08560eaa7a5c0631e95) (ReplayFast.packedGroup 6 0x1b640319172a5470e7c12f52a184f209ec267529f816a085a94ec27708060b4a94dc6a90d4e15e2789c7a30c323c4c3bf52999086215a94bc6f50c214a5631a80a30c214a4e30d91d6a5233ce40178e24836f06c40db800ea51f0b8419d528d8c2e4742945c74f0eaa1a1a944c4810ca206e411c52878d0619ec3b052858c3649aa941c481034a08d2940c651034e08da93fc651034e08e293ec481036a08d293dc61b24d621ec32d52798c7e49de30d926b24eb21ec32e52739eca17a2938c60b0c0e16da937c23124db3d9432d525d8bb24972935c44f0156085a934c6f109e5499e233878aa4cb14dc2e28558a4a3188c8da8780a45b18ec9164e258c764942702cc311c4a0a8c70252558c764952931c40304fa0b3219ec64f0f350ce619e8433067149860b5909aa47b117c91e489d8c2e479444e525f84ee0f6a921c771248549760b5857aa1bf11fc13b90df066d496e3528264a4b3121c3ce52578c5e3be292ac16924a1494e0678f38a4a3119c24c524f88ce3ce428a84a4a49b033c11052398c5a48e2925c7a1012149260ad92478a820502793c4791e4d491622d87ad0941127e22a8407093d0a1602d8284a44b489446a5243835a0f62920c64b0cd948fe23e87a9093d47f623e91fca47b05a410f51ef828647ba91dc4791e49237e22788df0e861fe446d8780a4731eb43c65237827248d639b8544a39311548e4522fa45e0ca2919c05f050948c6355825e90831ee442083bca45f200c414421986f608628d8c629236121ce13b8336907b1abc355878e906f033c7a245f9871e20dc41e884b10e617e42ac47818e02188c3c0522d88ce1e32915c623113948a623382229e6b1d0c79a52278d4e41f2912c87f0ab1488e1409012860b11dc1825221889a1d0c3be521f8c5a119432587a709061e343cd879d0e1e482290cc0c92431487612683a4a4371b3436f5219817a003a90bc24d0599485635484b89e1f3c3c3be520f8c5e483a909c64b0f4e19b2908c18703ed483e7678499005e03040ad800e9e6b113479a877ca41b210c3ff520b8d5a12da143c6d3050d34560868d14a403118c90052098d9e0612903c53d0281481614a8e32a4070a0407f833491071fe444152018c5e46ba8ffc0cd043e0c4418581670d56098a8fec7a9094147ee22986270dfa1dfa8fcc783061947de12683a6a3eb115c8e451f38a7216d28f8c0cd1e7147be39f83a8a3db033410f51eb8c92176c336452589d214928f4c1710751479e02d800ea3cb23644408656a37f0b148df51e381a20c428f0c3a10ebd477e3268eeca3bb116c8e44823890a208a8edc6d5098d05460a891d988ae467a8ebc14b0429475634086de9e6b3cd41c751d3875a472e21b830ca38b10cc186519f88fa1eac25041518a5205448e587a10f5a19a45838aeb08aa188c8cf91cf14d2227446b88710e02188c27491c4a33f467c11280a714d2188c380889d11ae21c48e8c4e909fd467e274919f14d1427e2cf86cf213d473e0bb8498a39b1c044d551cb82a2441e22a910682a3225c0a851c988f212828e3c55d0c21384e3178e12a38b13fc05a89a8a36319248e248df8892187405a815504310546294815115d5208e0808ef68f4b17741f2c6290cd90efe205809082a346c45528ac309d20b6423e864b0f561e6c3b28a690caa122c58389a90c461c040a891c714590b663d5826b88fa3d4a0a8c24107ca1c04311844906be02d427f886b10de21d4438883f1076208c46b838b060222740a88147083e0b643d283bf11be09ac3da51c788920244250840b08b2255c4d480b5029613fc8e08218a38b175c33651c38d9a0a1a8e0c8710fe946fe015808ca37b1b54858485190a223628dcc6af04bd46c623b852923720ffc3d584a108ae46c28ddc4f30c2146e6048849b0f421eb422b845915d62c1c53489a9236f13a43118701113a02d48dac8d7236721c427f51b19daa11dc250845908b626a43908aeb160e2a945168a69016a1c041208d7f206232b28d7c0cd044946b618582df0e3546ae2be8579235300dc7954ed588ee0fe476a51a7806a09728d2c52915d5468e3d58090a34309dc19a519f8e02188c44e88d710e213fc27d80b50952267a8cec6a504bd466e3178f42a33318bc112519780c213226b2c0af01d60d1461fc231181b0484604c7df100101366b28c0d009e01346044c0d9aca30fc0258c0c9acb010402180451ac9465634e9140a327078480851918d4a463e0158260a31b0a948a0518ba29e0e047c85189807e046403b5187805e060c103821d0c214616395867d0dbd3b9602c8ee4a3071b141385181a2d210f288ac05b22293dee2b88f7aa2ff192c3cd517d80ba435a766c05b1d9945ee22c849aa2f31a0c84f517780c216da121c37f0485458e3589162a2eb0a9c34d838900ee20241245159806a4562838c02f20e145ce35880391e010e8e01a86af0746098a8b8c033096945be3489140a2db11dc792516b813e3e9a8b4c6f705c9459e342867d0ec145962d18f56a2c700e425c51618b3a165c308511ba23609228afc56f0f6d457635190e0a2b700e48924577806e15da870c03321c1213e27f8871109d449615e9124a0b71b0482d5159858e1a948abc39d04c545560318f7ea29f0e048a7515380c23dfa8a8c6cb2081453e34d8248a29b13b437d514b86ca))) (q (q (ReplayFast.packedGroup 6 0x46c17b8011012a136c26a8bcd007200dc5d18b6f054e403c403880b101e1ec43e887cb016e051403b48b78022435c08d82f717ae0ad44bd87c9102a20b41ab8317116e00dc5b692bf16ba3edc8c48baf03920754369828d16ee0f1c5e048b78c1e180c45b497b8c1e082c30486030c1a08347c2900f204a3e342708bc891f7025c7bf842f0a921b1c17b843b062223ec26a84d912f640e45e5497b8d8e25ec81c8bd092f7180c217878f0d8e183c4bd90390a3a2f4c335852a92f71de453548fb885e0bdc21d83110c1e180c81c88b78a3a2f24419c4f914b51b0636390388a931a847e94359891a294a083c6a50dbd025e217843b0622183c30484350c0610e43068ec1020e0cdc360828f06b20a9c15a82b11066025c5d38bdd0a922f1a419c4390c1a2ce45a28b3d0a931a94366907914b1025e301860f255e18243068ec1087610d408383370d820a3c1ac82a7056a0ac42a4851d0676004421783110236290c5c5809709f245445e440978d9a0bdc47d8097173a2f24100c6a50dc9025e17b8209136a081c4bd82010d2a422445a88b70fa6219441984ad012e132c5854a43948613545e64a438d7e0bdc37686cd14862e6c5df86a50d2a422434388af0e5a1eca521c6cd087218347d0907914861a9452cc68725461cf2521c609097a18342de8b9d16e62ea427c858f14b1152621c860d00722e8c2a48b9a86b31b04147843b086a041c19b86030c12183c3068ec1255e10e45218359094e2d2415482a516522c842a4c6cd0d4641e4343904d0e790d665218b0d05ee2c24217843b06224abc21a810706762e3c008860f0402081c301820d041214745918695211213e445a88b712f626d43e98865106612b408480978c42039c18b811301720d6404b846f088a191c11887fd0fe220d42a48214948710ec21a8107067604ac1068209087610d40838109067520c62a9838914851b0621d8435020e0cec18b92af085e0c4410682090d822cec008883116d22c34016802b167e2d1c59c869506ae091c5cbcf8510592da617b8357105a22c47c29089201e2d265a48039005a2c5a5a4cb2300562e72418c60f0c062d2459582f7005a14745e784f913ea020447d46c1887610d4083833706760c5c957801110622d1c3608697048e202c4178357087610d4954833a906310ec21a8107066e0cec957842f0622183c1058603041a08247c6851d10622cee0898108906300d4106820b1f1a0c5c008820916762e5c5b482f706ae20b441888b10f96422403b8b6b038e07240ea8b75177e0f1c8254b69967e13545b44b9796922f3c17b84f913ea0af42708bdc967708341058f8d008a2da459d88c717b12da64638b4096770bdc1ab882d116242245e488c78db24102360c0110c1e1824301860d168e2ce45d3811b118e0d5c416883111621f2c8448b9d006e2d9c3608077008a2cea360c20b0412071c0ea81c917362dcc1e381ba820f1b040838b7a96c719049374b3ba0824092463c6d90d9a2e7c26d8ba2820f041c36088c7051e4ae415382a905121b3459448c7918e1b045c78b47201e202c4178a37041a08240888b52926f4afc09748c7820e10bc21d8311255e1b045c78b470c061824307860d1d82004459c8b0d0d2e0a9c1238807021e24dc4638b3b0086416a463c6ed16721a5c00882a7048e203c3e588070fca10bc21c8b63168a1b341608b3d118e1ecc39686870d422d2c5a6c3a707022912463c6bd0d7e2d345a088c722a22d0c59881db23112d8e27084db09c62cfc5a08b43006e45947ab8f5516662cd42c283b1148301040e49084926f10bc21d8311041a08245b189ee820f2cdc301860f255e00b428e842f08760c443608b8f168e08341048937020e403c40588b3105e422451b92b316b528de190811706ad041e016820d04122e7427c8a3713ea0c84040810716a924de016828f126e2e7427c8a37063e3dbc5cb4937851e00b41548291126e13e45e68a41175924de1488697051e00a43768011040e28dc4bd8705069222dc47d87bd00fe3dbc125893702962da2360c6c1171d290636682888d83180c307820d04163e3428e92af006a00ac008842f08760c443608a41167e2c345998ba516760a243668bb2974b0a6c5d24a41841a082417b8a4109f228dc7b7811116ad3dbe30484351ede0a22520c2f7164629045d682890d9a2f3415a89f894830c7c14d89ee8d8300d4015820d04163e34008828f04a64a9c17b8a411646046c9568bad063e1b040218357102609c2956c20d04163e3415c82bd179a10d421c84db09c62f245e58f551eae1b647be85a107b1290617b820709f21a548448a3712f6290445a831f10ca12b40aa8b6916220af42708b6ea54f0a3c01a802b041a082c7c68011167e2c345998ba516760af45d9d2a716892e961068209063e1b04021827110361f2c26f8b4302222cc428f9189168207247c08b3496c70c840888b30968f2d8c9568b4696c70bcc17b8ba496af2d5c190831d17652d5e30786090c0618345ab831f16c54afe106820902214af622292bb88de124a95cd2b905220a9c58c52b9972e0a6c58b52b78cea1b7295ac12b1e754ace0958106a5633e1445486dca55f082c106800ea55b0bd459c52ab8056003a954c1131e754a9e106820b1f1a2cfc01584e116194a960c7822c9f8f18cc2308fc6a2e7) (ReplayFast.packedGroup 6 0x1a6c1c4911a8dcb0b1c3724b6785360c740e783b523123fb41364b5d8d5a2d725afc8a3048d2d5621d842f040e083406e80e100620c325a8c12d004e022a3eac20b041a018c00741938faa043c13680f703261ec25a7c5db098d2d36089810c9697000c0884b4380b6044259fc62708a61dfa59ecedd09252cee5dd84db17712ce621a86090f392cde27084e317952cd603191469667208442c4b319d8e2392595cb7f17160a745be4b278416081c82e4b25964a2eac15a8bb0964b0a6c1518bba96472ca41abcb9706ad2c5e18f90af20b50006000815890630bdc1ab40b7812e2dfc59b811702362d4c0288b14812f02dc105820d2556025c05b88fb17022dfc05b809711f620c41478b17166e13d400f8b7b05e6465440587d10a924ad45a94b2189361b8a58bc097016e4abc47d8831010214b2588cb171622134c26e8bd4962f2f245e684d717952c4658b8bd691f71aa401688fa90632c8405b92af16221b9c5bf8b23166e2e041798b29101620bc41890d717362e3c51b8b52964700ac5bd4b21816e4abc0158b1116fe0aa45bd4b1990622e0258bc4d117b52c463738b8a961f2d141798ba294e329c459f4b0d96c20c745d84a7384160834016800e94e30bcc5ce42439066090a4f8c38113e1292620482cc9467010c85b905a828b04bc47540b7816e05145c549378416081c01a839d03e205ea402c2b1178516ee364879e828b1b9c217843b028a0c2c105820d10090d660098019167d051604b8b7f0b760d6459e8b27012e1a7c21d8435028a486c19b4907970213545c24145812e16ec1ac869f120e24dc0a286cb0dbd05162178435166605142984907a57e2dfc09786e3920e243c1a188fc8d7f1a7c8ea871e8b771a7c287871f0d0240e21accb27165610ec21a8359066e4afc587851f1efe2c921accb7f164e025c34f8b0d14e61c8438e86eb0d020834105800f0d7e2c8c51986e30582083410580970d3e1c740078685161a2dfc15e8b1700760bcc1ac85bb02f21d72519c4f5003e0a2495f82bd05822c3c58b8b21012a045c179869d231a1ece7e780b88d7f2c8c595843b086a29c435f8b0f06760c8451946bf89ea454459286bf0f660b0437147b38f660af459a47b396422cb434c801f085e10e458b83a705e60e048c68a49100e203c3d988650e8212b2519cb2d085e10e414482bd05822c5c59083a705e60e045194a7196462cb434c8b2b087610bc21a86030872183458c8337063e4afc5878049167200d45988b110b020ea45388b2096732c6458b92b92282228c82d4b31858e1b8a539cb2316561a7c21d84350c0618345988a7316320cdc18f8b39058e4a8c8ac8b2d162216042a98a8496731a7c5398b19063e2cec3c18b3896772c842178435165e12742468a7a96732c8459186030c1a2cb459a92af006a094c588858114e3154c1c18a70966b10bc21c919d255e00d41d44a738d9a29ca598cb31162e0bcc59c8b3506b32c842178435165e12741ac4b3985821b9a59acb21162e10bc21c8783169a2cb2598cb1705e62cac21d843516320cdc18f8a3a964f025c5988b2696672ccc26c84d517952cce5e484df17a92cc634f8fd2964f02dc5c54b13851e1b82539c2bd0dc129be53784d51fa62f5a537cfd3179902de04b843b041610bc10680b712d63e341858b0a92d7435c4b584e109b62dca4b5cb2509a62c8a05bcb7f012e10ec2178a7306162c4c27184e109b602dc5a18b39167e2d0400b86a90a1e46a42598b9b166615b459d8b31169600fc8ba81c703922cd205bc60f171e2e6c15a8a6f016e2e844b58b5e94df2e744b58b5a816f2e6c15a842f08721aa44bd850f006e12cc2b683ad016e2d9c5a7896b85e645bc5cb8a36816f10ec21a8b9b0676046c00982b50db6081c05b82f316aa025401f8321105a02d45bb8a6e905b2db44b540b78236004c15a882d0f9e3e145948b55012a00fc19080b71466051c3da482d8236004c3e4882d008228dc1ab8b5122ca2d5a307c2b50c1e1824301860d204a2f64348916f0d6e4ac2589ca7316fe2c345958b170d6e1a4415492b122dd29ce5bf843b041610d41068f8d14e62c345958b230d6e134c26e8b25164e2e6c587833b16260a3c14e914716312c4e106820b001e00d458880951f1a2c8c00f868f1f022c4c023813321b61b72539c20d04163e345bf82b509c2136c59f8bc9001e29cc5cdc43b086a083410481111eea4102539c03516d6046c0098bcf0876081c21a833b16b6025401f8321140626141298a7316ef051c0a587b50f9201da5b9d0d717912c2e3548b0a96db3db41684b698a1e2d762b684b2969317642664b4794862dd259aca4316692cf608d8b369677046408d8b3096530aa48b74b0b8a1e41f2584c035030529663778fd09487082c10485a3037926d612b830a92f71aa447dc50f096d22de35191489067202403b409796fe025c5c640418082072403b4549812a045c05c41458cd6128204bc42f08760c449578097028a2c542a4802d1702180c307802d0a3a0bdc4194831970a134c5c54549961a00b40158029167e2d1c45b8b450a922ccc59c8b3f085e180c21c860d16960eb42c08830916f435c2698b40828b2cdc04b92af085e10ec18888fb116e01140a284db16c24afc18b833117620a6c3628271102a13547c28bcd201e00e45d14145808a)) (q (ReplayFast.packedGroup 6 0xea401a8260a4730d9c007522f9dfe0da43434d0784d2341a910cfbd08ea48ba857cb8f07591dbe3b790aea4270cdc8f7833aa41f13b427782e4a3cf12648f38224a3ef443421e51ef80b60a2a8f3c02f01bd475e1128499005e4022464c351119147561b4843ca39f065c11551cb8cfe19ec3b951af86260eb28d0c43d05be1a1a88dc45d2235464e59e8fbea32308e477180590215463676e848ea307228c12451758e6e1a1a8b7c0510849459605082e4a28f03b43238230a27b2d6c5bb80e4a23f095c187511b861a0e4c21e51038ca612243cf50db82ee089a85bc7290d0d42be3b58686976b18d45da5085815e474283fc2df229941f642e8492a0e3191411850658e4e4532464c4472456232446d841f10ba125282ec18703f11bee16f86fa97bb117c5ee504b832e1914117503585c22d82812c62724d5407e1fa8496862710dc1894397872e0c4a412c329104a214a80ac16908be089a809c45f09313ffe16d830c9acb11d46b24ff1804245d25e3cbc1178d2f0e31b8bc294670a6c5194b6780862d9a7f4c20725293c4e2238f128e4700143914b698c7a2da245dc69b11753f4624192429f9f01f49314fc98a7249727dbc6452549010600a80409f5f112c8eb4f8d88ba47da1e2c13b07893dd602490649edf072c7e44bbd889e2ef25a0c45316813db602b8b509eaf013c8c14a4380c2290a7aac61f24413b1e22d923e9d83014c8c9478188a21e02604c463235d2f7631a91ce97b718b49094bd9853a3eda5ebc47b1ded224e103889290bf082442f4bd588b2088a28bc6ab0a2d2f4e01c911e979f116c91c4bcd8c76499a5e5c2c923212f2601c901e978f194c0728b5b1dda1b3c3b94bc38a1e14047f4878c978311ec93f4bbf890e1ca413d8f32977b189494f4bbb8c4a431c94f4bb98c4a124c788929e976f3e1c28c830a976b1264112809b02c52ece0ba82269763114c31387f111a208548f78ef0975f187c0a6845304292eae23081710eae0ea25d4c27720252e9e32590349747110c1a8848e965718945954b9f88c6483a5cec0cd24792e6e0679260973318f430d865a8b2316441174b9788662de6214830c96eb08c4604812296e7117c1114b6f812a006c0004b6b8c8a063c1174b698b823c1a5b0c47f23412d6e32984890f352d66274861d0bf52d5e21b842b049a0c325a3c3370676026c8f34b4588ba472c1d34b418c4e085a59dc63904492cde38c84a4965702b410b4b21849a0b52212c48904690ece212846b0766123a58cc46b06860b5c247842707670ecc193451780620c2413245078a0e145c3084b138d4e2962587d01504712c36017821b20fe41c2538c02d011929be029813503c207024b5c18f0322273a45dc389049120b63548b68900b000c26541459176051402b8b968f8f022404581f3059d05160a28b150f8e2e3447d8b188f8f2e3434f921b171a1a7c7e98145100a10ec21a8337105a1f1c45d805116ae25ac5388a6f016e10ec21788f711d60b241854a71816e10bc21a82e70dce01ec1658b2092d72e343e3800312d622ea537c07b0dcd25ae0968b729177051458a48b9804a1a7412347c7971a1f1c957482d963a2e5c5dc8bbd00a2147c5ac4145971a20b40a2897b120d05165c68147028920b65c681450f8f000c04b869f0a2a3ebc340871f01921454296460f8d3a44f20a3c6cb1f5d05160338805171a10ec1038435028a146445d8b8b09b6138459b85151792183c0018011005e00c44b58b6b173a2f3c5cd833b0d222d6c01f8119064220b445c807714661f243e38bad1f0a1f9436c8f571eaa09247be85850762051c0cd8b749173071c0e48b468c1f20145c68207041a1f545b980e3175a04a417383090d762d6c5ce88b9002e228c7cf435985ce038a0a2c1450c1e0d645eb8b8d09c22c945e44359812e000c1ac8b8c926f1b1445c460f828a2e347f8809700062cec1ac8bd7168213845e48b0b0c1d0d6626d84d512f62f320a2c067012e018c0a282d1086a017421d8335000620145c68a6f12f60d645d884e117590d661ac8bdd09c22f3a1accff116560c944f788bb14e213845874145812e01740318061007a02dc0338b8d028a0b4c592835911772edc2708bba86b320145c68b2506b22cac58684e1166e2eb45ba893711762dac40d87cb00812c365958359168a2de45d88b0d179a025426f8b1296572d842708b5a9627064c5ed87c7126e01045b74145828a2eec5c684e1164a2eda0a2c097086a017421d8063066a02dc033880516262d5c0a24b258a1e3e1a589c435012e017421d8063066a2e34537c6ef0da21caa402cb8d051e2c4c5958b2517322e3c04b8063051e2c4c5958b990d562e3c04b8003100a098c1cf8b2500b62e7c15a8b6117ae1aac21786030872183428f8bdd0dde3f4439e87910f161c6c2878a6e973f2c4c59d8b2a97332e7c5dd82af17312e7e15a82a717452cae5958b14900b201415b82b5176920164028bba96272e7c3648b12973f2c4c3638b9e971f00c45c74b138d3e2c4a593c037164d2e960d681f8974307840434b8f8d560c241304b738a2a3ffa595cb2b16e60a3c5c7807f255d2e3e5c7808a96570a3c02a8b2b0d3e440c84a8b9f886a18243cf4b97812e009c9574b8f804e025a5bbc6cf0e552dce5b9812d012e015414786e716552dce147808e96db) (ReplayFast.packedGroup 6 0x4606006836b23014f0e0698167043d0f3e1e5841082770f3c09d489188d622429e0cca1182a04546754109800a000c0845175a2ea1842803c64f24b104ee09d9006a77f10241298083059948361af847324194ed631c816727694e2e0cf938aa77b100404852a38ca24a8a9ddc73f0f0d2ece31a846301a62eca9dcc65120a94ede65190311ae94dd61af9374a76b035411053b3888e1dfa9d8cc4b189a135c624431986320ef294fc607253d4ebe3ff884325fd4eb616b84490f714bfe1af83e725fd4cde1f3838e86fb0014006818085fb207c3dc837d05f90c9e3fe88010f72209c1ae9337064d2cde2328b368e6b1cd485b52eba5d6451a9d5c3e323194ea60cb8d4ea74f119421e489187c622429d2c30b0dde1aac38d537588964dd49c25209a4121e329d1c47d272948263879208a7431bf41874f3d9e7a3eba9cfc44b02964dec7d750578ee2415a9c9cad927262b021b6c36d07ad0e361af838ca73b09dc23f8f328a87150c39e539b801a001c06e52ed888a4bb2797d3851e5e3d529ccc3f126123eba9bac15526e9035e12780d7061d4e5e01380dca72b115c250539387c62a8a8e8c0ed1f6d1c1e31291d0893b120c383447788ee0ffc24e539180620b32999c48126654d4613b8b61067210dc9a84fb9809e3ee47ab533ba6762d829c7c0e706694cee21b8ba88fe74cec3f9538d8d8609c21c1c45307054e2e1b58ba8a2d30cbc8b4501b805e406a761c0e516b63b0c5bb52998d564a629c4c36b08794e1e3528262a53300ac1314efd8d4a0c3a1c1c7f111a23bf41c18ef09123224494c848ea70b112c310815504293cd631381551e694e0e23584929e5b114c31387f111a23cb2825c47320953cb65a08f2d0efd4e060ce8370a6ff1fc410a537d8072448a9bdc7f310760e2a906c1970c8a0f04906822ea6f30024172537788f212729bacf3d071d4dce188830d0e9700c489c4747a0ea2ef2339c74b0ce61d1a9b8c4071d8d4dbe22182fca16f1c9c85b42ff88860bfa9b6c00302f948fe230923f0f1d4dae01482cca6d30cec19b805b1ff54d9e004800301bd4d9623087570c661e3a7afc4b102f23d7a9b1c6310a3a182c2c05361a04600ac1d2535f9e222e8a7fbc4551fed4d7617080c320d11dee235848e85e30bc43bd4edf866e0ce41708edea6b71a143408772a6b349643cc864f26af1b5c3b953518f224d429aac64f0f3d408e1d2933904c10c068118300a6a709ec19c5351865a0f5a38ec6810e3906d60da81af001d4d3e9a4805f06694d362399146a69714e40e0534986760cd49a3c6d305153e2e3188f8aa68b307c6098297182145a60509168a68718dc252870d24114ae60c392b8a2df45bc04453418a82184299fc4430929402e3ab900aa67b1ffc99dc7ed03b94ce61d286af075148fe1d386ab247d344e907843c9a03344c17c8d00a66f099c1eb52e982da4ba299ac3eb091d06ee02c81ba85f70b5c17d4efb9df61252980c36526014cce32881b904794cc623d8f249c670ab47195313a626305c6c382a31b6516ee36385ba824303bc090532d8a8216d213fc3650eaa4a2c3b7827ea6133c4424952058a6e164632285909c1f18849964df9a63a009c9844c2b9856383c9028c4c985730ac15182af1bf14cbe3108445265b053410a532b80a2015419a52238352488a1ccc43707320c32904cb5b2412039288dc45d22360c34301839f0f1d30ae6158297187149960a69264a65311743aa87150f114c9e2298b2aa64b114c77e532386ca0f528b7c05322dd4c866288c550ef2313a98fc23900b23b8a043c087263a00a410f4da59b0a33ac1928da4a63b009c043531b9fb616ec3705319886e0c2a98bc02701114c562a2861085574c54155829f1ae14c56609829318214c4e98982a1053e307a989cd8f056e304a988c05303814c3e013830a968b09645a2530d86760cd4369930b80aa0a2a984c00901b94c1e01483aa84ff09fc1eb52ef890e4bba982c35d07594c0e2428efe9e0f1714783530183720f6297fc18d0781436e31a90daa5fb11ac1f58492a5f722fc3a452958ca6122494a52f9886e0eb2385c4470ef91c1e3b8879e8ce31c2c3388706883b107424752f782e20eaa189c45d06260e9297ac24d061d4bce1fe8ba4a5e31ca47d252ef8e521c9c9174c0d81da3032976d2ab16554bae83a8b2aa5d3094c1d552e79b6a35d417c8ca2a5cb121c394833725c71b5c88152e18e1e1c5434352df815a3b2a96ec44516554b6e2ff85b4a5b3014402c81f6a5af07ac11c52d588de451a969d0590b714b467978b408c27184c77c52cf85be10f2823c1a3208d4b36028808aa58b0d2c96252cb833a481a964c24d059d4b1e0ff81f900a6022a962c10d19d540f62ec853920794b0e313877ea58311d411852bf84160d9c77f52638c4e114c95f8214820b041493150858f5e2d6a428d22b10a24212838c0eb08ea41c295fcf2f1de14ae60738424a56b3b8c04d91909ddb194c77652b38eb60ea2956c16102e6003a955cf1109294aa676e8494a54b11bc0768647254a1252953c3ab17a615fa805c45f20154a9676e8230a10b188c3809084938711b423789c2a54706dc11c529f89de464294acf7100b643ba84bc67b212d49ae13483e91c55499e21b842d074d498e081800ea4bb08e478481c0a4870da439e523f874e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fba155c2ab284551d644d88d11ea951ce0c3865e96b31fe45ac542d88fa50b2a38d44f1aad39be32485b49c1b193c2da4cc99cde383417c8cc89fc311e47f0546f9b5a12346cd546d8c9a18bc33654358d2e50d2a35c2f5117151a617a9438a8cf0cc408554658bfa12629a8c48326a13a3672f84d51cd53a2e74584d909c6137c74654638c9e184262fc4d109ae317a409c025102531a626e8c68a8c336f46e584d51839517e2428ee2a8bb19a4308545b829a34c297cc45d049a4be4786521d86ca117490e532387fa4c8aa2cc4550941515e39f814324c54b469688b3ea8ab154c25650ab8cf61a0438f426f876e0c7c13748b180aa42aa3aec11500ed1c0e34b88b11f0a1c0c122877706e61d72a29c64d0cd951466cf8c1d023233ca8f4c75723d1513ea278d550b1a374aa27c58b0b12357aa26d44d1a5a153469b544d8aa2153c6e2544b8af6482c2be54499bae367c1598db0a2e7192c29847d580721f548b9544780860a6c58b5445a2ae42d2a21c1f301192e860298ba0a883001c00183c70381455e01a915683cb04d40f281c08d171a2c36e543f8ef219c2a1ec5db214550ee5348a8d06862b6aa1cc6c505223dd445188b8a86f015415f808aa86b0bd41235433915a2f62a18c66722c150be3568ee0961f0f1c587542d82fa127c0c14913923e1c04489542b88b2087a487c6c70da60b42479c8fd11e60d344875429a68a0abc1518d70864711bc220835f091e0c8c429542788de19047da4fd988fe3802422c64d08f608e2409c69d1fb1092e010869b04951d2e1cf874a8cef117477f92cf0e55160e02980290b0519be1da83f7108a19dc087866e8cef211c42288bd021e19da21cc439086a0f522d6c5ad23b51f467ba85490fa2205a1aac81306a91d2602880888cef1d2433b908c8ce700942a683810ce6453aa12d0590669508e6ba8d87052a305aa10c8230e554aae95586609893311c2688c48a83f30dc3bc8c34a83b29743808ae092ab253c2e68954a83718c42bc4fd99fb212b29b6c00b26d93d06068830e917f00948a78f41095919ce45f8672a83321ec32c5417831a11cc7264ee18c52175c77051af88ba09348d750bda53642f438d5075a64a41d411754159f5e41d45b551e986ca0ff48f4430588ae0c12a09c4850ca643c4a08c239033a0412a07c3e3092150362438798a8171b2c263514d8e1a4532a04c7130ea61e3a912cf550e8648929c5c44b04291c8e103872294af111452b51cf88e6473a974c40327154b2e20492e8a527057c965506585c6419245dc0211175150e225929286df0dbc2a14b198876051437e842f062120a64148b188327011c0c951ff88c647fa508c1871421444e02c9112968b1a845a2540788a21df2a02c44f042d295e2278a56a783002400180e2a58311bc5b54ed980be40425d8cbb1168210dc76c4c8f81d64b0206dc0090006036a638c64124e92f7e9e08bdf17d2046c6474c679ed616ca510c5cd0b8e28824a8c951096931767458c5d18ce31c2a01c60b0c0215f2a00c44f04294ffe230878ea7fb0da47fe53fb827205f252bc45314ad436e22f90daa1db14f487653f98a7a0712753cc151b420a8c6c2475186d21d425dcc44f17713a5622282169d173a2c74a84d51d4d319e2698c669d17136c2708e8a94fb185c30a8a7ca64706b499153f79f0e12cc3db86ad07554fd635184b895a3186430a8ad0a7e73b7499f53f1888a110c4c04951807225429f7c9df0b82278a1ccc45d07312eee227834d17754fb6230928b0f1d4fae99c92ba845b19043e2822c93af094c01d49b7936e279438089d68197032c00751c786ca120c1ea50ed86ce43b23a8c7511ff915a62b491c6a7d3440c2448f5b0471468622e91a09347186430d861513454f9e222844713594f961a38c2aa3a711748e953e38d5212ca9f0c43108520eb21b6c4830ed60db29efc16d00752f7e08c811717bd4f4e04b8610a67311142218447130549b602b802b011543f67b2822e9c9b1904936822e9c031dbc3cf4c4186ca43f2617ce4d185e0a5c1578c40985f30bc1518e009c9b388463882951c994b262e9893292a71ab43ad495188ba00cc01b91ae91ef23dc4a985c112a1445e21b842d07592b5699c8ad4899b1334474c6830a890d0647483409b233b6c7df4a35a47210f24ffc40925912406190831d1b2123e632a91168683240447c834113e5240651a89ff069e2402474d3d311d14f76341867b0eb53bee2238efb0e1529261268a489677033c59d53db8c8211bc9ecc65d1eca08c206fc09b004e037a9ebc29d1ead4f5622f82070d0a45948ea4f93929a173c56749bd88ea2d8a477c46d1f264cfc4de434186820d144774ae58c32185c30a8ae4a6731704567526f8c8211bc93748ed87ea0fac47652b3a6724aca6a0cd69189607246a048f78b92173c57948e991d223dc1a688eaa7a70d441a5835313dd4f4631e8fb2a4a31c04228925091d30d0c1a388e891f30d241a088f8a79f4e1483a904aa79b002c0018182864711d410283229e232ef4788933ea44f2f34913922ca74318cc7dd878aa58705549bd9384877b114c3f888d116824b0c05393a086473b6c41f884b04560c8c1de53cba062469c10f43c3887a0f0c19a53c982d6089a9e3c63b03094ebe23993aea78b1abc3ae4fc98c6a3f2209dc13b0879) (ReplayFast.packedGroup 6 0x2e62a57c2db16c228b29c4c47f05b60cd41408465295e48641059388a95f119423f82db16323e64a5754e1888a3eca35bc64f0d6d52ce222885310aa3b6c3f8865f039a08528ffcb9d23fd3c263298f08a25f17648975455888252ca981c2092605415e011945498bf136462f46b7835a415a345c6b70d1535963208d64a993010ca704ba180522e8287ec5d721f94d563149354a3d311848f448b1857e22c2a04c63728114976350901884970e24125450b8a16532283fc71120fd0bf622482fc90534c7c92e441b90b620a21e1c47f07850ece20d83b2a303082c8c05359890e4d62508c267142125469f189509123110444853e98ca64fa25a2c69f16894bfe23992fea41311949044fa58c9e3e9417194f2aa47193ca79879a9c7b1ea4a7c8e3c87470e8c187552188de4a0a830c61914613b968308ee521e1547e29e857a8927124c32d4b5f8f4e2d7a8f1c4650e32478a968c0ad25a141f61f0907c8f6700743d9824699f3240467c50518096416c6f990511bc94eae23793ab209533e66748cf9063e33aa955c44525555476325879caa3715148dd52dfa5be4b722c3c5871099518639f9460aa2f14dc183491387f6244a9bfc14326fd4d7e235935f204935fe3268238995b35fc6568ca1aa2e328464e470b8c321c2aa67c343091d4c262229309265d51f642d88810cb951860a18ee0a8b7173ca6752fd8c7651f2647c641191d384697e82f905ee384297eccbb05ea333265accbf17c20a5465a4821a5fa208471b829518a150a62e7945a90430a9c1488c44883f235c46d882110ba0bfc20f8490a68b530ca304d8fa8524d146c782951af93cd61af83e31e6930160378c04909f0814323884eaa33377c2c78d56909f13a4427539988964e62650c2f519413e461bf8fcb03b23e426bfd5171afe0bcc6d1551785f20bdc6b943d588520f52906c3e3241954563b78f9caa271db4a73537587c64dd2060c0c101a6003aa88c083049e0b32897c757225d244e13b8f9691fb244c47e550f8c3626ae30c89aa86770cec52c8334aa1b317c62d550b8012000c06e4b3d967a08baa84c2bb261553f6004800329f9541e3ba861f106917de27e85f70aad3c4623683431e214aa6237834b2552323a8a6c4851ded14962928b2a8a4f190c25f852685c70b8c8a64a7988da522c53c4c0d981a451aa82c617284d540e0c785c91c9954062428101046953fe24294e4a9fb193482380fd046d53ee2e4865aa9f33eb43cd54f78e4a3eaa772c0f91dc953be22c862f233253bc24c54f58c7a533aa79c76d0ed21a1a5ccc5c9173153c69888007228553be42294df17ad52be16d8f61066a3c7ca57830aa9db192c3d5847d0f35217e326885ea9d73b6c32f54e9814e3b3aa73c64f0f2d53963268ef71dca08e299ed33d045d538e230878aa4833b6c7de4b5f8c9618b43cd8fad0f3915663179240860f18840aa855884e7005c14a804316be09ca181c303060e10f2a70c29b20b5519e02d946681730bdc05c54df813600bc77254dd9dc6536e2148224a9b30eac5e99362a9af18b43268467093246649488ef70472026c7724fad8d9e3eb2a6ac4171b312de616d8b791e65534e02e84c8a9a32f647f691888ebb1bbc3688686802700fc009875ca99f185432d4b6fa64a2dbc5a04f0989123c2287ec64921b91af632090fd0cb109be35e829904dd53366208772a9971ab43c754c98de2027c27954c789961a0427954c59efe000c87352cd82564b32a61d4c31836134460c54c389be13646dd52258c3e4892a60c02d096952fe1f19382a02f1d7c80b857a954f2a9c5228701153542b602a82c3215952f636682c326153da69d688548ec73da41fd8762a97704b498b4b23822e2c8aa5cc02900a6078404454b782723c24a5ac429093131c6222861b18e2085aa59c3f129114d5629c85d70af144c623e93548e070bd438143a5886e10b41d2512380722f4c898912296470aa41798b22819702fc0654f21818e3c82695cd51182e072469554b1926628341f88a1aa95f1aac52c5049800e4122753cea7295e307c14d8d8ea95f0ad414e8c12a95b0fbc1a68496a9570d34516513787fa44daa54c353092d529e2c78dcaa5070d4499f436386c6212a43fc101250521be43f886e96d31d945b450f9a1f2226aa52c447205d517e328945ea947192c3cb54a19f8e1782a4fc4830f39527632791f29203039c480549b8ca638f26d2c4571e4d24064808da49c7b1ea47d44e338f523f1a715c44f1c1d37ee6fd8e2b054a0aa41488e3c9c5738ac1498e32a93307cc0f385b8a92f187c29b814f2449396e2468db49c5738ac14b8e5aa72b463496051c588ae47149ca54958bd2150aa2fc10128bd524e205917aa92311b424a42138286029c109548f889e0bdc10b548d88fa3d3e3d48f4ea91704048785489a5823b7495d54878c361114a134521897e1482385c7a30e15124e7d88492a90b11943c64f659eca3ef2a41c61b11953d967b28658a903120c329823916b60f2c048541588ea5052441c17b0b0115669c288830ab1488616b80f5244151fea268d30844f18e40678226a8fb119c113511187f24442a3dc48924fd493631c924ca8f336ec2c78dc6a8ef36bc60b84db1b65508e26a8c1ea5fb3844703829b18693c3e2238f0e90ef111c97e45e990f617a2292c52510ee)) (q (ReplayFast.packedGroup 6 0xa7c3378373179203640bd4159808a37a405c8dd322aa064a05cc015008a37a483584d91bbd01160228ddf02b2135c1214045802a15dc6fa804501721a3401b856f0f6e458c90a8da909ea36046f782f5070209144058f85116622a495b870482b3365400a81590ade458c131c2711b0105666ca8015008a02e401b8ddf09c6135c6128dd300ae23ec86c8def1be61a2c45388ab021e20bc8618d5f03c20224a5d812b196236a467e82f7146d011600a8db7008a36048b181590ade0b146ef84e3184901166db8263184a09c40224263802a22c40c9c2711b2902e600a828f017236dc0ac8d81055e0a5c61288b11b290566358915681730a3c00a8037056e0ab41508c251b0236548a286b122c605c41314015802a36a201cd0591b2900560c98dd3002a37a401c84d71bbd00e605c8cfd064205646c08039002a37a469c90531bea4b3409582c50576450c6db8d951ede357a253c28f05661c0a0c9c32102b2360405c8cfd17261ac47ee8f8700a200e4966812b0a020b1404490a3032607e42d785390ae642d2190c1591b0202e467e80151bd22e4c61283211ba6138c8b18f871bbe159c280916129a50c86612801509b637a20acc0b919fa005469c802102b2309406f8d951bd2136c4638dd282b3037c6ca8de9055205647c288a9118e0c846e9415985522ca47cf943519620b9c6f7851b209d02e605c8d8101be365400a8de9055234e401081591bde50d47c288a9002a37a412183218d221ae436e41598172360406f8d95002a37a469c802102b20c846f986d3062e0aa434886a90a3232c408b809516520bcc3d9880f09ea1f2c25b8003005a0a241468c2505aa01041e38d5e86af50d417a835682b3037c6ca8b2319620564121d0591ba5056635c82a90d2214646f792b1286902e669c86b10172006c8708cb081731ac401c8b9302b2309405c82bb00aa1f541218f008173056461286b1002a37a46ca8bd9102a1f3c47d8f8721c237bc27a8cb1022e025405c41598d6200e400a8de91a722e4c0ac81c903ae357c6ef84db2a5a374c2ce91968487374c369824282b30ad4a6880459b2a416426d8dd2802b34e40ac8cfd1b5201146e990b3184a005408c91551b2a037c14d8d8100723dfc8b180610a8e357c0e4813316ce01046db87c9058e1f848649386808b36a40ac8cfd1a724574658801b094e36543608f87008a3602360c4a71b2a45746588095022e1a8c27a850f1bde02e43e9880f0a3e37cc7ed828f057a403c6c044a7a2ba32c435186c501be36045928f871bde13d417b87d1051e3f6c121c51f1be5056669c824300b2014402d8d5f184a36541388d811b52005409981c9007a000c14d91630a8e129c6db82c721024e1c36383731be605643f1905a848734e45c982431b02456c6ca8da90dce0b241638c251b6e129e00a84a722ba32c408d8a330d811c0ea218db68d6b0b2437342439a7209c46ca8da922ba45446588dd3008b0bcc010908f184a0a9c08d8045116e0b046db84a70485144e0998b6c894f076c0ea8ddf20d634e2138c0df1b51064e2ec94d281bf064c6128fd31ba642cc6f486bb0d220a4406f943319f9037e0c98c251fa6374c86c8df301be371c47d8def0dda42cc0168057052208fc13392cd0256410416787c70112428c341867b03da079c7ee84b71abe14e482890b50e06205206fc193184a09c467e812b04e233f40128193184a3f4c6e9829122a243646f480df1f3e201c08790511abe137489d8dde81bf0b9c17a82f31bde32c428a80de84e33f4c6e98193184a015c11f826704e232c401384a702263dfc6f487c709ba377a253c025032630941388cb100920c7407384a71fa6374c02b829104ce4364a5d812d1be60ce482d88151f0a50d445c8def05ce145448180e1095224147e490a284e301240c98c251fa6374c1489195100e043c82d90d91be5064e7e98dd3002e144c6e386b51bd21b2c26f8ddf1efa45446af8cfd04e204640c98cb08d6b144c2708dc68a27010c7e98dd30522144c6f486b520b62f646f9917d19f91ad600b88151f0a2ca4a1a8cb10a3237ba289cfd3214e374a138cfd31ba60a4413894351bde13846f48fd3028e374a138c31d00862e4c403810f20b609c46f986b509be377c7d384c722c250c4289852a8327009418e8291232a02540c988068d831b046f94fd38522013c9b38fd3184a13546e3915d19620bcc08d86c1162e37ca7e9d3670d8a013c1488fd31b8e009434e84d11bbe54d48218db7219a20547c29141286a22e48a78cb11bde0b9c6fa851521563baa866c2711eea423418b8cfd1abe014486691429fa74d9c351804f052223ec8ae8def1962403c403810f20b63f4c6f953679bd21b14148823f04ce136c26984d7184a371c6ef953526ce00b43e38b2900a2201c67e810f1ee94d9e6f4823f04ce32c426d84d309ae30946e38ddf2a6a009c28887c72a164d9c8b8863508c615bc24c55379dd637d2a9ac6c5052204b40958cb119fa0bcc00e8f750fa250e440a84f51b8e3e148748f9f1bd117ee31184e90bf554ce00184c89f4f027c2828fa6aa63081c32785390a123f22a97c6a10d3e1e1aa6dc237046a17f4a6d552d896e12e4286c50d0a0254ae2ad8610a2730e7c89c5529800e000c0e0514580564512a22c4a3058a5112a93c20b24322c62a92c54310f6) (ReplayFast.packedGroup 6 0x3d2630c922b1e921972822c46f0686410e9f98fbc848709748dc8242967f189c3f788cf291e2cfa267c6d5099d3ffe3278ffea00b193c29c86330f0e1e343a98fff885210bca9192970f393ff604281fa9fe31ab42594fbb8f4212827adc6331f761e1a267c4cf1eb63f7e02e84249fb74eec9ba4fd381fa3b8a7e8c6330f161e1c21587130e1a1dbca8a8ffd216d3e8622281970c8a2cf27cfc4830ed61e7a7bec53f2485382e88185390ca6382c2124f6f81064ba403e800e847b19440db823c9e47030c06a800e9e031e447d64ee589123b926efc22324c210ac21480c70176377a18ad24d019e18e49da815b06293bc623191ec9c7b0dfc6d84e0ba2fa16f244ec63f113938162448771260137d695a8f449be715040d881611c1537a60cf81a91e41377e94980fd208e08d26c0c0fd29b515562aa8fdf0f010c56112842901fa08d4a6e81a31b02411a07ec0fd0629374e24281050469371e6db84810c6a08d477181af0c0e3c843d98d949b6f03f493e43b387660f025ddcbbb21e136a630c87a30cb536560b1909a9b03181c3d94bbb81fa2eea437d0631e723894a6f90f08aaf13f443785569abf1b745ae87869a730eec8224cfd8c5a1eb43364cb18b761b7a633d0f122fa4fa2612c7a7249d2eee07c816324992e4e46887f1264a518477842718c9209c25b6cf63001e12c42bd4b678ad21e1a5a8c7571e312ca626384c90cf6000c25b4af5896e4d52579c5b50daa4102551c4b50966000c89944fb89f621bc2aa4a37aa6612d2519c44507e2431c7d74a11886a10bc5af4941890e2d7a482c3eb2611240e0c88890918f18bc2318ecf29be126245cc36507fa3f4245bc87d0aad22d622392ba91631dc42dc48ab8f5619b2454c467114f120c5af47e381de03b44e24273877609ca3ead3650eae42ba3e9c5cf1eaa489446c85f11102516a3e7cdad1b66134c6d747cd8f9a0f9c1f58a988f9b25041f1894c8f93173457947c78c5a1e3a3d9cf2121ee02923c2c15b1e411cf65518af50e862c12381c64d036a08e2372c62d0dba1e343c3842908c21ab4802917e8dbb143c9f142bd8f460af236cc207296e18422f4cbaf0b9e17a2369c47d08b618dc71e46c185c2029235cc4311e451ac62438f328d2b04b4013805120022e7ca5d4049863a0124136468b87121a2a346c72f22151a2e97d8248824f049c98e42bb85764512337c04b20dd0f461e8878a8b5f10ac3c2873c83bb17140ee459d839a075c60545138aa2008428945838d8600522b3cfc10829152670285491ca20a5463d4549855e0a5c621451b88be2cea253c44127550c861f78bba859f02543d942bd8c824aa215bc61923ca3d5214fc45d18810a1e243951c84e314e42eb85b684c709447ff424b83a6073c60e424397a600d42bf41939e96319a0acc28721961e5a06fc257247100e6169802b059d006609980470f6100566d48039003237a400a8dc709c230942698dd300ae13740ac8dde807300646f480151b8e134c6e981930d1e22b400c8de9002a371c2708c2509a6374c01c8d811b5200ac86c805709ba377c06f85a31abe41446ca86d905764104a848b35011a44dca57911c81bf00646f480151b8e138461284d32146374a01cc2431b6e00546e380191bd2134c6e9819309ba377c2708c2501be07a40f78d5f1a723f2c403810f211a00e206fc0151b8e00646f484d31ba613846128057297632c46d480191bd200546e384e1184a134c6e990d91be61a3c06f4243803237a400a8dc709c230942698dd321b237cc02b84dd1bbe1a3c0f994bb1b5232c48df8d8101bf450406f82f31016365441786d9146e410467e4201a8ca08e20edd05905a5064e00c8de90d7600e20acc2a9094e00ac6c040b986d6491a022c1e929e100663738019184a01140c98d94803301146ca80151b8e00646db84d51ba636a406f8d810d4a1b9200cc0151b8e00640228d9509aa137c6e98ddf210645446af8da916ce33f2022c0151b8e1b34022828f05860af41608c251b0236a46db801909aa137c6e98ddf210645446af8cfd039e46243e48f85229e54da022cda9008a076c61280151b8e046405c8cfc808b090c0ed8c25002a371c0228d39004636a40ac8cfd0496219c3e69189054e13546c082011ba5092e6d486cd049643fc6f7424b83b630940ac8cfd007e090c0228d390d9a00546e38b930d2a41346fa90571fe213e426a8d811962374c0188063224905660ed81588487076c61280451a7207540e48db71f42357a0edc0451a721b345c9912b1b02076c658824319fa43fc6f78da905f200546e384f9004615243e9880f209a092c6fa424383b632c400a8dc7172644ac6c0869d0d9a011469c8ecd1b5237cc87f8def09f2422445a8865209a415c6fa41db80aa2d42022c045184a090c00a84d51b8d056661280151b8e02e68a884d51ba501168568ddf002a371c2688242802b02e461280451bd200548478d94802b36a40ac8015008a37a48358ddf017230940ed8583289e16e46af80df1b0245646db82991421076e0228de9017230940c9c2c904c5056605c8c25216601146f440b9808a37a40ac8d5f0172454c6e94159802a01146f4906b1bbe056426c8dd282b300540228de920d605646c0915900ce061c0fe8ddf1b6e076c35180371efe455487385770972002c6ca8df50a8e))) (q (q (ReplayFast.packedGroup 6 0x41d2abbc08105a155d626d8dd6aae7226cab8c63f0cb546d630b91b4aac3190430b95610cb955be2e989288df31be4279425ba4324b84188830f05be3fe412d8686a4874a2c92146f98df210f2ab6c63f2ad943e60e590f8aa7300dca9c40c19ff203027d0c4731f411a5634a904e8fab11843ea45fb8eea17eaa59c61b296555b630b865caaa747e4aa9533788964cda1cbc45d072d53d62e094f4aad71a7c79854978b8a525a82bd4611605049e028812696c30b6c5b0491388fe244a34cc69920ad02de08980b686470f8c191441b8886106a20fc443083d2cf62378b3c9f230ab47c846598c3619629e3c467278d2706236846f138155a6236846f138929e62358a78aacf18642238492aacb186c2228492aaab0facaaa5075829641d2ab1c46125161e2a7b2c6411ec955869208898aabf3f04561555d85ba0b7c2794ab1956248ac5254baf88ea2eba8dacf4924561c042f991b4aab711741aa4939868624e280fc347203d55662368343267d555e32a852aaaab11149c14cd399a613e474154b7819202f4a5b4e0b805204ba6f9c6511be6382c06380bb01fa06dc11b45f98eea1d0c1f3835f029e17e2705c6511be605cc6c081b701fa382a0b9c45f02e6087aaa9ca7b068a294a8fcc351069628f2771c63f1e91382e771843323f253725aac11b182d0996132803500624bf224ec64f093a1dc45aa4abf83721dc4705435591a22afa14cc29906a916ce36585b2aaa3039c0c3822caa9f05fc69b51fb9b3e363414d8c1c957f47ec55f4bb79f0e2edc186554d8d9a4b82aa5c631095e15eaaa4c5110d65551e35383ac867b2ddc19e500185b6115c8004b5586620f6a05bc145016e1bf45aa55459b1a367c14c8db0916306b4458554386922a3277ec69f1df916d62ff85fd0b694ebe83b93ae87471c641d18f18aa83193c24e4355863a0ed41aa8048aa7f0934a9ec3a51e1954ee29c95372a6a0222a9ccf2b0aee1e3aa9bc02d005215ea9d7d3af0e5554d6029805723e554ce16985bb020d456e126915aaa3b0c44355871a836741648de83da817306cc05c410785a6041c1665509823233baa3fccfb1b4e046461149558ba62552800cf3f20020c32987cdd71b1a0a746cf4f058e223c120e7c1cf17ed070e0e18bf7182e076460e51098cf64422933c2db2656022c015930ea35b51fc6ee85531b7904de10581369cf346b41874d1f849a499c78649558caa255263cce7918f2046468f46ab86221aac18540c1801e030405254f18c32185c541533786be052c99b546195b61e8c583545ba8c237aa5d7c0f5275521eea2d887b175d44be319912e937f03b407789be9e0b11747825423a8462d6aa6dcdd729a336f42698dca92a312cc3568950a0ff1e4483f54cd8eb24a4aa5fc5390b66018482a54bb86960d4c5015465a8ca216aa5bc1b720c552be36585b8a93718dc9f654958b9a268283fd07f29e552461a59490a90f42dc7d24c718c3631c2a3bc61b0c2a267aa32c8811d8946568ca89ec9333186430d89989327186c30a8992a8c3134c6ea45b78b6e16cc0d590d695e72bcc878503fa2c60c3a579c1a70ca22bcc81f54438caa14c2a19c61b0c2e2672a18cacb015a265aa11c5a520c540060189000a823226c450885d0705500e2e99494a7d300b479553d9a7b24fa42699422a7d337342708c1aa7b336ec6df84db18314d061059340a78700b401b81f6a77751dc01687cea48f491c062800ea75f0b7c188507b85b641ea9d5c64127b109ce361869d04e52a5635782d08deb1bd405184f28f9b2a543e68aaea74f2ddc3ce537586962a3254ac7cd15294d9e3d78fc1082236e254ac94907e22a529aecac707d6256a9abca9915be1d0c56752b7a56e3f2289ac5ff22694c0648b89210e86242a97dc5e71bc14ade905903c872f10dc1cb52b186ca0f7a388c7170e221a1a923d247001d4a5e7fc80a48fa7053c3e95293895e506a923cff920d147e630080a49e6741648be8f32a37700342a091baa3db1104a5f51938356464a8f2c1ab0b6a015c0fb51d586d64e9a8dfc6150c2e2b8a8cac9df0e8627328c9c1a1001d46268de85b6991f46f482a47c58c821f14647515b874a47e41d55159849a3c34187878324cd060600580030301455e24294d6a2ab21ec762514f821a33ea1c1c44707064aea1e6c3cd0e724d5a100c19d02b608028a2d125282544ee9ad8b76a26f112c10b51338c561994308512b805a07fa892c4632785442e91a861097631c045314abf8fe22ec23fdc7fb1f791a163af8da687671a0c342872b22050ca61d9822b0eca200476d94a3104e214c3928328876711bc1f5818d045620043ff8edb104e210c42983b293c72afc0c689e2a1ef093476847b18f62201a826d04d09714336231906a8a4b191c0768524a19711cc864c18d029a41d2765cecb168142be34f8cb0a15b45c43db8ef49747372420ec66b1b790416082935c865310741944825869611b416b88251745423e2f29402a11b10145905089a3aa5332843c3eb23250af622382bc98e331c4a43811727b5420e47b85e11b3d42061348e3e9a0f0d246834bc78912082422d949b0f522f1c8b4908716b50e460a18390a0df1214a08914ca0d718bc8cc8499005e1c0e240870301363bda18cc7fd0ffe1ee44218318a0a711945af5051a75e3efa826c0070a89) (ReplayFast.packedGroup 6 0x252449983e9210124162368af7120a2b0a967d5570916195482b851b160e11b430c93390c7e50ec7da433d9f1613b419e51698f46256288fc34312fd3dce1a18a6a9c0b11b40a6930925560fac1a18a4e9b1f0d0c1a393bf13f528867d98d8f144106e624493332a8238143b881b925620fec76642fb88860d0c17d4e2785ba41a22dec23d036e16f42a080fc9c173ed422289a892771e849a148418b1e375241cca6d250a26b23dcc655220a17946f0444986aa226a18dc44312750c6630d94e0845708140c6831904560c7418d8840878b00bc705438d84120f147b9843c860311bc9ca42eb840a11cc3ba904b0ffa1fc43dc82eb168104ee104848901ca2d6c878813b20c508663138775089202d4180922b119e236442587c304310a8e1af844910aa0a8c41c838c9c0f49840b5945696db18c45b643018e0202d4180922a85e311649e542a38eea214c42a884b11a20bc214bc297186a389c1518e06a1d710ac875414188560502729c0070006071263ec469087904ee8b4813a852f31f414b82af188931f6729829518f93fbe6ec8c2103ae34d25fbcd311a4607445fb4d41806e12da692cc731d720a8c7274b4b800a2d2a5abc1351fdd16766a0859d1a4a07445fe4b398192447a3c4d329049a11943c6878916ae2e5c2fe86030e9e4b3c3ce879b0d9e1a1a304c6030c1253e459c5597800605eaacad55d0c21521e31293988bbf177c0fc53ff8352067c90c53fd80be07f29b0c1f5010a4d829bcd54709954a3e07d928e87ab10ac1ea436b86d6057c9034a01869a0d0c5004fa5810a3bca5e3c79127fa42da2dbcbc721e10e2e2ec85390716193c7d294870ed216da8c0c63712260fec9b782e327fd3f468c0937903791d4e3b2940c85fb11ac221848f05fa21523a6c7531fa21c34389874d216e5452ac9c7a11d850bf6101814b06be0bf252cc4611f5a1e3452c8f96ab0b18dc1fe836505c64ffc91f936f12250b8e23084870eaa0b8a3a9d0651fa23d6c3a987292a2954f638682e49f3f45e47cf529389de003a7bed2930e1a1c4ca4394f30e9e3df2949c63727fe4194a4d87550e523e921c7c1431ea10e2e3a9929285fb20e43f8821504220e2c1c785ed05f20bbc17e42e38e9e1dbc85b8f9705c60a0c94555118dce36ca3b7c6371e020b8c3b7536f8e1a1c4c3b74d918e26526a41ec2d72ab22ccc9b745f590a617d46c8482b90560f7a132c4670c7620f4132529b886247fe21b8369067542268448fbc82db0b6c0b691fe9b03177c0fd421f85b64a6a060c0cd01fa36040d180c082db118c89280cd043e05b40ad94b0a8af37a40fa53ed817a48648c9807903f94e2612882d4a69f119416d830d1e3e121c95f8259168e1ca439392ef0c064fb294dd50110fe1214080819d03464d3c90c816ca2b709dc9748b610806456a8f3c7af1d85396e72d8da2a3ab01e40074ec38ca61224761515b81fe03eca88800e84b7121c16d8465271203fca9391d51f32096c14187290d611d1e3a38fbc82db0214097415d82ba05b400751598bb214e494d50dd88064cea783c24d081254f268fc5d921b9084e2328409042524f61d5878306251b862dd958b0dc124e649c894a925b11845af45218c8613a4290492b925a0fa4495492d925a0fbc49e481f8c5215f2401d219061d1e061f48948883709347868d1f28ae0e921b0c76f174d0c2618482d085ff10b417091e6844b04243a44161ab0a131a079c45f20260584790822481671dd41028f690e020d0c16b844708da1ff476d8803103e23443dc885308360bfc9b7878106c23c1c07980f101661a6c3dd83e9101e09227b4c46d07c60d7c7b48f0684274564109915aab230f8c7d0558f8c4a3a52ac6c46512810e661cc9372ab17119438a86a10f1d56266cf8da109ba366aac2d4d32a8d475616d847f23a934a6694854f1b3d543662e8e8b2a19551e36890590671544e392951296272c4c36b94a29cf339e421b954696df04cc5b7558387c222d2a7dc20708c641eaa50d4a11aad1fce0c787f2a99f0fcc3f9541987ce1fce3f98fae9ee756241724db790521bd4ac184f28d171a6c3454173a0c636dc87881af1e4205cc07e43a78c324eca181d3650eae1bcc1d383031ee5371e6e387eea21f0b8400750899dba3c1e221846d299d371e4428f068cef422421b86769aa350645de47f382961fca5dac7cd082235420b1cdb71b8e03e45da8d9502c610ac0638f21036a481a48fc34b123d436e31e94fa8dc7554c371500b88c60334ac247d588e20f021fcc3f9221d106620c8b2a82ef0d940bb90db20160fec3ea5589a2d2560aac3d41d15f1561683190f12a52444c10f5583a6b6440aa0bd417158509fe1b2848307f609faac0d0f913a555fe07e842484ff09fc7c649bd81ea26f213ec0cd07f6093478683a505ba4ab403d827d242d55f65ee9082a9530fd4a5443a9886e10b41d45503849a347c10983aaa69f04049a79500a1f311d4a814b3f90a62cfc99f508788de421a0e9c4450c36190423781d30cb6124c87c8e4ca53718cc94d9004aaf70d442219504aaf326e438089ea9fe711fc7f954b388c6033478f871b08c60b6c06686aaa96303ec505c0ff001d198607f8279067107661a68a0a83a711140ec94b325761fbc0e994ea83b3198422294b303b24aea815d4b107e640aa83ac18d08e6)) (q (ReplayFast.packedGroup 6 0x172424184610b0a17841728b89188216443d0878d26de1c347e887988b2343e45cc911f13250f662c281bf05ca3f1c3d0890521f2063c30d8d4f0607447c4cb42e58b0a195447b85e12106355c0c7893882ef05741098a8d089205dc113c48306ca11842c2865521062dfc319936518821bcc8b282e519d6002400681bd044e3c049b7890107920c0a113cd4f06ca00541ec92b10b1e0fec59a8d9c82ef2a340ae8449042616140df892912d6353a04ec46104262a340ae82070c761fac0bb87a1179a48b43aa874f044e120c620809d0de64bf4a8a83a114b1089e2c286550f423f1c2f088f7037e089c6ab43bd9c9a089e0cb8ac282ef057410985850fce2a343f583bd2aae11842c2817711ee120c11385910bd618544a745eb8b0a23dc4de4591828611d431e858521f2063c2f5933d0b220f843b2914b1db23e5a1dec15d04260ef4546490592724ea44a443bd8b0a06fc32a8bdd11ee178442389391ad2065c4a18945077a24d2423c47524e62daa3f3c6e30fcd1fae2c284490fcf1954abe46598c3626f2109c2131186084c1d3865928851e8e32087a31352432456147a38f4226b4563814d0c8206347ae933c8cb32a34aab88370c82255c7de8edb113226a42e986588f13505c4ab475d868a40823a0c07f23a90d5622e84471136228483e835486c755941f083628e7705c42ec92f28e2f186430d89668e13186c30a89608ddb274c3d189ea8dd7417432f45e98c32185457c441b8c3218544f04213951a05741098afd13d2555c32a905708c21e8431b8b37094a1c34534943b2ac6544c9104213951a0e9ca2185e904262b6c4d484450c3611d47de87fd1db61fc44298e95257a125405383e1160e50ec20d83a284270e9c54694430bd22b6c4d481d30c36111423a89571f7a41143fe8edb14d21fc44298213074612520cdc1c703361ed43f346e1aab226ea369c2b51bd517a628d95568893274c1a189b8874f05744f4436388ba11246d442ed86ca117c0b4923d1bd24d820cac46f088e190410286190eea1704a7a902f2ace393444c889b069a065c0ca88d107ee1c2c1d388470e820bb41b145bd8462133e0238b6f0429084e20480850426540c90b8b210f121d3caa643bd88861854817438f8c32529213fc777049a0a3c17384f516a21c642f08dd91af61a5c122880b11661c2437586ed293609fc6ed86d1037e1e44a8c8dca871b115c23b415d82ba2a321b8c987250a28f219ec73b06e105760ae8aa4863f0364aab431385a600e48a141b9899e43d4881415d83721224792815d15b506e6244815d28860cf422e81b915b63b5c76a849b12ae418c2448653263e070409e8f8f2a52402c94a82090caa555c18986310c22423c89c85031e810c4e32a88f70bc226a4a148d8d1b3e0c7c6ed8aab261e28920dcc45d21e203e48318653091208246f99557037216f4a5b831325461b4c94a8ed709362ce41f0871720fe4c6c881917912ae2ce4aab87170eba095c22e830b086e1e840c3838d1f1605e42589093007616fc03389a91fae077c51883bd0fd50e3632a875b075a2d5c01489550bce317219ec95709120cf41c784551dae3b5487880f90912194c98f90632a520e34772923920450e3e19e955721e203e483186530912082432a838f0dc217a4230890526ca54f462045e98caa1ebc3dc438f867a0e3caab90f101f2418c32984890412195437085e908c218dc48283651f3e06bc6899314920b18dc230931f041254a4414920f14690e3e43790f101f21224329931f071d0cf687880f90912194c104955725460cf422a89050c623e2c29c81790962344c2c0839509352416aab86530da6122422a8df31f7626a431f8af710f62c1a19ec1b92aae37cc32a8ab1120a1ebc19e4ab18caa1b847c9899315622652189c6552aae0c4c3d785bc867b194c244820901ca2d6c19e913a8dc31e8437090569563295431f865b11361fc47158ace8bd3265456e85e915992aae2dd9098944317044d0493d95622aaa49dc8d10fe2114c5a093250efe029c0a186fd29b104ee234813a81833bc4604912502b61804060415d82ba2a92482c65104124d942818f8a8dc311849a1415d82ba2a3233bc347126116f6068845d16b6039436793ae871f05cc956865309124c7c8319529247243c422f8bdd27aa0e34959415d88da510c24486530cee21bc1c7947b1dda43c4831931f252a03e40ce815d208e01fc761863f0f4216f490c8f0704ae0e8c9ef893d25ae1b84a198e0a8dc318dc25886e128ee24144ba9495185d24162228a208b7b18fc2368d8f27e226a430d8fb4871f555c33b838f10de1184236848b01a224ec78c87190eae4bd4a3b831311ee18fc1d18319124a269c4ba90db1f62407a1d1c34714590c4e78c80d10e324bd41d1875508c24d0c3298489037241fc20a831322050e8e06883a28627034438c84610626095c8f193af05ba1b442de438faaae19dc43793f108c224ec1c789a908da186c245943b220a4f4457e438f8cee118449d886f0ca608240dc89a9071e38144ab438f88da18dc2458af728761d5c9b285392556141c1c74677891619548f39557259e1174244848b041219543d7905701ca2d6c367867716b6039436780d101b2194c244848b041206e43b4833d252a1c4497a8415265224144c8897507d64202994c48b082a) (ReplayFast.packedGroup 6 0x25d494288f482f30d3447f401b80360dcc04e95572886034624392bf08ba03440bc8b1920f505e622e82db01a202fc13e83110d560b8c0074177830e2da2098c7f12ae501064c783a51495006eaab801b0f420c0c1b9809d0caa01048e4895720ae27a42308fc7094a18dc35e870d2ac63df439485e12a2a06fc6ab818f031a2af2020c5d312ad006e02087b928860dcc04e80bf003616fc4aa863102ee14e4a668131045a01ec0bc81650af62e542809462845b1b9c964808d00aa1c22098d4430a36006c02089551f8e543c181956f1b560dcc04e8c27026202fc14180e701fe08b40bc818721d90a0e613812f0a22137c6e441318dce1b4c964401b850601043dc86550606510c28d8373013a472497d85390c6237846d58b95017e0c5c095812d19fe32cc04a831f051e01ec0bc813121da05947c085a50b3634ec6ea875109da140400d8fb90b02365c3ac827b0d0d0c7e3738deb063e0a741548d970576360a18fc97313d224c40e98a1885070dcc04e944300821ee46f0865523924bec18f80ff184e18c46d58b95017e0a0c0bc90ed1f02166c6ea850109aa3722141c7b91f820a0a18fcc270c622e5409785050a2245846e4829189aa3752141c4151b720ac45164041a8860c0c1b9809d0caa0104148847f06ca3b543d7846126ca1d5ca048f7d23021c349b78bc70ea21a1c14192b1209209841d6911306710a460208373013a510c32a82910f5e121c230875728123df45e38303037e43b41b9809d0caa0c7c88285e50dce1054a248a2c852301041b9809d060619548948291220a1794373832d1bae12bc0b094d0817f0b8407d84ef017e0292196d129037e17943738d57065a289c509819713650cb63d18d9e85c703fc8ff429186e6027432a82e322520a42171c0410a7218c41b9809d0caa3df43d78ff705c61d6425786e71ea20e7435986fd028a140ca31431fa51e19840bcc0cb001e12c40bc808113ad0b8e376836f0ea219da148cf7d0f5d01064aa865528860c0c1b9809d0e2e17845c480411daa1ebc23086bd0ede0b8c8c0829085c70d9423f846120e63fcc141832d23ee3f64302924285230b8c23086bd0ede0d9423f83b10a360c5c1b992b11b1a41241308fc51af634c41d680210f06376434b824b225a3072125c043052a460c1364041a886195438b85e106e6027414891290f5e1af402092a104960204a5e84b929b5092e9508dcb04f6307436f9574808319541b9809d21060a3c2f08303037e355c08983171b1a092c0208c1d00f60b2c04082c50992375c25c8d7b1b964f5c6de8691004a460a020c0410cde532400a87911bb501061b9881510363e143e580411a620e741d08d7b1bba1a6c00b824884970dcc04e865522521ebc23084870bc22e2418f843d05c241cc18181bf1aae36346d88337049601ec007812b06720d8c3c881ce84970ed412589468523510c38b851b0caa17841818799134655c4841889b0fe21e2414887a90cf61bca3d4d1490f47375c15482b51af6463c60e42919b1a4c3c8fd8291179635ea3ccc3030f521af420a86550bc206fc6ab87991e9645246e58dd709b6134c60e8dbd00aa29c23cccdb12a8a44fc6c647898c7e288c4b9893310f638ac4fe47178606510c28d8373013a3df432a87af22523b5437686f38caa1b9c2f386f31b3e375c98782b526163072384cfd7231e3a9a379c9a30f1226ca1b7c4870f221da41b746ed8e521db489846bd8cf619f46c84677a16e44c21a7c34f14d117ae03d827900c917a662e950d1d16317c634459185620ad46d9436fa21a484a0e7c36f216d072e0e581ce84a7094c98343d9a21e4d221d2c44f0c3608521c7d0f1020214ba1b1c7550e9e4a2c85b935285c718dc1b282e3247d0cde129936b07490c7e21b8369216e0cda18dccad1d4e27ea181c373013a0b96a459442857b0cc497191ee84ff1f6413a427d85b611744da422780c206e20bbc5391ebd02764ab81770f42027422a911104262a340ae809d02ee09f44f4818f0b9211541138bdd08ea26a430d86bc844f11f4aab8585037e063c23a85c90caa178457b8227106e1e8a13ec15d042616140df817713d2063c3d085c90caa5282113c10d01ea338a0bbc213151a05742e4884713d10276109863d0b0a2a340ae809d02ee089c181894b08da09f44918959220a0d8a13ec94b08da0c0c5ee892712b217a44a782bd0b8223841c78e4d0cee065c13e8ac2844f195482b8227063e09fc87c81d3135509fe236871721b6258c1aa89ea844f0c7c4cc958082ef255c04e82130b0a2a340ae86550b920c7caab8b51166e3c6413f87a10e7e05dca3b90f882ef1c2486d889b11421fc443e885d02ee407c4ae932f136105de4af926513a102761098a8d02ba0274113817712720c0c4a5846d267212544298edb1f7a249a0bbc2270caa415c0bb86190c361c5c4cc89831ee611d49f992c082ef43e40bb422785ca089c181d1691295089e49c822708ea252c1818bdd129d02ce059904a860718f430a85c11f660e3c18d42e5844e19545ee905708ea2dac76d889910a643e4a7a861915a255645304227924e1bb40bb8bdd083505de22490db1142217447789d2813b057404e8213151a05dc1ec8475044e24e45b58edb11320b947e387a117320c0a172c4750caa0f64113893916d63b6c44c95570c6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e023814902a6122ca3d948b0162032a0a9c04728f62bc40a4804715b6522c0ae906328f6089c0c38eed150a11b431e8203157229741f183431ed255944488589170d05264d08047a9160574a3d89a9270a1fc444d94f50292011cab68ae88293522c0ae93850fe22154776947b113653d456991ed14ee556452640fb87c62642078c0011315032e0ae8ae304063bb456685b715f6032c1ec8a8715760b5c23882188197227452f40b395fa18f4000898b056e26b2058caf7008f2f0402385b702ba055405887c902ba2bfc91285f1056d02c6023815d1d8617040aa8537244a221a054d11f1309011e18195010202068c0ce80cb025d00060008373008e0e9a000c0010162543c05440b181662dcc00d40a9808e01065d78a8c80030dcc02382130082171c0004041803602cc5b980fb26ca1bf43ab8461008e2a3423a820502e217b430d899713020b5caac8343088620f4429884b047e4c12000c373003602cc5b980fb23d2011c54684750a8e084c31e81c716c6196c72680f11132226c45081971db61fc442e80a92ab2263c020940501620002054c01b01662dcc8f480a912f103ee71980b386e6011c109863d0b0a0574546814901664fbc20d865b1142217407d86e113a903ee461801a8167052412a8373008e084c2c28a8d003603ec0a9833b03f6140c1ec85c115aa05a4926819b15f62b8c0598aba83f7054c07d8373008e2a3423a814904aa084c31e801b038e196c726889b1142065c468885d03f626844d68981032a265a0fdc169249a066c49e955914a103ee1b980470426171c1b9801b02920cec0238a8d08ea095410985850caa39340c3819701f605a48b6899082a70dcc00d8149067609540238213151a07ec0a9433b8c26268a0fdc5850a060f6447c85c122323594571414986e6011c0ae814904aa006c92a8964829309540238a8d003607ec92a81490c2a264c822897c82930dcc02382130b0a095400d92550a06052217dd55916660bea12ac373008e05744f48373008e084c2e380a883f74dc400d4153808e05264de8a8c81f7101c2ef40a9808e1964546404789da02a400d8b73135202a41b9801b16e603ec023814923d20ff40a993390c82151c0e3861b03f6196c2df8b0704aa0d8a0fdd33911361fc419d41539302129499c846f0c820dcc00d81710a8e071c0a9865b0b7e4a9c39f8a6d0efa09540fd88ce82a7129499c846f0c82226444d8edb0fe2197c11884cf14d90526023846f029203ec1b9801b01522dcc2a381c702a64ce4534836510a6215476d87f106762b0c82589a486770d8c5834153808e11bc0a480fb003602a4a218b730c8205c431984610eae4d9419d85bf02a60d9442d88810cb60d9e30d89a886cb52ac99f41538c82054c275865a8677121c2bf857d17a61aa4302860d0a76445c1d690b70f3e4d6c1e6871f0d7202fc44a80ff2471054e44c8edb02a5011e00d80a916e648ec320804723d2266432e80a9003648ec5b980fb008e47a41fe8a551332226c4688adf280e1cfc915899512762b22023c149003602a45b9923b0c82265c30d833a800308c41178047026600020a4c0fb06e6006c0548b730a8e071c2ec912f0e76052499c8a69160e09544d483638c3211bc3208b3f03f707eca754255803605c43f887f910aa236c9f5870b07c20d8a0a4c373003602a45b9923b225e266429c85d90c8205c42a381c714aa2b7c2288149119e236476d87c3155a2654239822f03f73b6c2de4149a80e48ac39f90b5159103ee00d80a928862dcc91d864102e21024042814904aa03ec1b3846f14d20d945838da90b7e07ec0c3865f1db6152a1b2c46f113622843f888d110ba4cfc58386192766523c4d440fb88120d9413b92e924464efc00780fb20690d9e4cc86410677197444c8edb155a412c5694255881205c43ab936517560ebc97b83a908620da41b38255216e0cec9478a0a8293006ca218085081202a45b981710bb244bc0a481fb030e141c237865f1db629a4583854b967e26a2283c01b247602a45b9912f0a0e19044cc865c8a0f190444c8edb0cbe08bc2398aac89d7186c4c0444f88de412c0cb8edb1c9a214ca9088f8877b3b74a9043b588de0ef2176c5c115ed0b9622183512a0a2baa054c01b015205a432a9443249a14aa0cdc3fd05d905de30c861514c102a60548a6882a7293c8258a6481530b9405489e8829311fc28340a993522bdc1da861b02a6190405485c115fa3df45759275177902a6638846f089e186c320801b0cb640bc93784931c9a226444d834d008e0f8476d88850fe25014a008bbd016202a40a18149123a05dc8258afd1efa2baa0bbc1870caa066c2758ae7156605dc50e44ebab0a284c0428d80833716140cd41538b4a29a200cc46f08a61904102865b24de393444d87f111a2085410b84cf0efa1dfc0a980950d26152c00c9507115e13ac27487048b4b0b944f48b070b4a268c4d484510c82196c44d87f111a21dfca47902f076916962e68af68a0f09dc991417786ca244c0bb8ba88a0728844d343d987b22992276c2e513d10ed61da8ada894b186430d898287b3170452f43b5a476006a1b7c34d284d0d8e39f92a6866f156c283417986a605e2196c19716790c7e019920a860754040d1819d10fe0404242807f010a0f62171c83912410a0e0f49062845b) (ReplayFast.packedGroup 6 0x6b459e83e3158d05e6518861708860dba0b4c6411e922aa2023c0a9017e011c77189ec815302a405f8617000209949148e251e72050c053878502f206540b486410886509c32e834d114221748f68abb1f9e28920cac169153d05e60548e251e72029c0a19229017e011c4ef81698c2e12a42e681691136195c2f985f10aad05a6436887d0bed02fe05f8aea819f02fc0548047019e05ac0cf81690402426c05381790c820654580417993ca26dc0bc922a840305a40cf80cf0152080431e816b160e0656237922b032a23642df88811b5108b623689c88403011c0cf81690152033c0b5909b014e46d44f6419f817e2ba40b480cf088602fc0548047000218f40cf89c113b62a7410c8ab5040224549548a808403032c0b584432136029c6f48f2100f2381c0fb83e1080616fc24994f120c2090417d419f82d202fc02389db08de067c577891506a2234a0cfc0a9019e05ac84d80c70446000402380bf02d2276c31e84430caa1c843d78df1154e086455980cb1bd23c84a588079050207dc875903b00c905a60549229019f2bf405f816915ca068c22181c7019e08b4320819f0b823d2457d419fa4de039c0cf40cf95ca033c571416995fa05a430b844303460804116c2ed04a908060b48617034602a405f8201089e2b0c11682e511f108b630b844308de1904937902f1c9a124c073835111e6061c1f0933a84033894948815b2962067e1768617088611bc8178e4d076a0d340c390dd145905a60d180bf15d202fc23786410886067c0b48201092a3ecc429924114f9080605f834314fd05a60cf91bf08de110c937902f1c9a039c1a68187032e05a450e419f8b822b8a067c46f0c82110c2e080cf24de40bc726849301ce0d341a18187032e0f8450f8a8326762ada0cdc46b281d06569158701119e3c4c76d83e10dd505e646b8871251902fe56d8a690346069405f891c82ef008c3d8860e819f0654a3a94f4817f2b6c0548b3b085a49340ad93b524a6033c5cd80bf08de05e40bb819f01ce4eaa0bccb3b085a49340ad93b5019e11bc320819f01ce52c41188edb10a6556454640bf808e02a45cd9253083649340ad93b5019e02fc0cd89eb000227744e587432ad23bea05fc0bf296205e20cfd06902f3003c03c812e81532b6c4d480a90346039c30d93da8197067c1b540a9815205e4065899702f302a40bc820118e22472100c047045a49e4473417982f225fc47181a5877a4b52054cadb14d2068c0549045151903c610680f08153068c054820105c626a453485bf056e06941818ac30d6e2bf2181c46f07c62ee457541a580022a6c0d2956c856f0004552846f15d60adc5de83210fde28b476d947321b90b8e4d481a3015216fc10081d905c6171c18184870c62195429c864f0f5e401c3cd872729e612bcaa5857902861cfc9318b068607186c32081fb15fd0b8e1c5823e856f5644561423f8b8e2bf20fdd4110cb902a60fd823f08de0adc30d80a9130a410c4bf42b783f608fc0ec844104ab50ec817423f83f6011c0cd89632ad218fc18c41fb83460d9c23786410cb63934450818710ba076422091ed09260f841f781fa845b011c4dd420184022b6a10cc3e30659080653481a3135207641008af6842b1b9c6fd4201888a11bc9c281550fde1fc49558edb10aa0d3432f92bb23da061c1f0943b03f728b499d8ac283b3000455241a5888a186c23780011132226c4508edb0fe2217432f821525764cfc0c3814307c23ff40ec8a448347011c4f4419b889227120bcc04712c905a686e8ac282a7060c105901c829300ec8ce93d882833de45984105834a4e02023c047288503c6318861109de2db2023c04701e202cc57e40f19dda2b0c023948b02ba377c1af80f11352080c546847114d218643ba863d275a226c2e3865681e3011c6ef948b02ba03c4761888715b503c631e89a90c3651f48f640b38bb214e45794047808e03c432a80b30a5d03c60788655008e418c0ce84890ca64c7c878886f01fa3c840b3942b23cd03c632a8047071e02ce831819d0912194c98f947b10de082418a863901624a7c79186111e8648d484240b1a76a02c40ce8105208d02c62428dd30472056c10086050281011e0588047122e02cc93c8a5e81672684058c047016603c40588bc10197244493c8a54816303c430a80b102920572058c0f10166011c87886150162032c0a4d1552709032e07380cb06a2520a065c001148d02c60d380cb270a1fc442a91ed0292125c4868179016223d20a4c3e1093a2432078c0b3178203c44cb40b18ee202c2078c0f102ba011c47286151d8a110444d88a10fe221740a940f1808e23940788351130103c60238615016643c40d388e501e20524a32849682930f8424e80fa81e300044bb8351088618fc7628fb5114211ac42e8989092e0f8424e40b3800205240598afd0c7a1704a7a927b11361fc49c28a46816703c44cb85b70a0602ca078c14900022bf431e85c129ea226c3f880f1270a49ec52340f195fa53d4450885d11361fc40a480f102ba11040a9d49106e103c657e94f51142217444d88d10a6e052430a80f11eaa26048f687f1008e2bf431e94ad25061084211883509ce194c104899105c608b427481a525d22674058863722150526023891929ea226c3f8800111ca4e1448540cb8002242a058c40324bd)) (q (ReplayFast.packedGroup 6 0x11c48e8a8d0f8a27a2134c957008e096e00094428487111497542418d9a0f6a0bcc3e302f108fe31a93c88463014c0de4047808e510a110c4130121084e0778d06818312a4060417988821dea0a4d031234e0882023c7a1008e05241098aa5029205e43d0847d1ea60efc118823f12ae26a43278ac30a861e6c1af83e70fde1d9441f92ff13d2517c8318a8d030e1f52109d1c9042505e60bc924b029105e61b98179082608fe3d08fc1046105e60bc948d029105e60a4840107c20dcc3d08a2d158611f41af93a31ea6128453489a9087e090430d82310c9e1e6c3b6817905c6050c57b85390bb2090c8f290791fae40e492e857e8463011c57e421f9af638f46984149808e195482b8afd2aae05241188aa482932b6c3d0865520ae555c59b8a690886011c57e8fc1158611ac327837306be0f8c0a489a90406186c11f8957082209a417e8543273e121c3e182f505d21e6c213821f178908fe56d81491352011c57e955728f627a43d08fc115860f8c32a9057166e29a431b864f21122a34243838b0f362bdc10f8fda84633df4109421f8e261c34a794217a32649240074179a6f64e2a023c04702f2085c00d8aa4842f011c11f923b154905e602387a10caa415c552801b1f8e2bdc176823f0caa415c0238aa505ca29a4230814913521e8431e948b13d2085c57586bd0c6e56143c58ac30e9e11cc0cb90b70ea64812023c23f008e522c2438585043e08c40bc91050c3608fc0a487a112ae0bc44f4818f0a86533c3f78a2d1db611dc13b8fb7085a4e3a0bcc44b047e0dcc3d08655077e4ef48fa91dd145a05e45618a6913d209041af8d7305d62c1a118c21f0c3608fc023948b06e60524176823102fe096c76383e113d21fcc4ab425b8b0a19542f082ed06e6255c3af8af70296351c3a18b0684631e849de8ac304d627a210fc1491351011e11f8149008e1e8432a90572aae2cdc4ab89a914d2087c561874d05f5011e11f948b13d2195482b87a1029218f44d480471586096c53482fb0e9a2bac5de87ef1db62b6c32f846f057a061c1188a2d01ce437217dc7a10caa415c243863d05da085c575863715ee545c39f87870f161c4c9b78f9d0f3642dc30285ae842f186c6a84047829226a4225861b0caa415c11f84870f422b6c825920d04d61ff43b286330fe250343cd8047042e1c9c394860514d202d49d08f5b15d61c4c2d790b684d74f3c57b423f85f609ac11f809d02921e844ab89a9151a2a9430d9415290227a217dc23f013a2a9411f814905e3255c56189a9043f186c10f426b847e51840a48adb135209a630d809d0f42255caab8a8d154a2cdc236943b1465087e2e4821e847f564c4f481491352186c5468585047e3d92132c5370a4212a445b8878846b13248cb805d0469087e0c8941883f7428c264816980ba04ba0a4c14924a6555a0a4c7a104d65182060c7430aa9011e12d848708ca0b6c132878d0f1641ec1e887150e6a4d643584041a00e1c9ca914019881e07fa000c0c10c36011c02084870c7e000422b8305291a48ec6d286e70292029c32e889b0fe23cb489b8aa8800303040b4863f000207ac00c8adb03f6011c31f80c10c362a9458383550cb907ee30d81fb160d0066023804105b619548f1852a800303040b48047008218fc00081c70caa096c3d78fc1043e186c56d8b07047e006210fcadb160e08fca088da883d711cc2378aae82d30104023821f13d1052622b82db1e7e0c2c178929926fa3ccc9ec404181820104023814908fa3d6422b849b060a2a344f48ac3145a418ca3d8c67252a09a40f5823f15fa12fc722414981820524020c61b00810526023816906e605244f44169808e27a432a8c670a5643c407c9063208e01fc8f387191e3205a425893d901ae1b9a178d30d025d05b60339210818326a402380d91ece47c40b68b9d01820bc417d9561151e2a14a3a956c85f729fc5768ae10ff63d52178ca8d2ac22a6a060c9a9008e03044f442e5890e09f495f934f29621bf438a929b028a3bfa078c0f116d9092e00b824a85c7112c96142bd88de0c8215bc43707310ad63418b1284030024100419b8882066a142c2bd05090a0607f85ea84fb032413e4265885e1822000c2e7000102761b9809c84270dcc109413f827e0cf212fc0c51c4d097622685f884ab082c8dd4201801a1eca0d1c7a70dc9067e0f18762804300843454169a2ce1224943947b1dda194c3958f830f3d052610f815c808f29a4000c1a3033e000432092771239000602381a30002102c042819f0c36190432e889b0fe20e94a028143014e07d4aa8812e80031b9c0b4800103b2052451682411afa3f5c6b9905905660ad46bc8d751822135c0f98d7a829340c48d38bc904ba097c88e82430292000c33d8b48833f011c0b48bd51351065682c8fd682f32f249189031234e46e49b1852a82d329a40b49442826f04dc0c14169832a05e400080470ebe11f40b4883729261c8417881d915d62bdc516870104821d0c7144169800206540b48aa4832b2c1c0bcd48d008d05a64d48f2f15ed011e0238ada819f12a456740bf8e022b72023ca69034602fc023957b123902a60d68ef2808f02fc06780010152011c32081691e92185c221864102f206540cf947d2575067e042844307c20f8c0fe8ac70b7e49bc81780e7068643745484195830e) (ReplayFast.packedGroup 6 0x19ac7b181ff081e093c0b642339d862b0c57b87a11e69081658387750c4e192c1028a6913d214a4575816109d212fc119875f15ee1d0c6e842338c8a080c22085dd0f4a372c3d095911586456c51683ef25762cf42c38852840b14a44f48a8d040a2baa116d44f294e0052102c6451f7a13a425f80f50a4505b6168816d0b7640e20aac15504c9061e0c38001160608140c2c00108ca2c0c4a084650c5a1e9c3c6878b0e1e4a1c0c290772945061e5238001160614a40c3821780022c0c41187a71d85061e4dd80011606061c102c5dd17b5061e0008b030c5a2f6c3d38d5f040a29944c08a5f14b619142548537270a2e0c5ac415d808e2bf4940822d24fd047e0238afd28f60bb4033815d0262011c57e85db0c9218bc33687a104b60bf417f891d05f614b410b811f206e4a948ca89ed139e26ec4e6846b07c60a8a08fd35713aa2a645678a55155e2b7c10281eb08a20d7c3ba8f5501da191c46788d511ae3b6c425883b0fbe08cc08f818705de0e440fc42ff8c5e176c29c92612a6e54c495b4217a76a18bc0f6840f1dea126403e80c30856085a17ed54121b222c2176c04715fa04c4176815d0bb61924317866d0f42096c48e82fb05fa4d5c8ca903725490bf612d815d008e2bf4176891d0d0a0bee17d8ada85e31f8c67542ed82d640f493085d91f920c7c9da81f7219e030c8c942eb8a2245c2174c5db02610b8e0ad81a103ed096e06c852c843300045604047808e066e92b8130808f011c552415d82ba04c2060c61f018102c6326906e808f02c43d081310c5e011c2c282070c96121c2ac917f050e17748ed87290e4e066c29691cb276a12e48ba86df0a0a3bd40f793d88353198c308419b808e04c40cd875f0c5e1614103864b0ab22e9c143876b0a5a42dc06c93b503521b9c0a482191dea46640ad81f1085648d491192930c21086628a954883534ed4325862f040e4ba420182eb0c221414277919905c6003a0cdc47f0c5e081c2339229179a48b435387611f320b6c92782fe816304c416c81a90336088c21f80b115b627a43228219158502c602380b10a59066e098864b02ba06a43178047160e0ba4176819b1576245c4ef83e3228a02c452f825b15c5066e7aa88db10ba24744f4914501620bc40cd82fb86a229a2178ca5110a22ad2176c44d0c8a0bb410c8aba85db1914102844d0eea081c29b861f1eaa233c46d884d10ba139c308813f29f62474a90821914a10ba609881a902ba2c1c0238911159e3d5446782e913aa45140588a5510a22b2a174cedb155e03b48e742e38856488a0d4c131008e24741748adb05da05ac2ee80cb1ece088c9308559085610b417181a914d228b457583ef04b50bb656d82e9123a04c48ef82ed13d22bdc534846f0e86187c1a88efa85db192c023847f23be18bc2c2820708c60b6c5cf8ecf01b23e6400585450c2245ac9b442eba5d209dc201836d0a8906a6111842d24c2032c23f93b503521e445a342e98262057458342e388fe09dc2018ee707ae07fc79187910d2a0cfa15ec00114550a8e22684911e1e17bc151425b86a21c04057841f245508fe0008a66824300044f34047808e04c492b8a7502620b640988585024204c4023823f057a04c492b804704b6273215ed257153108fe0989257008e242a116c42923ad011e2c28047024204c20b6c5dd03fe15fc20786e905a10486831819d091243c4317864d040e4ad48c892610146184491a83b30a89011e4f4891d04d611bc3228121008e1134116816b0bba3d9c930855923f2029c3d0849510a6216476d87df045e05b4092422d923a011c3bb83730ebe2a3457b80eb0e86453a090c00113ce0004023826b1386122c22687770eea0dcc10282bd02d6074c0868a8b01da0d2c116907107c24e4c3fe880109061f7c0908a6705ae4eb4193837906ea0ddc3b58cdd278a337a090c463047e029c09042bd80021ddc1b9873d0ebe074c0008a8b01d60d2c68a41a9a4c2088c0b580cb1e4606a40fb805521d509ae09882d915b508b61a5846d231a41c20ecc4a91b35011e02381d91521011e0ec89ed04d6011c22081d90262247c1168645255241c425387a11002209c0758ac70c96120c3ce87250eba30fca748a6c84d70764490426980022a220ecc1d90261096e07592c483b30dcc0aec7a702b9074e000891a808f074c22c91fd008d074e56f852d0002309456c415d9e7248a45e6922d0d4e18ec103864b250e459c3b093c71f9a3e9ca51413180022c0a023c2d9008d02760008ad6808f0004582401b885208e2000c0470002096c00d4001954a011c13494430002057409889a90c36074ca92939913d2027457e41318002011c134947713522bdc2a185cf02610006a21955724a6000204ecabf14f1000602382692aae000458387d3013a510c5dd8af6813b09a4583815d07e218fc04e8047114221740ec422d88de08b2000c26b04d2071c0008655057a0fc4023837326cd09ae134804704d50af602380012806265a0ecc8b513d105760008ada813b18640ae4001813a510caab81d901a2000455241d983b2000602394432aae20dc00082e312ad076602381d884d726a4a928afc82bb011c32e409da91a09a40e3809d154a09acaab815d106e26a2135c2bd04d10576134955708fa09ac329815d1bea0b8e4d482bd808e500a135cb070c32))) (q (q (ReplayFast.packedGroup 6 0xfc4220822a894f3d0c08f44a59b8e383a24ec0ad0e0d0da616d930306d23c1224dd06b081a305a1fac4b1036d02ce24580b31bbe05b21f9c5990bc50fb626480090016546a0eac1cd12ad072e69581cb03a906a61f68a92833f181c33640ff81fe0fd41f981a881ff03fc1f8819e848711bc1214455827e31f2213d20104b5109625b942f09690fe602f93471ed6503491942a1a1860a8445642e588aa0fe213cccf319de137467a41dd8c5e3bd424c931700a208ea06fcaa501a32c1c3a18af680c70344172848704fa4afca588f610e4e52cc4d4827d090e4afca5882db066a0b94068845d03ba037c031932b1ec20c0c0538279084a13a421386fd061a09649778b151f0e241a213c627168246cc3fa442581a22baa13cc2e501a209e457643e98bb607da13cc42505ca04c40a88adf088a191c325848705b609f495f94b1066a034422e81dd01be017c031842704f23d8418180a72b1e1fbc3f88edb10aa2b1451783e91f7e412c9c1895715fe1e842ed92db23d51096068845d05ca121c13e92bf29620b6c19a81dd01be017c21289e881bf549c06f4059a0c6016487844978f9e4eec7744493a9164a52248cf3d266d11fe051856a88ef551c858447585961b9a238c2d524360b32225c44b146111467bb84ca889f35540e48d2e87cb05fc2b583e4889b18b4098444b944a1d0c5064449a9da04c2221c091086f1eac098442b95d627e43808a2e884f11fc901442388fe20aa20fc41f15e9108664f81151825058e0a58162883f4d5401b8ee0883712cc9f194ca87df4c5c89343e38cce166a1ecc45d07b20c3a12bc45d1672095c1ecce7906150f5e1fd921c87a33dac766879e879b0fd456d43bda93e05621dac66b2076528a1c8c39114350a7e20a829f082d0ece495902d127d0ebe2418e00875b356c1d68c20867f290c19f43ad839234d21d3c6e727b10e961fa83ed155d0e668b084cc87230fd41f58a14839b2fdc0e681c903ae355a0e6cc1d039a301a1b8c6ad0f8d0b5e81d90e52945097621d9594845f05b49ab41dd85ba02f405284f12a39061e03c807f025a04ac94b874082e7192c21982db05be4e9c8bf4143888a11bc59e822f07c21ff49bf81fe81832c1c09887751352255c3179201028629a40608b9b02d617749308aeb014e188c380884f09d214d4781925081832a949008a6915ee14dc2948aeb0b8603020a1d25712ad03ce09880f302e62b0c1f5896b038e16140df848b135227a496087ff176a1fb40c38bdd0286077457b417381e624744d4920113d229a4322818f25821ffc3df88a9160e05cc3d08559174e16fc3b284bf0b2905ce96087fd11a251549158aa50a362baa0b1c14f133d03ce48e813101e6071c2c289a915ee058c83195291dca43c407c84890c9a18bc9268db681e704c42a38209038e1614411864d01e612046bf8ef7035e3e7c2a28371135218bc0b985290c222a9437a80e50f42525c58340f38b8a2b0c53c864d104626a454684890c5e4804437931f14d22c1c07982d70c3e0974552438f8c9622aa115c22b02f10e2e32485db19f90de631694e284bf117c8cc818721e2537c831423da082132c263825f000608f21bbc3771892312a1bbce8d09be136472e4375a7620dd473584e31cd90dd626c84db1ce90dc6878848910461934104862d16be1e9c5ed90270a5244f42f186f50dde2d9a1b7d4fd0c9a18bc3c2816701fa5372110d45904410db69f1903e86d7174451243679f56427ca7643238c8e41420bcc18d02f217d4191428ba6164ff41454211a83a2982092c1251d9208421b2c67b0e390d8e51d870114fd07566958c0703aa348a1aad57913b10d2e4bf91cd13350d0e2eb8130867f2d9458a81c916e10cf637e8603085e1e3c59690bb165d0cee6da8c2103aa34d2196d4ef0261037e22e843d146a037c064832c80774864007830f0dba00ea196c42b26310ca66eb858b1b990c9e24190b710e50c8644b8ada863f13a430e84a909f50c66326862f0db23e9c77a4315a9de0bfa182c5390c5a1924508900522b218443788fff29e64e84a5186d11a3d00060008a0084a3000451c41cf800217520d4c001152d067e0008a08820300044fb40ff8002285a075c3eb031a11bc1a580eb0651032e930816b0196177405d8de90e8207da05cc315273a2d8413b852d025602e41278305061d02e65b0939d0a5a456c09580ff020214ac18a830308c6115c58c82db1e1a1bd413b94b106320b4416982511f0e06a4875819f027a02e40e790f30ebd073e0e7939c817302e433186670ad216020d4c3cf20320c7c0bf81390c5206a42bc431f8e8a42da18cd39d0d8e3bf436f40b982fe02e42f141b5836a3c5218acb61025214b2182d0d30d3e0b42181c2db274a3c7a17fc62f1df2047a17ec76d25e10bbe3268ef71fd25392176c8c720c50a8e34f90d284cb208c89e4233888a431c99740af846625a4057896e846702ac05689f4842f121c8bf4205820e1b9a0cecd9916aa328a0c3c62f202505b60008b0302ab05b40c38bdb0f4e14a42df85dd042e26a45528afd033a0a1c3928aeb15ee18940aa419d93d22bac3a38a8c830f05b432589a9154a2c1c2948aeb11be46dc57b87a10f4905b657e800116062a940c389a9040a2c1c411864d23be53f4244906321e23dc40ce80f901fa01fc5348ec30466) (ReplayFast.packedGroup 6 0xe7c37386490742015c7b691bd21ae416485892710cf64d040ec807f06ba04ac0c3937919f242ac13083b283b307cc37383a120b2015c86b82291e2e49b413c847703b10e861d08dcd1bae13446df41d999f23f5c0ec88ea87673f5c65689ee874700b421243a1a9a2135c26e8dba873f17fc89a91bd1cdd0e566798cf109a233ba08ec0ad01da04743ed87dd1db61fc41bcc419228d0dc6314944a86df388470d84d11c2d067e300819e86db52c4360435d8a5204c21a4ce611cda134473a43479cbe135c72e432982620bfc0f6812d1de9020650c808112390c8e1948d5882ab122c0aa40f18bb203c2177cf77099d0a8635d82a082eb05d41774321a02a129a18fd17106d90c163d38304862b49641de4311838e40aa0adc15b06dd05b6245816c86173bb424942fd82260c5216fc11305fd0ade3518fdc84a30de4098422b8c9e0bf2107c92d026107d606493ec82f30fc41f58a0482b324ac1d9892e8203002cacb40f386ee3e8c1ba4001800209441a3810081d72b6c1f580f3151a0c2c56d8179160e0adc3d080f3151a03ac4d4877504562a940e3815903ea1fc41074159951a04c43258adb0762056420a83a324d628b2107c7fd1f7907d6583862702623a5405381731e1903ce0bc8b0701d626a43138adb0eea0adc3d0822b154a04c422383eb031a11cc24382170eca191c7df87fd0ffe3b6c3f8884310a63a541e0848f014e0d740798b191dfd03ce0988a6905f62ef48d2891c81d72b6c0bc8b070eea0adc3d0822b154a04c4325844707d60634239820f040e18bc22f80eb151a121c10b87650c8e3efc3ff8edb1086214c1e0848f06ba53ec21e82fb05c22474079851b15fa19b42cc81f481d70fac09880eb123a4804185422b84560b7c54642b7888e191c843417982f2118456d83eb02621e9c4a082b7151a2474006830ba11229a20bccadb154a0b7416f8a8d02f24dd4a1d800d12390b7e09882170eca0c8a16ec7a702610ade098894101d62a3212ac47519da33fc6758091045b123456d40f18a7252fc82a81a101e1084e116947083eb1be430841d981da03bc4d741c3894211e408641859f0e4fdc97b85610eb212dca9b8eee81030d4c040408d923a2b0c5168213151902061a48a7a801b003409584ef08ca04c4294800d0386113414f85bf0cd61e343c586fd0e7e020404285db03e61774373808d092e06140fa82b315d6076457b41f5945214dc512418595d60c7c57b408d82620034232829f0cd611343c5808103e6177404286e7092e0a7c098866b001a020404286e71bd636842468320810311942268131053e19ac3c58663001a04b42949201010215c49b6808c810311942268131053e19ac3c5800d0a52198c0c2855d04ba128c096878d0e1e02040e187cf02620a7c0c2866b1f8e148c90f87cc830b11942268131001a04b414f866b0f161e3438789570a4606140fa83e12a7e0f320fac5290cc604b4040866b092e05cc251408d8052145404641cb8aa2375a0e1c02d06e106f602993111e1606f2006c131001a2f6a01dc1ff0386255a006c03b001a04c4294844d08ca19ac331878d0f161bf43878145056a18442b48fcd1fd6151409c81f50396255a01dc00d026214a4900844d08ca192414f866b0bb6175c3c6878b12ae1bf4387814504aa0ad41f181cb1ef605f4064803b061610cc6bf429f97b604c2006c131089a119400684fa827b04e409e81d4801b04c4325800c807700d428183c4801b00ec16e82b70eae0a7c098852924021134232825d176e15ec16f86fd0e1e1e0c0a287a50c2213cc002800d02f50b7e226813108ca1e9c3c642dd826214a422684650e2a1abc3c6830d0cca097215bc44d02621194294841b053e0adc32482c7250e0e8416f9344858f1b7c26385e8856f1134098852900760a7c12e82b70c2219b4098852908ca1e0c188830d017a0e7c8b384f2856f04c4294844d04ba119420d84352a4e2c640a286fd061a446c3a582c7250e1d8458884c70e6245da01dc1310a521814305860d007615cc7f8403b80760a7c9a2403b807604c422684650a561ccc14f85230a5241641ca876122ce0b7415b43958a72159416fd19703ab07dc0ea42dd889a562c54a42b7a0b21ccc3068605081e105c15b937308660b741f691970aca07da16ec60d0c163e6c2d483de807704c422684650a561ccc3068605053e14a43ab8951072a0e841cf8755061a0c3c21982dd05be04a48d08ef707ae1b9c2f483ed098a095401d43d788120f5c4ab81cd037e16a49a2452b8c0a0a7c098844d0f0619b214fc1310a521134232866b0cc61e3437e870f028a0ad414f8610856b142c27980a3025d0a7e098866b02e61134232878d0dfa05142948b5d0a461574399818525c20e7c15a829f0bb6292416b83a6853f178c14f8599121e539a291d1d90261128e09684a30615148694384ca81032c6437386b5010201ec1858ff92aba09542b485e28a2b05fc9fd825d1e19141e6948d9a8a0703247c48b4a89f71e9c3c544f193a6063c56943cd879a28b21b8cf2b06e212da277d05900ae11dc86b84ed99f22a32275cf8722c614047c544e7a8b63722267d0c5217e0cd2220c06f05790bce66482f319720bd466a42f385e60bdc70e43a59e12003a1c8c391074a1e044a64391872224ca1afc5950be2164a115c35f08de)) (q (ReplayFast.packedGroup 6 0x9dc94e82050d921b1c86f40e98262176c57e82df0bba00e45528af7158626a49e789e881bb322c2468c58812728b41a98ada8097012c04980fb01621174089848724cd024e09885dd009600e408980930ebe03a406e8f1719f5037608b8caf05d63db437380dc81d3112c1a9935681bb37146e884d31bcd024e02580b10262012cac680fa809704c4041807d03e607a40f781130bba176c16f8afd033a199c335866303a2087405b80e90096045c6768cff091a50c2025c28f048e380c46e82c91b1634bc6aa8daf194e35e4025813301ba024c0bb4247848e329c6518cab218a1a3c64f82a1192d091e06e939b013e091c2668610848f36bc6ea848d019f033c56540e9816e044c2698247022e03a46558d5901ba4e6c2c7809f22160052074c117051e044c70182c901d2325c6a68d4b01c20b9ca1c40e98986163c00a956b01d236d46c394691ae903a608b8113049e03a469a94691a4d03a609980e8849f360c64e8d71091a0384173829881d3044c0bb860f012603a44039397021e3d5c64f424789a60a3c6708cdb19da33d470182c919d2339c44f88a30c1d08760ce86630cd6199c2ed8afd03e607a401c943d097e36bc6788dd5170a045c2468ca7137e141499d8611042e0a1c8e58737216d074603e819d0cc6199c2ed8afd05be177404181e903a250f425f8dbb19e2144408b8ca683a3044c05b94c119de354c08b8ca501ba4e6c04f8611073248d4a3c419d807201f42ee85db169a044c333866b0cc6121c8bf8f471e763f8c8854199881207620a3c4b307410266244864d05064b5ca99403980720264090d37515b502c608994bb0101026601c8523151a0d1453440398262121493f80390162026412780830c9a08e48ef8113177e04848e5877308e21cdc39892d703c6207c163852d0dba035a090c039090a02c404c824f010619348a691df0226440c88a82d1215e035c2964039813200e4082c7ab077d00e604c82fd0242217c242927f037202c4326810500710486242927f016245348ef820904f60cc419580e522063e0c3b992cb0e7210f43d384688073020c1688039277e2f2496b83a0820b1214326823924fe02c48a691df041216ec36f867f23961a8410b910325961e9c19781048133051c04c80fb869e27ec1a88a188133217c242927f028e477c0dc914d050a193411c80b105fa044c16d905325ca02641b4852c81331b9c0898afd081e055c2df85dd008a026475381210a6e112c506830701f625b20abc3a1006e44aa0a3c48524fe02c432682350dce051c16d90e308ae4b5c1d08bb7006612c4287903e828f0d3c5164121982e019c0ce8daf006613546d64105820a31f204ccacd06a6288a03bc3a3281616141d19151028e1b2c6b984cb22a6000c01e807727ea04846238b1f1636313c5f78c0b004a1a740e88bfd0b3a153c09981cf1116222443187e10f6a1f9425690a502ae025404c90b9033213dc1bd8385226e11cc3fb41d18d961b7c09086cb0996000c9fa8c470d3a009482c8c3922a6302c6278b1d001219f43508c510a9a074410c826918a6091c7cd81c7043a4db2134c54d07761b0c397868d1182218c45e86790dfe12b20e8cc4f1dfa2f8417c8a5e82431b2c265800327ea41648a9858522a2137c7318d671a1a38b409081d1052a3cc433e86a11cca144c69f8247198e403c4048012848f169c2d686cb0996002c0048219230e255c11fc4090dcd086628284f28243005c7318d671c5a399c34b829507761b0c337881510323e1444782490d1a1d9c1b98e650e5a41b203bc3a30d96132c01e905922a645440a38c1509be08649dc827100ee45746b38d0d1c5a0484733407784e2151c2c2830f048e08fc6b9801705f2340471a8def1ad6045414a81d100ee3fb43374247996a32fc6678c990cde07441cd881884330e8c0a38c150d96132c001800920b2454c6b990a709be005c2a385851cc6359c716869703a2086414a8957039e3f244458f85201e091c1ac8cc6843314e4a0d86a11e6104861dd8121043203d42118268828f051c1d1cd9d09b2134462386a322ba2f841d186dd12f6143c35f956b0dbe2ecc62991090b12003429990fd15d2269c05689188747367426c84d1188e45746b98c4f061e13642688c4722ba2f841cfc2f914d10e6e44681ce872719247c5436d8cf642c21afd0c507b50ca633783bb10390aae25f835e85131ff476d955b10a6560a13cc62f008e47ac57e426192422454472891711be23fa114c7a7166d07b615591c3206502d605a870109fd05562ed815483b301e409881f303b218ac1c741d980f204c40a8852c830f36846cf84d71b390296a2691ac80f301e40f3906313d101e63738078811b192c0984079826201e4325808c80f3098401692cd11f6061c194813103e607b403c835d025a530425b8f87061e32b41b8867b0d5a182c29e874106da029414491171fae05b44f9408d84c223ec016852d286e144411481f30262061c130852d0c5619b40f390a315fa084c2808511005a50dc96688fb095e0234a2281d8811b12bc3c8860d04f20ff40ec8bd307360e4c83d808c83b30c3c0ec4279a6fa103c0ec86fb075d0986373818703e6428c1d041878dce04c432481f303da061c01683a311f60d742889121286e54d4114d163207e07666568fd713f1061e0f981e70262) (ReplayFast.packedGroup 6 0x1a9434f86a1051e098c011824b060231b46228c83286a3fd4134c807021e3d5c82d8317212e321a131cbff17f62fe4600804f004a50d4403810f1eae416c18b90971805092e1258553009a0b2c352869f185a31ac1c482f50446204a125c5530046013416082cb0d4a1a241478223095a2184433810f0f7a22ec614804f1eae416c18b909718650866025820580e2255a0dac80f10ca088c2564077862e425a026c04d05961a9403b8d9e809b013406dc66b026101360268065212e40eca73940a80cb0e64098404d8d4a35cc16082cb0d461a7c350867b0cfe1a2414781310cce19ac331952f0736081406d831700ca0b1c13182db1da22de4094809b066610bc231852d22fe184427a80d70b321dcc1d88403036a366c1f285e3009a151c13640db859604c433586672a5e0e6c33190970f3a10d430894a3293e0862032c317040a0a3c16582c1026219ac333952f0736198c3528d730d461a8410b8487076613d4294806501b6100c2ed91ca81b7198c333867b0cfe1a24134908b1ff6013406d82070c2216643b985e30762151c2af826d188e3994716824b1a7d09b6012826c84d3198c33382691f860f2c4144065890e0c5c3528d7305820b2c35186a10cf619fc344828f21e20cd4845843b05c2019402686110b321dcc1d884030bc6151c2af853d001e00446cd826d895a2184433810f0f7a09b41248e37071234f21d9c487026219ac10b820505960b04333952f0736198c351867b0cfe14b4094948b066a422c21d8c150c2216643b984030bc6255c2af844f074713546cd4205859604c433586672a5e0e6c35182710d3e147477e86a51ae60b2c351869f0d420e8c111820514b50e8e7318e65198e1de417c8a6a87371a94351869f0d4219f40748efd1b3608141cd84d51b390e6e9908a6a840b35cc17984d504090e66335903b042d0dee7cd91da858f06a4131428582422472111c0c109ea14b20efc1310cd643ea0a8c28518d6134463940c182620544163813109521a8c35080c107f6100c55289570906077c56d8af726aa2bf4a2a89e883bf192c33e867b2842418c1e7879e81830b1c34f86a10446077ca45813107c20d3c57e89e915b62b0c7d080eb0181077e09884a90d461a840ef422386f612a41638222869f1e9c87d4223826213d41cc86650cd61e9c57b8131212e13d416586a50d461a7c350867b0cfe4d543b9879f220610a45cb8223081206fc109834f17622bfa111c41115b6088c0b64399a12e0b2c351869f054204c434f86a121f61a94351864b0f3a1e5c5cb91cb26aa561a163c13109521a8c350867b0cfe1e8457b9355058e1dcc1c3d4a3042e425a163c1310f421a8435182cb06f61a7c1c2864b0cfa099408984ab07c21a9414783fb293e2a9484b8317058e0c041c384d518a20d5c64143879d6a0d5c73843019c3e135461a42c789ea04c43d090fb09522bdc25582c7217630c426a8e1c858f04c43d090fb01720c5c32587a512ae4d54089828f070e0b1c3bc835506ae2b7c1808afe870b0544098436986d204c21bdc4a902621a8c350867b06d3131c0efd35515ed06460c881de855726a45a087ef1db622144f481310f420da43238fbd1f7e29ec55682171f821d9427882ab15a50da63d092c101d6557c57e435f8cd60e821acc417276d0d4e6a0857506a319ec141800909950d3e6ec8c2109c6137c26c8de31b8253146e7434999a637b21a3c5e91e560b9a1a2cb891702137c0e8433187ba0d7a197d1970bd10cae87291db0f3d0c1e36e878323550bf67f6801285cf0b9c17e84d709b631ca17ecc6b09c63aa20c9c6491e96064c73742e798f63ae426c8eb2858f30846e084d51b9d0a866428eb709aa3a7a14cc29918e6318426e8c7a85330a6474b84e31d350a6627084df1d710a5614a8c6b18e613446304295850a3a5c26c8e8e850b137c26a8ea8850719f425784f284f700dc77240bf94a602fc575414d954205344c64227983a135c60d41d1983e074460e41df8b9601c40ef40b58c4a2ef48e080b48373089c7ef81b884e339a473984d518a909a63359422849f18aca29424b8712092a123c08f074d08762808574843316648e5420597c20be462741ef86920d1c26984dd1cd506a6214909082b305640d48a0f07ce281a0d4d02d0351074626e8c18816303ec18791230161067637383a082cf076401392c6822f04cc0fc41058262041408b95431459045e0988117234504ce77093f9103d046e7f18182822f04c48ec81310096059c08b840b03b204c423c92451e4a1d7c099804b0072044c611947f02364b647fd8cae822f102c0ec8117026211e49228f25022606740e8875f184651fc08d901b195d0746098804b02cd06760988479009604cc0b3c629071d04ce09892451e4a037a08bc13108f24914792804b02262f5422c8e132336059c8bd825b0ebe3c9c0ec80df0226308c6ee947f2012144426f8dc4809704c402591a30226176c02585dd007210040f9840b1f5653b48cf864b0d9e472c9ad842f0cce42548ba8fa717be0424a6984b927b1011e0238afc81d3027c10c404b8126012c07484090266045caa9824d16422d1423841338262176c0998177012603a4204866b22fe085ca5184312aa61b1c7758f8c82ef472c7984133812603a4204804b16420bea074c0930096048407481178806)))) (q (q (q (ReplayFast.packedGroup 6 0x44c29886a30cf6410402d87a10cd606d4089853100b619ac08380e7005e0b0c0608e3080b7005c089805b0d3e1a8c04882c30d4a1a8404c405b84aa19ec820802f00b609b660984d51b15016e08985310d3e1a8c02d4269840a309a12ac02f0d461a7c12a8d89022614c402dc52d0c56026ca33805b01ca031212ac107022614c4351841c820f19ec82080e7022614c4351869f0d4216fc08382550f4206d401786a30586030471642558b7e14b4298862b21f609541338051049e0312133c4d9183109567498e9121763a3a083c67b208200bc089852d09ea005c35286a30d3e1a84344828f09a204ec16181071c9638ec6ff8e491c8e08663bc86728277137c2df821903e1041e33d904101ce00bc16180c11c5d00be0898531002e1a8c350867b005e04ec33581072082095473b8e7109a2399212ac69f0d46044c29685310c56026c33d90410cca19ac35286a104aa35cc02881dd070203140858485047252e41d58aa484ab19ec82081130a6219ac125c7a10d4606d210cc4d10a9a30b445f8c56836b530c60e8ba309aa372a083c13b022614c4335802f0d4619ec08381b519de2fa426f8cf2836b42c40da41078cf6005c133824b020d07c610c81f08497044c298813b21e21f8c335802f04ce005c351867b21620ce40ee879126a22b0c0a8c3b70029026e051809b0a3904ee08985310d3e1a8487d802f04ce14b431580170d4a1a8c8b98151070e19b41258255013243c41348da31b4e36ac2ed8fc10ef24d7456f40998a6214b431591730cda43ec02880c5213a02648b783ab027509a600b91cb293e425c99d826383d241248a1425584ce094e00b867b020d092e01780171b31009601284ac844b089426c84df1d25089663784d118c9086610c8c6309a231b2111cc2717461354758421989b2137c74841f19d323ab426a8c7683bb395472b84d11cb106d66888d0d09a2343a0a8c017012100be1338017005e0304048811322e614c434f86a1018243ec00b86a5059a14b4315866d009605440288749044a4274129813b87de077409d4151802e1a9412a82cc818b3fec7a3851c8183044c298866b002e1a94166852d0c56030402880c5071e0bea062c5310a5a18ac34f867d1dfa035c06280e9074a3fea060c67b002e1a9416690b10d460e52017c267022614c434f80e7009a0b1c017803c809b039c3f18bd7024100f600b869f058e06a49bb82fa805f1eac17d40178d3e0b2c026802f002e00f408c8c2080cb1b0c19440498d861cbc19440238c5204c200bc02f002e008c02682c105961a9414780c100ca3044609946b114619ec33f8f7500921b0c1d88811002903060178017009a0b04352828f02a2030426f81191af63634a3582f5100e511c08781f11bb5030600b804d05961a943508689051e304460e80c11845054616586a50d3e1a84032813121f605440da941f160d06d6026802f002e0b0416586a10d120a3ca3582f5100e202c08788b3036a19c438286751eea1de462241b58446005a0a8c03d00ca005c0119151009a0b2c35286a10d120a3c63c8c37191603062a68025036a51aa032c02f009a046401ec0170262247406091a4805f005c0119151007a137c679802302a200f40179151009a0b043528ce719d20bd4a23806482a3454434f8cf680cb008c8a9803d002e454402686a52076019484b8d0319ca348417a8272807b005c0119151009a0b0416586a50d3e1a8433d8689051e2fb45f58bf317ea0094a358807101e043c43284cb044600f4256869920b615345f3826300ca2fc2017c02322a20b2c5f48071002e137c0119151009a0b2ca28804b12ad005e0119151009a1a8c0a89509004645443518cef02a200bc02682c10d4a1a8c34f828f1b8235dc6c4801705ea50d4a2388071b86043c0f8c7910b063dd20c0c017106650d20a8c2cb0d463062017c2cb0d4630640119151009a1a8ca84802322a212f416586a30d421b6c33e867b026224741b48529281604bc265915315d6192405380e90016187401784e510d221b427484fc805f151c2df85d10cda255c2ff8409230e07da011c02f0d46008c6dd402f8d460b2c0118c1909b200bc351802300ef1074098402f8262008c16586a3183236ec34f86a3004600bc6e040438d8a013c03b835a805f1a7c35090fb00461a943518d770d421a8c0268023005e0a3c00b82f5286a201c0878f57299224dc18b815103021de40214181a12e3a8a0a8d0971d41010e02686a50d461a7c5358efd238a2b7448f812919dd00be1608d888047088c011802f009a04c48d28219123900be01184d509be013416082cb0d4a1a7c14781511c8a3864a358043100e043ca648eab005e3ac484b8791062e4e34757402f8046137c26a804d0d4a3864147869f05960544a35880b11660bd43508ead0ef2088c33840238596306c268802304960b2c1608c12804721844038023009a0b2c352869f0cfa1a24147822304d20094a358249228212b4639837317c6151c0f8818102fe0df401780e90bc6179c317800f0cc64d02134c2cb1821092e14786a10d3e1a94165804d0496013c2688023021e3d5c82d8317212e30cc131c025009a0b2c34f8689051e425c63a8c8103e20bd4a35880b101e22cc4328223095a151c2f3866b287e3222125c04f0602320c01282692869008e02682c10596) (ReplayFast.packedGroup 6 0x39bc01488b90c16054c19082eb019a0e8204ec05d1f8219a42ed81ad03fa02a40fb83fd08021b9c08f86b7279a03542ed81f70c9239bc2f4860b2786054a02ec6b70bb614a40d6809d03ee1edc02e409d9f8219a42ed8649035a031c45c812b00fe06cc5d28e6f0c1615040a982010e8101760d680cd0bb63f047d285290cd202740fe81f70bd20ff406980d5279a01742138149025e2c344538721053210ac06f829681ab435caa040cd8dce100c00b80cc81a70f2496940cd8176090436f40c788060762060c7b7096e0a0c2ba40bb8dce005c798409d8d6e04c445c875f0f4e3f0200dc09b0dce005c2438f3100361e5a04dccb1002e1b9a04cc489041d022628f8dc309a6379202dc05300b5021e03a8c11183e0aa460a407b85b63ccc19a40519aaa35642698d5280371b1c8c240018262000419685290036446408f401b800214a406c8639065a006c449919920d6126406194ff082a0d04028401b80021934214931f0472027432684290472117c233823b000214a406c8639065a081c8678135010e006c00287230206028c04d809906823e2c1b290ff0111006e000864d0a5210a411c845f219e04d4043931f085a08ec085864d263e11441234001800204c4213864d0c5e05740ad8ef50932031c05d904700350006098825f000101bea458a0280a30e446cc400192ae0cb4000809300a210341888d9880a3255c000806f02260144196809309024334a6b80f480df0cb400080d512ae03fc03d840d057a01bc60b812721e101ee4ab832d01fe000408980d500f603042208c168183049c93e931c80f70cb420b40018002255c196841701823662000c0d500f600040e988f5014e0cb415382b1019a034c1ac40cd85620a9c381840d0b224e1c6ba400180f6019c06a832d019a031c81880010c5e1c0c20680dd018e1c0ca4581ed017618bc32680cd12ae10a4233821b254620a4285842b0675037677284988003522c000407b81aa255c06e80cd2916041c000c00100f5041e0669031018e522c1968703025a103460b81ed02f2056206ec957065a074c02880dd08c6433424d88ed02b103760e98051065a0d048ab872111fa308206ac10701ba3b3c06a8f3912ae0cb439088fd082e0c446da410781ba3b3c06a80511e72255c196809301eb1c8460a8da300de10aa06ec32d12ae03fc06a81d30126535206ac1312402255c19680dd2512103406a40dd9dea18bc32694dd01f2466421494e5005200dc0fd83a681ab1224326906321e20f4407c832d062221bc317872100b2052477a92e71b2a09ec52d875f0692085422540c1865a0c4204ec62f0c9a035479185050e0604d40d894b5105102668cc84290c9a18bca6e8ef50412539423f88cc811308d40f740879f2a158c0ba405180a2014c5d0931d1de9014632690c104720144214808680f70cb404e406b89b2135c2688c151b4243a46cd405b8c520224a9485d72a75013e363804d809e1b9a021c043009a1b1c027c0170dbd01363738043a1b200f66e08de309a6373a017c3ab072e3e3200fc363147d005e017891d002e00f40968efd00f60214095804d0d4a1a8c34f86a1026214a48788cad069e296c4ab866b003e10742e885cb00d6084200fc35512ae13e4254821126aa15fc53190110b96063c64d4017826200f400b8091025a3bf4095804d0cf642c4161802f0d4a1a8c34f86a10d120a3c29490fb0086013c02d801f1ae602643bc8ca114d902666688d1709f20be4167401f8132030406e8e09197a341436284f905ee007c3e840dd87020bd41228a5b100e13e4260810f198a3dd464940c19c7e3854a348d1881331de456f8a6b091a4b9a02dc2f314b613e4653404f825a366c53482f505ee32da021ce1114b6016c7528e911cca3a0c2468e41009e2c5c0218ea080b713e46618c9119ae3334a348cba809b005c09891a3009a00bc48e404d8d421a7c35186a5002e00f4161867b216204c4095812d010a3bf44ab804d0cd632b46d1805b0ba2172c52f806ba6aa299202dce971c463aa468e94391c9d01366f88cad1cb6295201ec131007a19ac129801701221a7c82c86a3009a0a8472d8ada809b00f4335825320b21a8c026805b0522309a02dc5bf17450136017891d0a522bac01e866b04a6005c04886a10d3e077c82c86a50d4619f41478265217637146e8891d09f212ac18084d517ca3144094835701ba2fd407a89d2807b094c82c86a30d3e1a840f8803d21f6013485d8294809b0894111403d84a64164125402f802e1a94351869f0d421a2414781130a6214b4315802f00b6026487d803d009a0304083940b22a601ac6858d0917da1de403891eb12b501ae33e811900d630f46228c3b18860864614406b80d601c408a84df198238e45d68e411bfa358c0748f9b23160ee472141198cfa36345be842101d24582083c26d1b11030602681130a5a13d41479059018204ec1338e5d18b6046468d40c18182041c60a83a31b39041e08c8091045a305a060c0c128a2012c1028be881832fbc68684d51a1d01366cb905904e2089463c804b04d100f63508099005e0b0c6c98d970d421a7c0178099022614c487d82c300b642ec71a8d09007a013204cc02f022614c4351867b0cd6026416190b11b1a362c2688d88813319ac04c8d8d1826137c6c440998cd61e8482c81b480b7)) (q (ReplayFast.packedGroup 6 0x55e00a8d2f1b1636bc1db854f157505467358e451d0a38646a18eab1d5e183c451826e804f09b403f852c803f007c0b782e900ae0672012ce7d09ba3a1200fc16f03b20ba400f95111b5a13746d8401f85d207640cb802903f20174015816f0b0a071c0128f4b0b6242cc013815702a2007c6fd860f101a22346eb854f039d007e1bf84dd055a3f2c40688491b1a007c00a415182ae36fc6de8f9102a236220abcd331a62137469640279aee35f426e8d7a804b00ac6bc80291a5e0ba4035816f0326009c014805d02ae52f46dd869d03a6362c6e58ca70526153c307897111e2203c05688650049055e0ec82e902ad065e174806b0115064e0d982e900d6008c29c95352a6e022a0b7c1b305d201ac0b79535224105be8b182e900d605bc6bc819305d201ac0b781d91b5d064e15b82e900d605bc6e682e900d600b40ec92c7055a0ba4035816f03c2448402e80551aaa44fc6c5416f805a015c045416b800a0024045415f85f624720aece7f09ae39f2057c42b015e332a0a1c6cb009904f63718376826701fc1068f1c81eb127443588751db61fe41bc40f38366013405d85b2817f14e415840bda4d21842059c2611215017e02680bb295d007e1db83f6803307bc21b840e802301ac2f48f8700320b5416884090806102c05e82e700221edc6a081e3003e05ac0af867f0cf652740b68773017e0c3c5cb92190502425c046879e802301ac2f48f8700320b4416a8403081602f4204815d00be0044a45828d15b619ec05984b2802317a47c382d100be0a3c0798297000a00cc0978b43062e0042079ce53038a12d409e82b48023017c17385e91f0e044c14b801101ea03cc1ab8d791af6136460840f5804604cc10d8539053e405a05ec06b0dfa3cac0a486dd235204ec0a2800700064f0c146948b02660714051c1b30ae5006614f8018803f11343db85772a7200dc2b182cf085e021406086110146027c0974019803201ac2f48f87003e00ec3db8d4123523bbc33d82e7017a40cc21540bd80d607f401d8135061e2e5c0fa93ff1e5205b414593131431007e00c806b0bd2007c18f802301ea02141c280bd028a0d1c173816f006642f412b853902da2b6a05ec31f00463e1c37e830f21c202f43568283028605742b1857504ba10bc5db41438dfa0c3c0f193ff23a6103a07ac06b0bd2007c18f80cb811a089200fc01900d617a47c3872105ce10ac00f838501960ff40468225096a3f5c1fc93c2819702fc0b6805d081d007e00c806b0e420b9c21583e10f42007c1c2806b0e420b9c2f480cb06aa017400c834b040610ac7c38a57017e2bac7eb92bb08de191c0c9885d177214d42fd8a6a81974a0407a81a72785007e03581750f421c8417383e10bd23e1c065840707fa02fc0a1948b061630ac9f2834d003d050e1a58aeb0c4a0d5423786471772050c5318197149d032e035872105ce05b415080be803301ac2f4819b04ca05ac5ea80cb00310a96a4e853903c20ad2098c2a505660dba069c0d302610b661a78130836b06d409842d7a9ee04c2169d45d0261064e0c98130859f43ec098405b80b604c2163c3e902610b061af8130857b50f4098415582aa04c213cc27902610ad61b88130856343cc09842a9872604c2099c13302610a861c78130849f093c0984117822e04c2114c22902610a6617f8130837b06f4098419f833e04c214bc42502610a5620f813085230c640984287876a04c213dc2d7026109ce182813084e30e2c098417382e604c2136d1eb026109a61b3813084bf097c09840cb819604c210bc2170261099e16f813084cb42b40984255a0a604c2129d1330261092e3818130848f28440984245a94604c2120ccfd026108ee453813084632e4c09841a3834604c2116c287026108963d281308447514c098421ba1fa04c210cd46d026108567098130842321140984205974e04c2100cb4f026107ee5e7813083e3466c09841efa36204c20f6d19f0261077e900813083a73bd409841cd8b3e04c20ddc4bb026106de7d581308367192409841b18cc604c20d6c5dd026106ae3268130830b1eb409841798cda04c20bac669026105a63338130810b1994098407f8c5604c2035c1310a5202140ec807f02ea01ac6d781691b6101ae09881750a5202140ec806b025a067447d90e91f0e32b4a24830f13f101ae09881750a520214096806b033a367447d90e91f0e3734179830f056627e2035c131025a01fc04281d900d6135c0ce94c111f643a47c384b70c5235f4656830f0d5a061415289f11bcd05d603f8085259a13ba0b4c4d709a236b48738db282bb07e40fb808503b1056e09881c7205200ec11890490a7a0dc206ac1310a5217a41a386dd2352146400381cd007604bc82480d503750566269946e82a7054c72f84e11895054e27184dd188d0526855800d221104ee37882b4824f04c4a4f86ef06c10466098864b090e026a08ac3372429043e33d84b88217378c65584f91b7d01063d08040820f109c09841038da203fe26580fb80ae05a207cc053025d0106243804081eb194407c80fd036e4cb2061c45917aa030a01ac2cd05a600d492d40dd85b204c206ac3cb21f9030e7a291011126030c09a900d001e06ac02340d385da43c2054c07116e9027607d891c80bb04c47e081ad0c92176c334805d013a031c0d98ba523e6) (ReplayFast.packedGroup 6 0x4401d83a10966350425b821b005a068201dc0e320b201841ae86d70cf6051c82c835d0022086c04b85e91a8212dc0ea94410075025e01181ab06ba04ac11b8097037a001c25b951e81c7038c074812b19f103a6030835d00ba3a9c7c382d11459038e1ae814900c200c4071812b00ba3e1c168830f0635038e19c8a8c819f0c3c07d4061809a1b34030812b067213b200dc1b10035027e0d88169013d0326340867b096612dc2ad809f800a000c27993d280c30134018812f06ba1b243659103048a04645a587a101b6439c0da4033870a2b6a018c031036200cc09681b300c2502c9a24061806206c4019812d00b900c6019812d006205a49a2814300bb074402e84e109c636f2018c35d006245ac0308287013d02f66d58da32176369a04fc03101d21a040968033009a4f62030c0e90d0204b40198061009a17a2030c19f01d21a0433e835d025a027c01994c7098e01849388f3102dd00c60188033025a013436593450037036c00d403180621834019812d025202f49ec916120b243940b084ec817b00cc096816f02f1029e122821722f100fe6ea819309a6136c63240318c22051437e8611006210d4019812d01360d12018c611028a10bc1038435041204b409480a7022616fc06d84a10f1a02f40648031172a2c545a98b7f16f600fc17a82a703020aac53540bd8c2210bc06d878d0876081c106835d01c60c34067822502f6093437380bd0ae205b20bdc0db019e0894308820b085e1e341038033034a05ec37480bc819f1844217843b041a081c1ae80e3061a082c06d878d086a033c0be809b0179033e217843501b61284019812d04da033c12681cf0dce4f740d341cf8dce05b65c58b91028a04b419e803309c242ec6e440cf840e0d740b6822f0ebe033c5e841a784024f6205ec611006604b405e93d8834b0894441403386ba43848b88f870066146433e802301d2069c0d8855b0c22081c217843b034a4aba0d3c35d034e04b40a8812d06ba45740d381cb983e375c26c8dcc834f438433e80e90cf614647c3917109962ca40d981ef0a720b4c103842f0876069618693c0832f0d740d68010832731fc26a8e9c81f732b453440bd867e255a03bc0db00ed025e7608a6f005212040d78fd28107001405e40778a5a025c04181852212013439090b101f601da04bc083030a442402681930741020e29681930292020c04b90b10581025e0418149032617a48208077012e04bc0ed84cb20b21c849e082d11c4a0e7428b41938dfa3e1c9f191a91e564fa40cb81d5000e000c296807701060524abb814509960f1c0c980112695065e8d493e9007505768248fd480bb05740e8402580ba00920c9c17501b6021436e83072179025e041809727d2036c0c940978dfa05140a4808300ee036c042813b05a603ec00885e9164a1b748d486a90a32158423882d103aa0f1c04b40fba0824164184812e80ef036c37380770a5a05240089059099603ec5c78fd71459054e0a98e611cea137c626407792ae065c37380db00ee307c6eb81d702ba46a4699407792ae01dc29641a1a092075203bc0db032e054437380850dfa052409d81452082131c82c82d3025e14e4753851906d601dc0e841978dce036c9f4852d0327052485883a082df07440ae84e300ef138403b415d9bae137c6df4151844e138c26d8dca812f105497c841081070524026406b8366008ca9d402f802e12f4174807f004e14e4a9b949d033a086a013c027086e00ba02ec05d1d121344740405d897a134c0ae402785d201ac013402f805e017400b84bd05d201ac0a88475297a017c05d804d0dce078402981a1034e1b1c041852d002a05bc04b822b021905be0ee850702de36120a8c02f002e12f40a84097a48e0ce4371402f80ba005c25e81b305d201ac01694c1242a458c03f817905d614049a08193005e52640cc81e703b20afc08f8e0d00fa1e4481f8097001e0a7c3c9947b08aa3b7c0508cad02d71b8c17888fe805f530403f81b30a024d040169163056e00bc007807d00aa37ec516402f85d200b4a6081b300fe065c0ce81f9032614049a082eb1dd2458c90a82b7002e01ac0b581a509ae0a640c1802f1af632a41cf8dd8834b0ba40ce81f900fe06cc9a082e900d60a640c1802f1afa378c1cf8caa833b06cc8c985ab0265065e0168ee922c60adc00b84bd05d216e40f083ab15ee065c69981cb1bcd065e26b821f1549064ea60801f80fe0ba4150401783660ba400b807f02f210dc0c94017802e007c04182e9096e12d41b682a48327007c03e801714e6020c174806b02be4854175903f05d201ac00f808300fa005c539815f242a12e433d90b105d6458c17988ff05f636720afc1ef0a7214b40abc50104a500960128e86818b2b6c48e8aeb25da26a2052c1a514d1005e00b801f02ae06cc174806b02be064c0cb807d033a01fc0bc947b216201fc57b80a50a0e4f741428783018a4de20cec2e900d614b20c9c08303660ba4035840b03f2464c2d481330a59057e0d982e9033a17fc0bc8437010606740cb82e900d6150482c819302be56220cec1e103660ba48c4419785d206cc29c82b103c2323a0c9c25b13fe060a0abc01702a30ba41d04017803e005c36f86cb1b76007c00b86df0d9602ec10d86c705d2017c0f082c305960b2402e828f02ae05420b7c3b71575))) (q (q (ReplayFast.packedGroup 6 0x1d600381ff005a4b1a025c04b20cd01be084811a8017002c00184b9096a19fc280931480132c9c004406d92d6278a034c8411ac1019625f80711835018e371815280bb0d0c02e406180460594a8f4049a7c2104a021c01d0bc500ee003891c803b1b9c0d68007011e00741a193d901b609ea00ec0db0039008661390bb184500760d68007011e0d0c57e802112ae007459484bf183500860d8856d035a001c047850f0a1a0014010833c806706c42ad856d00462f0c167878b12f610bc0414021945a01d44ab401d80ea01c447a401382c60532002c0051842004c00e400982d206c48af80370ade1444280952d0c2219fc004813905d2151200ecdcf09b6378a009cc21000a006c6e784d91bb100464ab804b1239002601b8139119a4fea002c005028630842708de2800b0014008801d20b237040098e5100120a6c73d400980124164728807f171a3ae428080331bde00848cb8afd0b1a35ba010c6c3171a16140d986110b5235bc1dd866f10321fa44478a410d1a35242bb8ebe802737040098005971a370459481b300860a5c00280030996531c33d84b30ae60a5200ec01118c231ec35186cb0026201425b40138d462e34a058f7f000612e428082a880232e3436d801118c2004c639801d190615dc600803b00fe140401990591bde310c0108585036613ac30885490b5234e4607403b8d5a3fc425b800500062ca4a6380a2803b2e3400e8def0b5a00cc36a91db0086132c0018296806701fc280837a803b004c63986db171a1cbc00e807f0a02416462180210b0a06cc27586110a9216a40248c0e80432bf48cb858d181d007636d8b8d1f0e30c4551854720b215240108c01165206cc02140138076168c009915f075a00ca009c03b0686458c61886910b46303c2d08def0b2e06cc2c286db171a14245f19059003a310c2a4866f102a3e1412483730092320c82f852080233704008801300772ca4004cb8d0011004e0098b8d0b4600248af83ac80233704271801300e201a4036801103662e3482c8e4f00763fbc021c3530f6d00ee0d9858509c601d45c6807f0a0218447cd85a91bde35b403281c90e5e35142bb8ebc8023431472786bb232e2ca4a6990e51ada144468e8ebb19b20c9404a80108027138c36d803b0026431469290c51c9e465c8ed8b2929a635b46f785111a3a19bc17e8cd88027138c01d8b8d036613ac71182af0026008c29c86110a020d4425b80050006531a009caa320b2393c1758cd9036616145c6807f0a0218447cd85a91bde35b41dd866f1032206c3f487cb1482004c6a28d1d006e043c820403b971a0024019c957035a0ba451b400982d206c428080090c22165c26484c7001623a2018c04f01760912008c0110312062c13f40118f761ed440d87d704ea063407b400d8a7203ca004c023036254aa003c35d000e3e1c0068031019d001e003804f000e0034018835d15d600cc00880db001200ec021806101c6042c0ac80e880c3001c018835d15d6003400880090076010c095811303e6042c07484d31b36329467780611b123f9c15d8317164635da030cbd9063a0a7440b882f106100ee02793d880230044003400d800e0d7403b814920ee121c10b800d21421c84585844d1f5a10b401d83a122fa509201dc00706ba052483b8487001a1c841078aa500ee085c2268fad085a489c58590a1006640ec0aa895707e24f643e7812b21a20cd2006c35d00ee001c0a49077042e121c0198031001a077c18180630546434c55286a900760e840aa895707e21f3c9ec90d1025606a201dd05900f50046004804f074100260188102800f0044004835d000e1e84018803b004600f6046817880773e1c01d401180120d747c380070f4200c400881ef00771b740674011806200241ae81b102d2018401d803d00223e1c2f1855b019e1bf49f4814502761842004c061000e00ec01e93d90256002418b808903621e8467c8055293e0a32004ca8d000e1e84116400780c2032401d803d001200444ab835d1f0e00c404f8005005a00dc097808703a601bc088800701822a9407c8cad194201dc39080d5105a094207cc38514a627e44dc93f105a209dc3239087149d030601881d30022255c1ae8f87070a2bac0608cad14a626044dc846f290d0306008895706ba3e1c0604007806200b409780050012044401b80070022255c1ae8f8704fa200c55280c18dfa01dc06a882d1bed01be01880c9013e00dc0e98061007600f4008895706ba3e1c016808700120e14575948b15b60304037897308da3c44a4389f9154a00341ec40c183560b4416a8b0f0519027e1ae80c91f0e00c479580ce801300444ab835d1f0e0e140188003096a3cac187809f001214e42b181d30182056c65683e114a6298c4dc93f129110306001800b2afe03f407c4009813e0d7400184b50046002425b86ad0afa03ec04280c1171603fe5c484d7170903ee6f08dd509ae37aa04fc35d000612d40118009096e0a0c0d880db0ab62e54308401180620d74008819705d212cc25a867f0cfa001c2a2809e819300ec030803d0112036c273408980c20e8201ec03101fd00ee1ae8149007605a45758061006206c406482870062042c9ec803d02560224074cca709f236ea044c4d3011233ba071c10b1baa134c6e440978ae61e1a01dc0e30dae41641ae867b00c2) (ReplayFast.packedGroup 6 0x18a002c00b001a178c2b680110f42001c57e8033000a255c4f4818f0032098c01380210ef201c44904019a1763572002c00d0bc61e840038afd036200cc4ab89e9031e0064002850f0d52434c38d812726b6091200cc8fb04c6356a008c00d0bc6002c00381b101b62e54286852c8017002c57e83a1001a001c9ec826312ae01440c789e88017004400583a1003601ec00382850362120411c80db000e09dc18983cb040900461d0800d12ae0e840068011037e01b40284011a0c60e84003804527b1002e1d081b1001a178c003800b040e08540f8856b0a0a14b2005c3a10036036c048840507fe00340b485e3000e11240e6800b013e160408088a527b1002e39881cc80130a3c37380190022002400585e90a1e14442f48007051e00bc1ba400b801201fc15040098032004401493d900520a3c00e80110016036c8b1801b00120a3c2b3903280130a3c00e916301b6002c004850f03f6007c4a980910092088200fc50f03f6002c004828f002200748b1800700520064172801e8023002c1478007011d002e012828f00164df40299162801700640128007001a0a3c37385e90056002c00892c6804b0094014c28f0dcd00960068019004a00a428885e880530094003800d051e00440b34025803200a4008800b001a0a3c03a80250262005a017c0b1123900a600685e90a1e001c001828f06ea0c3c04e402388a62b7a00cd05902860a3c0118ea700ae00ac00c40238286065200dc00d00850066003808a802f028c0068d9f002e00bc85180e28017079c0054017800e005c57e802f0a59005e2c288dd097e3672008c1e10015003e16e8030801b006c17480db04f6036c00681ad27b21b74002800f0346004485d80268023036c356875b1e9a029a007c00f184d00360f4800c801f37ac26d8dd48017002c25e80172145002e005800d000e418c001808502ea14b40178afd008e0064191821305821e449e188fb0a22140407f80110c2207e439b819903b20b1415f80c700fa32b48e5813f061e413416e8793240e115476f800f014205aa00cc0070a5a00bc57e800d002b02ec10940118a02184410e9236801b036c005c007001a0064051807f002200540d681f3036200a47ee91cb0046448402a8439001500a600c80bb03e6428c003804a80473dbc974923502650056051807f0079004610b800d800e00340118003002a01e400c8afd04f205a40fc802900223f9486c82130d9e2ddc8bc87950dee1dcc1ea91c7026d004600a9063001a01fc2fe810d04f2019c18a8cf900ed003600a8019011a05e437381ad001a1e5ca4f90d523960042006c1ad000601e486c800d0f9e139c03d848d010100467ee81c7002201ea00ac01500330ba400b826d097a16d200ac01908060cc400c80cd002a100c0fc8003074223ec2bb82cf050a02f200cc01515fa01f40468179004601fca60801902ee0f741d04019848a435c1094015857a07cc0d68afd006200641228015001a01a401b87ce803300c40f981ad0032472c7ee804b8f9e139c01bc003009601ea00cc031036206b4001949f001a0a1403d400da12e3f72001c443000610040068268800711e47a7800301b60efc23c849f070a006401b81f3012100de00181ad01b6003413d801f8ebe036c9ec86dd000a007c013cde71ba2136c010401f8ebe4c0422580730041006623c804d0dce013c3668f1b1e4d000e00f800d004e00dc00c808d0482230c21b80dd036e1124150852301223cdc8e5802300fe001c5e480e1081606ec00193470166041461580ae806f10dc00680270bd20244200847d03da09a421682ee804f11240068019239610dc1df909480331004221400d91860064373840b05d2017c079804d0d9a150400680070a5a009c06182cd161207fa00cc019003f110c20581d880330064174801f17aa0b8c05f8214803f01bc0038037080e007c138890b086e148c0f7826080df04141748c151b3e138c6d0401980de032406282c7006e09c417485e90802102c203801923c2001c7a58523234e208447a406f800e031401b840101ba032416382710816101c00c91e1178201bca3f40c9806e10042058407003209c422580370802102c17485e91e963a9a062c2e9019100de46180c505d207f40ff80dd026a060c01b80c98bd216c422440c585d2008c15040bf806e10dc06e942c80c32b0c56d846b0189014e06580bf0146018425884af035a001c0b88023019200bc0cc90a303f201d40298a73010a1404288850f0c2215cc29d853d075246bc0079069019e0354a0986e3030d038e6ce84d71b4103560d68117064e0432067d12926620432064c171035a07dc06580bf0146018425880850192067407840c9a32e03060a881ca817f06b4011823f007a01840518171035a3bbc0fc80750592014c1d58a730ac2055a030c171035a0ac42bf8061017e18143ac80c1033207e402980c9009e1b7c05d868122060ebc0e240c9818205c40d680bf2146008c1588605058205e2060c1ad02e202fc0ff81f708121b9c197403f807e02ec64640358002001c06d827920c6508c5ad825f118a0f3c01a40a3800e14b204fc53f0a76178a035c34300d5025629c80f300b9022604488e501de261a044c98111ca265c4128986810f0fc44c5408388d64cd203dcd9b1b42134c6ce4077930e271c484811d1501)) (q (ReplayFast.packedGroup 6 0x1e844d4800f13d20014575800700aa014c392801d03d5001e0008007004626a2002c07f001e003400485850f42001401e400f801e002c4ab400f95b60034244800113521e8401b90ef007201fc073807715d5002e0048585037200343d08031001600640324007800e27a4009800d0f42003c59b80430dfa01e4575400f80be004c56d8a6908de00ac0394007889a00343d080370132255c5528007002200343d080e516b6011c21f801500be00040a5806d00ce016c017800e800f004400a805f001a1e845ad876501ca1b3c3928099001200042268037132e24944c580871206001c4c887270092009c7ad40118022004e00089a8802300343d080e516b6011c21f801500be1d9422680370012255c5348af70c86188425292b9004100060088001001a1e8410c832d005a418c12f8b5b01a643c402c83cf002606bc1e9801703a6092c791904f2721005e02c80d3065a018c01a40138022016400687a101ca418c10c802d001216140e081e5052100464f4802d0012037456d895701d64b0456188010f8200a4004800d0f4200743928526800b00c4002400980ae2bf40088003001a1e844ab80dd001227a400b81ef28462a941278012801300343d080dd1f822b0c019872508921da458389a908a6000c4ab864700aa0134865907515d61ff457b8aa500121fc40358031145a00fc8468a6880232bf400687a11f822b0c00889a9005a006c02789568023015c00687a115fa3f04561802315b62c1c313801100a22bac4f484e9008a01a4a3d80b50fe21bf43bc895714d22154248817300ea2a9487b8070802300343d08fc115862b6c2358b0700f627a4a3d80e516b612244ab87690d9e0fac0048061145a29a411e803b04662bdc1a18011004a527201dc00d0f4203945ad86cf0ed21c44a3d80311f8201bc01d80d700821044025938880f700343d0807f1f822b0c075826d12ad015ea46805715f901d6222808280af0a7c00687a12846015a00dc01b0431015e00687a115b627a4323802908de014459b805f14d201cc03a802b12ae00b44d4405195b6015c3fe87f1001a1e845758051135200b44ab80eb2abd01a602291c100d100ee244820905b641949728ed304b248ba009c0130075009e013803a800f001c0444019800e0062035c00700d501e607a803a80cb019401d4077a5be00ea03ac0a9007501ce606803a80e3024c01d4039807200ea037c121007501b6038803a80d3127401d4067824a00ea031c007213901869af803a80bf0bec01d405da3a200ea02dc0070281015e96a803a80ab149401d4053a5d600ea028d2dd007501369a6803a8097001c8b74045965600ea01fd025007500ce0468fa8805702ac01d402981da00ea010c8cb00750036003803b001a011456d89e901da000c4ab8029005601fc21b844905422e5467f876520760084084874900e200fa014c007007601144f480ed001a2b6c0c2845b038633fa006c03b00520114006804b13d22bac11480a4805300ec13580450052119c245803312ae27a4075823b1585011601d8051009a0b7402282fb1b550146026802915b5013600f804d25122bf423d8050809b007c108832d000608240268017000605fc5528163086e34ea026c08d0076001c02d8071009a309c57e80db0b963072015c02b15d500a601d800d0066122c0158aeb160e255c06c82fb014a27a487880e700522b0c43b88590fbe01c409140298076036405289e90066255c240928900a50036014800d15861204776928912ae014e57e80518b9608d425f8dd501b6372a006c03b135200a487880e7160e4f9c235805112ae00e424a8859001a1f7c033812280a300ec23583eb2aaa4c2442a885715ee1fb4118819115f900a6583803b135227a496a8029014900360468489001a319c04d80c0805700ec00384f50056255c001803300a23bb401c806080a32b6c025c03b1352090c4f4402b80962c1c06e81070055013e07589e8805700ec015803b119229a2025c03b00962c1c42889a9151a29a405680ef1d96148c090404b960e00ec00389a909ea4b4499391b70dfa1fc4534885505b6012c56d845721c63cfc80080b7061a542c8018fe107860ae49a3404b80765554a548ac3017228b200bc437220d005624482548023001c025400f811a01fc12382dd001e143c2808096801f001c007801504e601aa007c00f0022502c08c804e802302342f48011090e0caa007c00f00b9005604690a30016026c003848709121b8c00b8014809f001c09e402f811a0d0c10481b9001e002c258802f022a0b62026c08d000e016c1a1815f0129012e0358094804b14e4012404985ba1d32023c44d1f590116226920880871134a424037801a088a019c00304cd00be00690a8805b001c0cd8003023d00ae4288a5480270dcc01580130ebe000c0bf80df1a6d00ae1b9875f000605fc015802d0c4e052c017941d01a2498c3d08aeb015a32540198491071a2ae2019c007144637e4602402f8c4e3ebc3fa8871093a2baa016c9a100571d0c0a783730ebe000caa740299db6214c3fe838305122a92013c6fd15d626a45348bbd0fea21c424e4025835604cc1fa4023888a008a010c50102d206c4006850d07e6184200fc00312ad0076046949e8037036ca114019805a45ba002c27b00090056003800b02ba005457e4011800e) (ReplayFast.packedGroup 1 0x289e90002007c001800a800b0024000801f0052017440087c10a4e0b5c000c001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28589 : (runProg 6 (evenMask 217) (s28589,get4 s28589 0) p28589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h60 h80 h88 h100 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u36 := (R (R (R (R (R Z5783 u56 56) u60 60) u100 100) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have good : Claims4 f s28589 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3464,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z618,Z5335,Z618,Z618⟩,⟨Z1445,Z6759,Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z7494,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z179,Z3713,Z179,Z179⟩,⟨Z979,(R (R Z5556 u60 60) u124 124),Z979,Z979⟩,⟨(R u93 Z1591 93),Z6874,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z7691,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z4815,Z334,Z334⟩,⟨Z1120,(R (R Z5860 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u104 Z1951 104),(R Z7083 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2754⟩,⟨⟨Z509,(R (R Z5099 u60 60) u124 124),Z509,Z509⟩,⟨Z1322,(R (R Z6310 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2187,(R (R Z7409 u16 16) u80 80),Z2187,Z2187⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z5397,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z7546,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z998,Z5636,Z998,Z998⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z7763,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4901 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1158,Z5986,Z1158,Z1158⟩,⟨(R (R u39 Z1998 39) u40 40),Z7168,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R Z2784 u120 120)⟩,⟨⟨Z542,(R (R Z5175 u60 60) u124 124),Z542,Z542⟩,⟨Z1349,Z6374,Z1349,Z1349⟩,⟨Z2223,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2223,Z2223⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,Z5434,Z894,Z894⟩,⟨(R u29 Z1501 29),Z6811,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z7594,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z281,Z3852,Z281,Z281⟩,⟨Z1024,(R (R Z5699 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u39 (R u36 Z1771 36) 39),Z6961,(R u39 (R u36 Z1771 36) 39),(R u39 (R u36 Z1771 36) 39)⟩,(R u49 Z2588 49)⟩,⟨⟨Z455,(R (R Z4988 u60 60) u124 124),Z455,Z455⟩,⟨Z1202,Z6066,Z1202,Z1202⟩,⟨(R u109 Z2122 109),(R Z7231 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2952⟩,⟨⟨Z562,Z5226,Z562,Z562⟩,⟨Z1383,Z6498,Z1383,Z1383⟩,⟨Z2243,(R (R Z7448 u16 16) u80 80),Z2243,Z2243⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z932 u81 81),Z5492,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1533 93),Z6843,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z7646 u88 88),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z297,(R (R Z4747 u56 56) u120 120),Z297,Z297⟩,⟨(R u93 Z1082 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u36 Z1834 36),(R (R Z7053 u16 16) u80 80),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z491,Z5066,Z491,Z491⟩,⟨(R u29 Z1266 29),Z6146,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2170,(R (R Z7306 u16 16) u80 80),Z2170,Z2170⟩,(R Z2996 u124 124)⟩,⟨⟨Z593,Z5296,Z593,Z593⟩,⟨Z1413,(R Z6719 u88 88),Z1413,Z1413⟩,⟨(R Z2291 u124 124),(R (R Z7473 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5347,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1453,Z6766,Z1453,Z1453⟩,⟨(R u109 Z2321 109),Z7500,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3725,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z985 u81 81),(R (R Z5577 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6880,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2522,Z7712,Z2522,Z2522⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4823 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1140,Z5875,Z1140,Z1140⟩,⟨Z1957,Z7102,Z1957,Z1957⟩,Z2759⟩,⟨⟨Z513,Z5115,Z513,Z513⟩,⟨Z1327,(R (R Z6322 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2197,(R (R Z7413 u16 16) u80 80),Z2197,Z2197⟩,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z724,(R (R Z5405 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1484 93),Z6793,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z7558,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3794,Z255,Z255⟩,⟨Z1002,(R (R Z5650 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u36 Z1723 36),(R (R Z6939 u16 16) u80 80),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2554 113),Z7777,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4934 u60 60) u124 124),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1172,Z6006,Z1172,Z1172⟩,⟨(R u104 Z2071 104),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u127 Z2831 127)⟩,⟨⟨Z546,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z546,Z546⟩,⟨Z1356,Z6394,Z1356,Z1356⟩,⟨Z2230,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2230,Z2230⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z907 u17 17),Z5441,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1505 29),(R Z6820 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z7602,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨Z1031,(R (R Z5721 u56 56) u120 120),Z1031,Z1031⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z6973 u88 88),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R u113 Z2603 113)⟩,⟨⟨Z466,(R (R Z4999 u60 60) u124 124),Z466,Z466⟩,⟨Z1207,Z6086,Z1207,Z1207⟩,⟨Z2145,Z7278,Z2145,Z2145⟩,(R Z2970 u60 60)⟩,⟨⟨Z567,Z5233,Z567,Z567⟩,⟨Z1395,Z6534,Z1395,Z1395⟩,⟨Z2249,(R (R Z7452 u16 16) u80 80),Z2249,Z2249⟩,Z3352⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3653,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z941,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z941,Z941⟩,⟨Z1552,Z6850,Z1552,Z1552⟩,⟨(R u104 Z2475 104),(R Z7651 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z303,Z4784,Z303,Z303⟩,⟨Z1096,(R (R Z5804 u60 60) u124 124),Z1096,Z1096⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,⟨⟨Z497,Z5073,Z497,Z497⟩,⟨(R u93 Z1287 93),Z6182,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R Z7336 u88 88),Z2174,Z2174⟩,(R u127 Z3037 127)⟩,⟨⟨Z600,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z600,Z600⟩,⟨Z1418,(R (R Z6733 u16 16) u80 80),Z1418,Z1418⟩,⟨(R u45 Z2297 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R Z692 u16 16),Z5357,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z6779 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7509 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z193 u100 100),Z3735,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z990,(R (R Z5584 u60 60) u124 124),Z990,Z990⟩,⟨Z1628,Z6898,Z1628,Z1628⟩,⟨(R u49 Z2526 49),Z7738,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4856 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1145 u88 88),Z5962,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1963 104),(R Z7111 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2770⟩,⟨⟨Z522,(R (R Z5135 u60 60) u124 124),Z522,Z522⟩,⟨Z1332,(R (R Z6338 u16 16) u80 80),Z1332,Z1332⟩,⟨Z2212,(R (R Z7419 u16 16) u80 80),Z2212,Z2212⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),(R (R Z5415 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z6801,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R Z7571 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z264,Z3811,Z264,Z264⟩,⟨Z1006,Z5661,Z1006,Z1006⟩,⟨Z1756,(R (R Z6944 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z7781,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,(R (R Z4948 u56 56) u120 120),Z406,Z406⟩,⟨Z1193,Z6030,Z1193,Z1193⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R Z7195 u16 16) u80 80),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z551,Z5201,Z551,Z551⟩,⟨Z1360,Z6426,Z1360,Z1360⟩,⟨Z2235,(R (R Z7437 u16 16) u80 80),Z2235,Z2235⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,(R (R Z5451 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1509 29),(R Z6826 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z7618,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R Z1038 u88 88),Z5736,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u36 Z1820 36),(R Z6981 u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u113 Z2613 113)⟩,⟨⟨Z476,(R (R Z5039 u60 60) u124 124),Z476,Z476⟩,⟨Z1215,Z6106,Z1215,Z1215⟩,⟨Z2152,(R (R Z7296 u16 16) u80 80),Z2152,Z2152⟩,Z2982⟩,⟨⟨Z574,Z5261,Z574,Z574⟩,⟨Z1404,Z6558,Z1404,Z1404⟩,⟨(R u36 Z2257 36),(R (R Z7458 u16 16) u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3375⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3675,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z959 u17 17),Z5514,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1564 29),Z6863,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),(R Z7657 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z314,Z4792,Z314,Z314⟩,⟨Z1102,(R (R Z5839 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u109 Z1917 109),(R (R Z7073 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z501,Z5081,Z501,Z501⟩,⟨(R Z1304 u81 81),(R (R Z6234 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,(R (R Z7398 u16 16) u80 80),Z2178,Z2178⟩,(R u127 Z3044 127)⟩,⟨⟨Z607,Z5314,Z607,Z607⟩,⟨Z1425,Z6741,Z1425,Z1425⟩,⟨(R u45 Z2302 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3503,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z696,(R (R Z5369 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1468 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z7532,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z994,(R (R Z5605 u60 60) u124 124),Z994,Z994⟩,⟨(R Z1632 u16 16),(R Z6920 u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2530 49),Z7751,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,(R (R Z4891 u60 60) u124 124),Z359,Z359⟩,⟨Z1149,Z5978,Z1149,Z1149⟩,⟨Z1968,Z7127,Z1968,Z1968⟩,Z2780⟩,⟨⟨Z534,Z5146,Z534,Z534⟩,⟨Z1342,(R Z6354 u88 88),Z1342,Z1342⟩,⟨Z2218,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2218,Z2218⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z773 u80 80),Z5426,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),(R Z6806 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z7578,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨Z1017,(R (R Z5689 u56 56) u120 120),Z1017,Z1017⟩,⟨(R (R Z1762 u97 97) u100 100),Z6950,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2578 49),Z7818,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4963 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1197 u88 88),Z6046,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z557,(R (R Z5218 u56 56) u120 120),Z557,Z557⟩,⟨Z1370,(R Z6458 u88 88),Z1370,Z1370⟩,⟨Z2239,(R (R Z7443 u16 16) u80 80),Z2239,Z2239⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z5475,Z927,Z927⟩,⟨(R u93 Z1529 93),Z6836,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7636 u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨(R u29 Z1050 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u36 Z1827 36),Z7017,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u113 Z2617 113)⟩,⟨⟨Z483,(R (R Z5052 u56 56) u120 120),Z483,Z483⟩,⟨(R Z1225 u56 56),(R Z6122 u88 88),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2159,(R (R Z7301 u16 16) u80 80),Z2159,Z2159⟩,Z2992⟩,⟨⟨Z581,(R (R Z5281 u56 56) u120 120),Z581,Z581⟩,⟨Z1409,Z6586,Z1409,Z1409⟩,⟨Z2272,(R (R Z7469 u16 16) u80 80),Z2272,Z2272⟩,Z3385⟩⟩,⟨⟨⟨Z172,Z3682,Z172,Z172⟩,⟨Z968,(R (R Z5528 u56 56) u120 120),Z968,Z968⟩,⟨(R u93 Z1581 93),Z6868,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7672 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z328,Z4802,Z328,Z328⟩,⟨Z1114,(R (R Z5848 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1943,(R (R Z7078 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2726 113)⟩,⟨⟨Z505,Z5090,Z505,Z505⟩,⟨Z1311,Z6270,Z1311,Z1311⟩,⟨Z2183,(R (R Z7402 u16 16) u80 80),Z2183,Z2183⟩,Z3169⟩,⟨⟨(R Z614 u80 80),(R (R Z5323 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1440,Z6750,Z1440,Z1440⟩,⟨(R u45 Z2308 45),(R Z7489 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5336 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1447,Z6760,Z1447,Z1447⟩,⟨(R u109 Z2317 109),Z7495,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3715,Z181,Z181⟩,⟨Z980,Z5557,Z980,Z980⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6875,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2512 113),Z7694,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z4817,Z340,Z340⟩,⟨Z1128,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z1128,Z1128⟩,⟨(R u104 Z1953 104),Z7091,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R Z2756 u56 56)⟩,⟨⟨Z510,Z5100,Z510,Z510⟩,⟨Z1323,(R (R Z6311 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2188,(R (R Z7410 u16 16) u80 80),Z2188,Z2188⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z720 u80 80),(R (R Z5399 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z7547,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z999,(R (R Z5644 u60 60) u124 124),Z999,Z999⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6935 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z7765,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4917 u56 56) u120 120),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1160,Z5990,Z1160,Z1160⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z7173 u16 16) u80 80),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R Z2786 u120 120)⟩,⟨⟨Z543,Z5176,Z543,Z543⟩,⟨Z1353,Z6378,Z1353,Z1353⟩,⟨Z2224,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2224,Z2224⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z904 u17 17),Z5436,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1502 29),Z6813,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7595,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z282,Z3854,Z282,Z282⟩,⟨Z1025,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z1025,Z1025⟩,⟨(R u36 Z1774 36),Z6968,(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R u49 Z2590 49)⟩,⟨⟨Z459,Z4991,Z459,Z459⟩,⟨Z1203,Z6074,Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z7258,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2965⟩,⟨⟨Z563,Z5230,Z563,Z563⟩,⟨Z1388,Z6510,Z1388,Z1388⟩,⟨(R u36 Z2244 36),(R (R Z7449 u16 16) u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z933 u81 81),(R (R Z5495 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1534 93),Z6845,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u104 Z2466 104),(R Z7647 u88 88),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z298,(R (R Z4764 u56 56) u120 120),Z298,Z298⟩,⟨(R u93 Z1083 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1838 36),Z7061,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z2677 u100 100) u120 120)⟩,⟨⟨Z492,(R (R Z5069 u56 56) u120 120),Z492,Z492⟩,⟨(R Z1278 u17 17),Z6154,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2171,Z7322,Z2171,Z2171⟩,(R Z2998 u124 124)⟩,⟨⟨Z594,(R (R Z5300 u60 60) u124 124),Z594,Z594⟩,⟨Z1414,Z6726,Z1414,Z1414⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7474 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5348 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1456,(R Z6767 u88 88),Z1456,Z1456⟩,⟨(R u109 Z2322 109),(R Z7501 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z190 u100 100),Z3726,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z986 u81 81),(R (R Z5578 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1606,Z6882,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z7734,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4835 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1142 u88 88),Z5919,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,Z7104,Z1960,Z1960⟩,(R Z2760 u56 56)⟩,⟨⟨Z515,(R (R Z5124 u60 60) u124 124),Z515,Z515⟩,⟨Z1328,(R (R Z6326 u16 16) u80 80),Z1328,Z1328⟩,⟨Z2198,(R (R Z7414 u16 16) u80 80),Z2198,Z2198⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),(R (R Z5409 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R Z6794 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z7567 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3795,Z261,Z261⟩,⟨Z1003,Z5654,Z1003,Z1003⟩,⟨(R u36 Z1725 36),(R (R Z6940 u16 16) u80 80),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2555 113),Z7778,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4939,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1186,Z6014,Z1186,Z1186⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R Z7191 u16 16) u80 80),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z547,(R (R Z5188 u56 56) u120 120),Z547,Z547⟩,⟨Z1357,(R Z6402 u88 88),Z1357,Z1357⟩,⟨Z2231,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2231,Z2231⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z908 u17 17),Z5443,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1506 29),(R Z6822 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7604,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z286,Z3866,Z286,Z286⟩,⟨Z1035,(R (R Z5722 u60 60) u124 124),Z1035,Z1035⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6977 u88 88),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R u113 Z2604 113)⟩,⟨⟨Z471,(R (R Z5008 u56 56) u120 120),Z471,Z471⟩,⟨Z1209,Z6090,Z1209,Z1209⟩,⟨Z2146,(R (R Z7293 u16 16) u80 80),Z2146,Z2146⟩,(R Z2972 u60 60)⟩,⟨⟨Z568,(R (R Z5243 u56 56) u120 120),Z568,Z568⟩,⟨Z1396,Z6542,Z1396,Z1396⟩,⟨(R u36 Z2251 36),(R (R Z7454 u16 16) u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3357⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3671,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z944,(R (R Z5504 u56 56) u120 120),Z944,Z944⟩,⟨(R u29 Z1554 29),Z6851,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2478 104),(R Z7653 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z308,Z4785,Z308,Z308⟩,⟨Z1098,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1098,Z1098⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2681⟩,⟨⟨Z498,Z5074,Z498,Z498⟩,⟨(R u93 Z1292 93),Z6194,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,(R Z7338 u88 88),Z2175,Z2175⟩,(R u127 Z3038 127)⟩,⟨⟨Z601,(R (R Z5308 u56 56) u120 120),Z601,Z601⟩,⟨Z1419,Z6734,Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R (R Z7478 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z693 u16 16),(R (R Z5359 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z6780 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2329,Z7516,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3738,Z194,Z194⟩,⟨Z991,Z5587,Z991,Z991⟩,⟨(R Z1629 u16 16),Z6900,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2527 49),Z7740,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,(R (R Z4872 u56 56) u120 120),Z353,Z353⟩,⟨Z1146,Z5966,Z1146,Z1146⟩,⟨(R u104 Z1965 104),(R Z7113 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2777⟩,⟨⟨Z524,Z5141,Z524,Z524⟩,⟨Z1335,(R (R Z6342 u16 16) u80 80),Z1335,Z1335⟩,⟨Z2213,(R (R Z7420 u16 16) u80 80),Z2213,Z2213⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z750,Z5418,Z750,Z750⟩,⟨(R u93 Z1490 93),Z6802,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z7572 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z266,Z3813,Z266,Z266⟩,⟨Z1007,(R (R Z5676 u56 56) u120 120),Z1007,Z1007⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z6945 u16 16) u80 80),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2574,Z7782,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4949 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1194,Z6034,Z1194,Z1194⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R Z7196 u16 16) u80 80),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,(R u113 Z2927 113)⟩,⟨⟨Z554,(R (R Z5204 u56 56) u120 120),Z554,Z554⟩,⟨Z1362,Z6434,Z1362,Z1362⟩,⟨Z2236,(R (R Z7438 u16 16) u80 80),Z2236,Z2236⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,(R (R Z5460 u56 56) u120 120),Z923,Z923⟩,⟨(R u29 Z1510 29),(R Z6827 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7620,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨(R Z1040 u88 88),(R (R Z5739 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u36 Z1821 36),Z6989,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2614 113)⟩,⟨⟨Z477,(R (R Z5044 u60 60) u124 124),Z477,Z477⟩,⟨Z1218,(R (R Z6110 u16 16) u80 80),Z1218,Z1218⟩,⟨Z2156,(R (R Z7297 u16 16) u80 80),Z2156,Z2156⟩,Z2989⟩,⟨⟨Z575,(R (R Z5264 u56 56) u120 120),Z575,Z575⟩,⟨Z1406,Z6566,Z1406,Z1406⟩,⟨(R u36 Z2260 36),(R (R Z7459 u16 16) u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3378⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3677,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z960 u17 17),(R (R Z5517 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1565 29),Z6864,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),(R Z7659 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z317,(R (R Z4795 u56 56) u120 120),Z317,Z317⟩,⟨Z1107,(R (R Z5840 u60 60) u124 124),Z1107,Z1107⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7075 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z502,(R (R Z5084 u56 56) u120 120),Z502,Z502⟩,⟨Z1307,Z6238,Z1307,Z1307⟩,⟨Z2179,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2179,Z2179⟩,(R Z3049 u124 124)⟩,⟨⟨Z611,Z5316,Z611,Z611⟩,⟨Z1427,Z6743,Z1427,Z1427⟩,⟨(R u45 Z2303 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z714,(R (R Z5370 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1469 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z7533,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z995,(R (R Z5621 u56 56) u120 120),Z995,Z995⟩,⟨(R (R Z1653 u80 80) u88 88),Z6925,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z7754,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z365,(R (R Z4895 u60 60) u124 124),Z365,Z365⟩,⟨Z1151,(R Z5981 u88 88),Z1151,Z1151⟩,⟨Z1969,Z7128,Z1969,Z1969⟩,(R Z2781 u120 120)⟩,⟨⟨Z536,(R (R Z5161 u56 56) u120 120),Z536,Z536⟩,⟨Z1344,Z6358,Z1344,Z1344⟩,⟨Z2219,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2219,Z2219⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨Z87,Z3566,Z87,Z87⟩,⟨(R Z774 u80 80),(R (R Z5427 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),Z6807,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),Z7579,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z275,Z3830,Z275,Z275⟩,⟨Z1018,(R (R Z5690 u60 60) u124 124),Z1018,Z1018⟩,⟨(R Z1763 u97 97),Z6956,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2579 49),Z7823,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4964,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1198 u88 88),Z6050,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z559,(R (R Z5219 u60 60) u124 124),Z559,Z559⟩,⟨Z1380,(R Z6470 u88 88),Z1380,Z1380⟩,⟨Z2240,(R (R Z7444 u16 16) u80 80),Z2240,Z2240⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,(R (R Z5478 u60 60) u124 124),Z928,Z928⟩,⟨(R u93 Z1530 93),Z6839,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2458 u16 16),(R Z7637 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z294,Z3879,Z294,Z294⟩,⟨(R u93 Z1070 93),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u36 Z1828 36),(R (R Z7038 u16 16) u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2628⟩,⟨⟨Z486,(R (R Z5054 u60 60) u124 124),Z486,Z486⟩,⟨(R Z1226 u56 56),Z6130,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2164,(R (R Z7302 u16 16) u80 80),Z2164,Z2164⟩,(R Z2993 u124 124)⟩,⟨⟨Z585,(R (R Z5282 u60 60) u124 124),Z585,Z585⟩,⟨Z1410,Z6630,Z1410,Z1410⟩,⟨Z2275,(R (R Z7470 u16 16) u80 80),Z2275,Z2275⟩,Z3392⟩⟩,⟨⟨⟨Z173,Z3684,Z173,Z173⟩,⟨Z969,(R (R Z5538 u56 56) u120 120),Z969,Z969⟩,⟨(R u93 Z1582 93),Z6869,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R Z7673 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z329,Z4804,Z329,Z329⟩,⟨Z1116,(R (R Z5850 u60 60) u124 124),Z1116,Z1116⟩,⟨(R Z1945 u40 40),(R (R Z7079 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2731 u125 125)⟩,⟨⟨Z506,Z5093,Z506,Z506⟩,⟨Z1315,(R (R Z6294 u16 16) u80 80),Z1315,Z1315⟩,⟨Z2184,(R (R Z7404 u16 16) u80 80),Z2184,Z2184⟩,Z3180⟩,⟨⟨Z615,(R (R Z5324 u60 60) u124 124),Z615,Z615⟩,⟨Z1441,Z6751,Z1441,Z1441⟩,⟨(R u45 Z2312 45),Z7490,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5340,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,Z6761,Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z7496,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,⟨(R Z983 u81 81),(R (R Z5568 u56 56) u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1593 93),Z6877,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z7698,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z4819,Z343,Z343⟩,⟨Z1131,(R (R Z5866 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u104 Z1954 104),Z7094,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R Z2757 u56 56)⟩,⟨⟨Z511,(R (R Z5111 u56 56) u120 120),Z511,Z511⟩,⟨Z1324,(R (R Z6314 u16 16) u80 80),Z1324,Z1324⟩,⟨Z2189,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2189,Z2189⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),(R (R Z5400 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z7552,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1000,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z1000,Z1000⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6936 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z7767,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4918 u60 60) u124 124),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1167,Z5994,Z1167,Z1167⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7176 u88 88),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2787⟩,⟨⟨Z544,(R (R Z5179 u56 56) u120 120),Z544,Z544⟩,⟨Z1354,Z6382,Z1354,Z1354⟩,⟨Z2225,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2225,Z2225⟩,(R (R (R Z3289 u56 56) u60 60) u63 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z905 u17 17),(R (R Z5439 u56 56) u120 120),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1503 29),Z6815,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z7598,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z283,Z3855,Z283,Z283⟩,⟨Z1029,(R (R Z5703 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1811,Z6970,Z1811,Z1811⟩,(R u49 Z2591 49)⟩,⟨⟨Z460,Z4995,Z460,Z460⟩,⟨Z1204,Z6078,Z1204,Z1204⟩,⟨(R Z2133 u97 97),Z7273,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2967 u60 60)⟩,⟨⟨Z564,(R (R Z5231 u56 56) u120 120),Z564,Z564⟩,⟨Z1389,Z6515,Z1389,Z1389⟩,⟨Z2246,(R (R Z7450 u16 16) u80 80),Z2246,Z2246⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,⟨(R Z934 u81 81),(R (R Z5496 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1535 93),Z6847,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u104 Z2469 104),(R Z7649 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z299,(R (R Z4765 u60 60) u124 124),Z299,Z299⟩,⟨(R Z1091 u81 81),Z5800,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R u36 Z1839 36) u40 40),Z7064,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,(R (R Z2678 u100 100) u124 124)⟩,⟨⟨Z495,(R (R Z5070 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1281 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2172,Z7323,Z2172,Z2172⟩,Z2999⟩,⟨⟨Z595,Z5301,Z595,Z595⟩,⟨Z1415,Z6728,Z1415,Z1415⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z7475 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5349 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1460,Z6770,Z1460,Z1460⟩,⟨(R u109 Z2324 109),(R Z7503 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3729,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z988 u81 81),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1624,Z6883,Z1624,Z1624⟩,⟨(R u49 Z2524 49),Z7735,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4846 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1143 u88 88),Z5954,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1961 104),(R Z7108 u88 88),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2768⟩,⟨⟨Z518,Z5125,Z518,Z518⟩,⟨Z1329,(R (R Z6330 u16 16) u80 80),Z1329,Z1329⟩,⟨Z2199,(R (R Z7416 u16 16) u80 80),Z2199,Z2199⟩,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z6797,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z7568 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z262,Z3800,Z262,Z262⟩,⟨Z1004,(R (R Z5659 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1737 u33 33),(R (R Z6941 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2556 113),Z7779,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4940,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1187,Z6018,Z1187,Z1187⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R Z7192 u16 16) u80 80),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,Z2893⟩,⟨⟨Z548,(R (R Z5190 u60 60) u124 124),Z548,Z548⟩,⟨Z1358,Z6410,Z1358,Z1358⟩,⟨Z2232,(R (R Z7434 u16 16) u80 80),Z2232,Z2232⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z920,Z5448,Z920,Z920⟩,⟨(R u29 Z1507 29),(R Z6823 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z7612,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R Z1036 u88 88),(R (R Z5734 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6979 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u113 Z2605 113)⟩,⟨⟨Z472,(R (R Z5009 u60 60) u124 124),Z472,Z472⟩,⟨Z1212,Z6094,Z1212,Z1212⟩,⟨Z2150,(R (R Z7294 u16 16) u80 80),Z2150,Z2150⟩,Z2978⟩,⟨⟨Z569,(R (R Z5244 u60 60) u124 124),Z569,Z569⟩,⟨Z1401,Z6546,Z1401,Z1401⟩,⟨(R u36 Z2253 36),(R (R Z7455 u16 16) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3359⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3672,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z957 u17 17),(R (R Z5506 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1555 29),Z6853,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),(R Z7654 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u39 Z309 39),Z4787,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1099,(R (R Z5812 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u109 Z1905 109),(R (R Z7071 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z499,Z5077,Z499,Z499⟩,⟨(R u93 Z1293 93),Z6198,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z7378,Z2176,Z2176⟩,(R u127 Z3042 127)⟩,⟨⟨Z605,(R (R Z5310 u60 60) u124 124),Z605,Z605⟩,⟨Z1421,Z6735,Z1421,Z1421⟩,⟨(R u45 Z2300 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z694 u16 16),(R (R Z5360 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1464 u124 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2330 45),Z7521,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z992,(R (R Z5595 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1630 u16 16),Z6914,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2528 49),Z7748,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,(R (R Z4873 u60 60) u124 124),Z354,Z354⟩,⟨(R Z1147 u88 88),(R (R Z5970 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1966 104),(R Z7115 u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2778⟩,⟨⟨Z525,(R (R Z5144 u56 56) u120 120),Z525,Z525⟩,⟨Z1337,(R (R Z6346 u16 16) u80 80),Z1337,Z1337⟩,⟨Z2214,(R (R Z7421 u16 16) u80 80),Z2214,Z2214⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z771 u80 80),Z5420,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z6803,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R Z7573 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z267,Z3816,Z267,Z267⟩,⟨Z1008,(R (R Z5677 u60 60) u124 124),Z1008,Z1008⟩,⟨(R (R Z1760 u97 97) u100 100),(R Z6947 u88 88),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2575,Z7788,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z4954,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1195 u88 88),Z6038,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,(R (R Z7197 u16 16) u80 80),Z2083,Z2083⟩,(R u113 Z2928 113)⟩,⟨⟨Z555,Z5213,Z555,Z555⟩,⟨Z1368,(R Z6450 u88 88),Z1368,Z1368⟩,⟨Z2237,(R (R Z7439 u16 16) u80 80),Z2237,Z2237⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,(R (R Z5461 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1527 93),(R Z6828 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z7633 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨(R Z1041 u88 88),(R (R Z5740 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u36 Z1822 36),Z7004,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u113 Z2615 113)⟩,⟨⟨Z478,(R (R Z5047 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1223 u56 56),Z6114,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2157,(R (R Z7298 u16 16) u80 80),Z2157,Z2157⟩,Z2990⟩,⟨⟨Z579,(R (R Z5265 u60 60) u124 124),Z579,Z579⟩,⟨Z1407,Z6574,Z1407,Z1407⟩,⟨(R Z2265 u60 60),(R (R Z7460 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3382⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3679,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z962 u17 17),(R (R Z5518 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1567 29),Z6865,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),(R Z7667 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4796 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1108,(R (R Z5844 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1924,(R (R Z7076 u16 16) u80 80),Z1924,Z1924⟩,(R u113 Z2719 113)⟩,⟨⟨Z503,(R (R Z5085 u60 60) u124 124),Z503,Z503⟩,⟨Z1309,Z6254,Z1309,Z1309⟩,⟨Z2180,(R (R Z7400 u16 16) u80 80),Z2180,Z2180⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z612 u80 80),Z5318,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1430,Z6745,Z1430,Z1430⟩,⟨(R u45 Z2304 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z715,(R (R Z5386 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1470 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z7534,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z996,(R (R Z5622 u60 60) u124 124),Z996,Z996⟩,⟨(R Z1654 u88 88),(R (R Z6932 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),Z7758,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1154,(R Z5982 u88 88),Z1154,Z1154⟩,⟨Z1975,Z7153,Z1975,Z1975⟩,(R Z2782 u120 120)⟩,⟨⟨Z539,(R (R Z5162 u60 60) u124 124),Z539,Z539⟩,⟨Z1347,Z6362,Z1347,Z1347⟩,⟨Z2220,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2220,Z2220⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z776,(R (R Z5428 u60 60) u124 124),Z776,Z776⟩,⟨(R (R u93 Z1499 93) u125 125),Z6808,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),Z7582,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z276,Z3843,Z276,Z276⟩,⟨Z1019,(R (R Z5694 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1765,Z6958,Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z7824,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4979,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1199 u88 88),Z6058,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R Z7215 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2942 u125 125)⟩,⟨⟨Z560,Z5220,Z560,Z560⟩,⟨Z1381,(R Z6478 u88 88),Z1381,Z1381⟩,⟨Z2241,(R (R Z7446 u16 16) u80 80),Z2241,Z2241⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z930 u81 81),(R (R Z5490 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1531 93),Z6841,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z7643 u88 88),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z295,Z3881,Z295,Z295⟩,⟨(R u93 Z1076 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u36 Z1832 36),Z7039,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z488,Z5057,Z488,Z488⟩,⟨Z1254,Z6134,Z1254,Z1254⟩,⟨Z2165,(R (R Z7304 u16 16) u80 80),Z2165,Z2165⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z588 u16 16),(R (R Z5294 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z6658,Z1411,Z1411⟩,⟨Z2281,(R (R Z7471 u16 16) u80 80),Z2281,Z2281⟩,Z3393⟩⟩,⟨⟨⟨Z175,Z3708,Z175,Z175⟩,⟨Z970,Z5552,Z970,Z970⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6871,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2507 113),Z7688,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z331,(R (R Z4809 u56 56) u120 120),Z331,Z331⟩,⟨Z1117,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1117,Z1117⟩,⟨(R Z1946 u40 40),(R (R Z7080 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2734⟩,⟨⟨Z507,Z5095,Z507,Z507⟩,⟨Z1316,(R (R Z6298 u16 16) u80 80),Z1316,Z1316⟩,⟨Z2185,(R (R Z7405 u16 16) u80 80),Z2185,Z2185⟩,Z3181⟩,⟨⟨(R Z616 u80 80),Z5325,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1442,(R Z6752 u88 88),Z1442,Z1442⟩,⟨(R u109 Z2313 109),Z7491,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5341,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,(R (R Z6764 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z7498,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z188,Z3719,Z188,Z188⟩,⟨(R Z984 u81 81),(R (R Z5569 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6878,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7699,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z347,(R (R Z4822 u56 56) u120 120),Z347,Z347⟩,⟨Z1139,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1139,Z1139⟩,⟨Z1956,(R Z7095 u88 88),Z1956,Z1956⟩,(R Z2758 u56 56)⟩,⟨⟨Z512,(R (R Z5112 u60 60) u124 124),Z512,Z512⟩,⟨Z1325,(R (R Z6315 u16 16) u80 80),Z1325,Z1325⟩,⟨Z2193,(R (R Z7412 u16 16) u80 80),Z2193,Z2193⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z722,(R (R Z5404 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1483 29),(R (R Z6792 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z7554,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1001,(R (R Z5648 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1712,(R (R Z6937 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7776,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,(R (R Z4933 u56 56) u120 120),Z380,Z380⟩,⟨Z1169,Z6002,Z1169,Z1169⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z7189 u16 16) u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u127 Z2828 127)⟩,⟨⟨Z545,(R (R Z5180 u60 60) u124 124),Z545,Z545⟩,⟨Z1355,Z6386,Z1355,Z1355⟩,⟨Z2229,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2229,Z2229⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z906 u17 17),(R (R Z5440 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1504 29),(R Z6819 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7600,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z284,Z3857,Z284,Z284⟩,⟨Z1030,(R (R Z5705 u60 60) u124 124),Z1030,Z1030⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z6972 u88 88),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u113 Z2602 113)⟩,⟨⟨Z465,(R (R Z4998 u56 56) u120 120),Z465,Z465⟩,⟨Z1206,Z6082,Z1206,Z1206⟩,⟨Z2136,Z7275,Z2136,Z2136⟩,(R Z2969 u60 60)⟩,⟨⟨Z565,(R (R Z5232 u60 60) u124 124),Z565,Z565⟩,⟨Z1394,Z6518,Z1394,Z1394⟩,⟨(R u36 Z2247 36),(R (R Z7451 u16 16) u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z936,(R (R Z5500 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1536 93),Z6849,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u104 Z2472 104),(R Z7650 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z300,(R (R Z4781 u60 60) u124 124),Z300,Z300⟩,⟨Z1095,(R (R Z5803 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1871,(R (R Z7068 u16 16) u80 80),Z1871,Z1871⟩,(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,⟨⟨Z496,Z5071,Z496,Z496⟩,⟨(R u93 Z1286 93),Z6178,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2173,(R Z7333 u88 88),Z2173,Z2173⟩,(R Z3023 u60 60)⟩,⟨⟨Z599,(R (R Z5304 u60 60) u124 124),Z599,Z599⟩,⟨Z1416,Z6731,Z1416,Z1416⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7476 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3495,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z671,Z5352,Z671,Z671⟩,⟨(R Z1461 u124 124),Z6774,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2326 109),(R Z7506 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z192 u100 100),Z3733,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z989,(R (R Z5582 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1627 u16 16),(R (R Z6886 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),Z7736,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4855 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1144 u88 88),Z5958,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1962 104),(R Z7109 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2769⟩,⟨⟨Z519,Z5127,Z519,Z519⟩,⟨Z1330,(R (R Z6334 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2209,(R (R Z7417 u16 16) u80 80),Z2209,Z2209⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),(R (R Z5413 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),Z6799,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z7569 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z263,Z3810,Z263,Z263⟩,⟨Z1005,(R (R Z5660 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1755,(R (R Z6943 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7780,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4941,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1190,Z6026,Z1190,Z1190⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R Z7193 u16 16) u80 80),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,(R u49 Z2895 49)⟩,⟨⟨Z550,Z5194,Z550,Z550⟩,⟨Z1359,Z6414,Z1359,Z1359⟩,⟨Z2233,(R (R Z7435 u16 16) u80 80),Z2233,Z2233⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z921,(R (R Z5450 u56 56) u120 120),Z921,Z921⟩,⟨(R u29 Z1508 29),(R Z6824 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7613,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,⟨(R Z1037 u88 88),(R (R Z5735 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6980 u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2612 113)⟩,⟨⟨Z475,(R (R Z5038 u56 56) u120 120),Z475,Z475⟩,⟨Z1213,Z6102,Z1213,Z1213⟩,⟨Z2151,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2151,Z2151⟩,Z2979⟩,⟨⟨Z573,(R (R Z5255 u60 60) u124 124),Z573,Z573⟩,⟨Z1402,Z6554,Z1402,Z1402⟩,⟨Z2255,(R (R Z7456 u16 16) u80 80),Z2255,Z2255⟩,Z3373⟩⟩,⟨⟨⟨Z158,Z3674,Z158,Z158⟩,⟨(R Z958 u17 17),Z5512,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1556 29),Z6855,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R Z7655 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4788,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1101,(R (R Z5814 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R (R Z7072 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z500,Z5079,Z500,Z500⟩,⟨(R u93 Z1299 93),Z6210,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z7383,Z2177,Z2177⟩,(R u127 Z3043 127)⟩,⟨⟨Z606,Z5313,Z606,Z606⟩,⟨Z1424,(R Z6736 u88 88),Z1424,Z1424⟩,⟨(R u45 Z2301 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z695 u16 16),Z5368,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z6782 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2331 45),Z7525,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z993,Z5603,Z993,Z993⟩,⟨(R Z1631 u16 16),(R (R Z6917 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2529 49),Z7749,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,(R (R Z4886 u60 60) u124 124),Z356,Z356⟩,⟨Z1148,Z5974,Z1148,Z1148⟩,⟨Z1967,(R Z7117 u88 88),Z1967,Z1967⟩,Z2779⟩,⟨⟨Z531,(R (R Z5145 u60 60) u124 124),Z531,Z531⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,⟨Z2217,(R (R Z7422 u16 16) u80 80),Z2217,Z2217⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z772 u80 80),Z5422,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),Z6805,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z7575 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z268,Z3817,Z268,Z268⟩,⟨Z1009,Z5678,Z1009,Z1009⟩,⟨(R (R Z1761 u97 97) u100 100),Z6949,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u49 Z2576 49),Z7790,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4957,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1196 u88 88),(R (R Z6042 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z556,Z5216,Z556,Z556⟩,⟨Z1369,(R Z6454 u88 88),Z1369,Z1369⟩,⟨Z2238,(R (R Z7442 u16 16) u80 80),Z2238,Z2238⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z5462,Z926,Z926⟩,⟨(R u93 Z1528 93),Z6830,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2456 u40 40),(R Z7634 u88 88),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,⟨(R u29 Z1044 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z1826 36),Z7006,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u113 Z2616 113)⟩,⟨⟨Z481,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z481,Z481⟩,⟨(R Z1224 u56 56),Z6118,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2158,(R (R Z7300 u16 16) u80 80),Z2158,Z2158⟩,Z2991⟩,⟨⟨Z580,Z5279,Z580,Z580⟩,⟨Z1408,Z6578,Z1408,Z1408⟩,⟨Z2269,(R (R Z7468 u16 16) u80 80),Z2269,Z2269⟩,Z3384⟩⟩,⟨⟨⟨Z162,Z3680,Z162,Z162⟩,⟨Z967,Z5526,Z967,Z967⟩,⟨(R u93 Z1580 93),Z6866,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),(R Z7670 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z321,Z4799,Z321,Z321⟩,⟨Z1111,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z1111,Z1111⟩,⟨Z1941,(R (R Z7077 u16 16) u80 80),Z1941,Z1941⟩,(R u113 Z2720 113)⟩,⟨⟨Z504,Z5089,Z504,Z504⟩,⟨Z1310,Z6258,Z1310,Z1310⟩,⟨Z2182,(R (R Z7401 u16 16) u80 80),Z2182,Z2182⟩,Z3158⟩,⟨⟨(R Z613 u80 80),Z5322,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1437 u60 60),(R (R Z6749 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2306 45),(R (R Z7487 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),Z5388,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z7536,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z997,(R (R Z5635 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1655 u80 80),(R (R Z6933 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z7762,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4899 u56 56) u120 120),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1155,(R Z5983 u88 88),Z1155,Z1155⟩,⟨(R u39 Z1996 39),Z7157,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2783 u120 120)⟩,⟨⟨Z541,(R (R Z5174 u56 56) u120 120),Z541,Z541⟩,⟨Z1348,Z6366,Z1348,Z1348⟩,⟨Z2222,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2222,Z2222⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,Z5429,Z883,Z883⟩,⟨Z1500,Z6809,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7587,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z277,Z3847,Z277,Z277⟩,⟨Z1023,(R (R Z5695 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u39 (R u36 Z1770 36) 39),(R Z6959 u88 88),(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u49 Z2587 49),Z7834,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4980,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1200,Z6062,Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z7228 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2946⟩,⟨⟨Z561,Z5224,Z561,Z561⟩,⟨Z1382,Z6494,Z1382,Z1382⟩,⟨Z2242,(R (R Z7447 u16 16) u80 80),Z2242,Z2242⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z931 u81 81),(R (R Z5491 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1532 93),Z6842,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z7645 u88 88),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z296,Z3888,Z296,Z296⟩,⟨(R u93 Z1077 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u36 Z1833 36),Z7050,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨⟨Z489,Z5062,Z489,Z489⟩,⟨(R u29 Z1255 29),Z6142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,(R (R Z7305 u16 16) u80 80),Z2166,Z2166⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z5295 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1412,(R (R Z6716 u16 16) u80 80),Z1412,Z1412⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7472 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3395⟩⟩,⟨⟨⟨Z178,Z3710,Z178,Z178⟩,⟨Z971,(R (R Z5555 u56 56) u120 120),Z971,Z971⟩,⟨(R u93 Z1590 93),Z6873,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z7690,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z332,(R (R Z4810 u60 60) u124 124),Z332,Z332⟩,⟨Z1119,(R (R Z5858 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1948 u40 40),(R (R Z7081 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2742⟩,⟨⟨Z508,(R (R Z5098 u56 56) u120 120),Z508,Z508⟩,⟨Z1321,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1321,Z1321⟩,⟨Z2186,(R (R Z7406 u16 16) u80 80),Z2186,Z2186⟩,Z3182⟩,⟨⟨(R Z617 u80 80),Z5329,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1444,Z6755,Z1444,Z1444⟩,⟨(R u109 Z2314 109),Z7492,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28589 ok28589)
