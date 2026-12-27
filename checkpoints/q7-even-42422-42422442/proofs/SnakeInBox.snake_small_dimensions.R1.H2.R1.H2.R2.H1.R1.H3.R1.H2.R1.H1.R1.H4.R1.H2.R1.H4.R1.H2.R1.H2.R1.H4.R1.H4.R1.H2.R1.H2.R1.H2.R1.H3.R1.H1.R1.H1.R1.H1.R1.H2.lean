import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39489 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195139) (lf 140749300564016) (lf 155655)) (node (lf 10268876937) (lf 85772107743256) (lf 10268876937) (lf 10268876937)) (node (lf 4362592287) (lf 9371765739143089799212) (lf 4362592287) (lf 4362592287)) (node (lf 193522637217872) (lf 1044926383417786406) (lf 193522637217872) (lf 193522637217872))) (node (node (lf 1138699) (lf 3260711) (lf 8707746009480191049784) (lf 1138699)) (node (lf 1035927981531652230) (lf 6346391615862070296604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477237857751449668) (lf 9371900851529957670964) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1908841) (lf 1099009161364930670) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446929) (lf 9371909845535072895004) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 698136016694919176) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 7674737322161552801800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657349) (lf 7084252365015470014480) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 882790749048438804) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783987) (lf 7674728321559367811092) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 114362497499206) (lf 2483134469)) (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 131952938975276) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 882806692436803640) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 9445777908613570691140) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 116558702215196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 112162400469046) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 7674512142180183867400) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10035389090457605750796) (lf 3162479) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080969475564880016) (lf 6715389548831227346974) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16174948497) (lf 1130517864806744072) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363561) (lf 90169349013516) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30238650343447) (lf 98965710602256) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 105565196386356) (lf 106115288719513) (lf 106115288719513)) (node (lf 778267) (lf 1130531059885998102) (lf 778267) (lf 778267)) (node (lf 2105591) (lf 134150485868566) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3195157) (lf 135255768875116) (lf 1105927)) (node (lf 8191210140077751713934) (lf 9371720692151699734552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119024) (lf 7822284274044454305838) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3506497) (lf 9003074085033454960744) (lf 112711552835717)) (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 7896161332227578953792) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 91268592222216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 936845489248256140) (lf 3252619) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864341) (lf 7527082316872943042590) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1130500272888872972) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 101164599672846) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118208171548823) (lf 6715398548333900709904) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 1572928) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 16845930564) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 8707800033984021921814) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 8560172052492199690288) (lf 13355835527)) (node (lf 125356406513796) (lf 7822284261949826400280) (lf 125356406513796) (lf 125356406513796)) (node (lf 5839052807) (lf 7084369478396991160372) (lf 5839052807) (lf 5839052807)) (node (lf 7449927751) (lf 1130531063778312272) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961376916589078724614) (lf 3424597) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7010555477762724118670) (lf 9371765730346996776988) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 131955086458956) (lf 14966988999) (lf 14966988999)) (node (lf 16040943791) (lf 7305703361494888349704) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 83572547584016) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 7822338308443889827870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 747682759824424974) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403389523623988) (lf 101165002326036) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1253401) (lf 7527136352371890192400) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 7084333445201925619756) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1130504672546062372) (lf 8523603999) (lf 8523603999)) (node (lf 70927023743041) (lf 140748495257636) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 127555697705016) (lf 1138821)) (node (lf 237595) (lf 8855139800492854706200) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 8855301941074556616748) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 1130534359494672422) (lf 17248821469) (lf 17248821469))) (node (node (lf 13624254603) (lf 3391789) (lf 8560181064089500958776) (lf 13624254603)) (node (lf 11745468587) (lf 7526983236581629083676) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 123157382692916) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 5460866824533992112136) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030849709) (lf 94568603549726) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 10402988040) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186193) (lf 8560226073697495678984) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339626117) (lf 86871082516496) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 131952938975276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761493) (lf 1130517865612050452) (lf 1761493) (lf 1761493)) (node (lf 17114783959) (lf 8560181044298291658772) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 135253218738246) (lf 4630814725)) (node (lf 990895282651873428) (lf 112160387203096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 70922862534705) (lf 7527082325669036064814) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 1130517868027969592) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3211577) (lf 9445669823322025230406) (lf 112709673787531)) (node (lf 97318390243469) (lf 139648446742556) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 116560447045686) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 9002677715489687502856) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316511015053) (lf 3309935) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920813158069854226) (lf 7895981169550786134046) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 132506252353681) (lf 1071941932593037320) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 114358605185036) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 30238650327059) (lf 116557896908816) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 1474612) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 11007123492) (lf 1827037) (lf 1827037)) (node (lf 17248985321) (lf 8560036930209727168534) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1543626759) (lf 3211543) (lf 135256305746036) (lf 1543626759)) (node (lf 55528894275589) (lf 9371729699350954491928) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 9371810776238875213870) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1153029267149291588) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 6715425576528734748700) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 8855401031261475225664) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584177088541540398) (lf 108860778528776) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 9371756724247253647390) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531287650685304852) (lf 1044920335097200652) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1990771) (lf 7674593210272011567118) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 8855220860888101011472) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 131955086458956) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 15570526312) (lf 15101305037) (lf 15101305037)) (node (lf 70927023792239) (lf 9445669796933746163734) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 7305658333200028598407) (lf 3473695) (lf 8707800048277673082928) (lf 7305658333200028598407)) (node (lf 1324087980348203014) (lf 8855355973274968883224) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15503777927) (lf 7527136372163099492404) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 1098992668690514000) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956875) (lf 3424599) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715618958) (lf 105563585773596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 9371909876321398472788) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 7231952413996934955016) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 7084234350616960499728) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 116558836432926) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 936833944174329870) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 127553281785876) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759285257) (lf 9371810759746200797200) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 95669054717996) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 1044925283906158628) (lf 1827031) (lf 1827031)) (node (lf 17249067233) (lf 130853024677926) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 140749837434936) (lf 1204363)) (node (lf 1302683) (lf 6420178589958019465240) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 9371864818334892130348) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 891809493645049904) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3359023) (lf 7674737355146901635140) (lf 1155085)) (node (lf 15772016811) (lf 86871887822876) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 7527136373262611120182) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 5460875831733246869512) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3211625) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751766673) (lf 105563719991326) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223377) (lf 792718755695558664) (lf 6510223377) (lf 6510223377)) (node (lf 70926084153393) (lf 8781713103371979554824) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6641530511650192507012) (lf 7084261372214724771856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 105564793733166) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761433) (lf 1130537656821645332) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 96767089967126) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 130855843250256) (lf 11074084997)) (node (lf 10551960965571011592206) (lf 139648178307096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705601584) (lf 7084369475098456277038) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047258149) (lf 891820488761327684) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 3391803) (lf 9445777915210640457808) (lf 86321394720901)) (node (lf 130304812884133) (lf 7084324429206577840156) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531337228) (lf 9371909859828724056118) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080994218402152620) (lf 6789077433839769534472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559503) (lf 3482023) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282388627) (lf 6715398556030482104350) (lf 12282388627) (lf 12282388627)) (node (lf 12470512451469814947858) (lf 1130538755527983112) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507057856689) (lf 140746884644876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546404981246148614) (lf 6420241635954756255760) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 123157516910646) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 11811553307) (lf 1810587) (lf 1810587)) (node (lf 2007225) (lf 9445561710542689075222) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 9445525690541763067942) (lf 4764917767)) (node (lf 1315106070263537668) (lf 98966247473176) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 117111747289221) (lf 7896161322331974303790) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 8855247889082935050268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 131954281152576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 130851011411976) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1071941932861472780) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 8707908115977032499214) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 7084360451406527102992) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 139652204838996) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 15973179502) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953199) (lf 9445777883324803252246) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 84122371432583) (lf 3195173) (lf 9445777897618454413360) (lf 84122371432583)) (node (lf 10847144912193109417990) (lf 9371900836136794882072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4765294601) (lf 105565196386356) (lf 4765294601) (lf 4765294601)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 3391835) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365777) (lf 8855355975473992138780) (lf 26941189365777) (lf 26941189365777)) (node (lf 14966907023) (lf 131955757547606) (lf 14966907023) (lf 14966907023)) (node (lf 70926084202605) (lf 8707691939896383438856) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83417800140907063963435012) (lf 83572547584016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 9371909846634584522782) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 1130533258372415502) (lf 14430134471) (lf 14430134471)) (node (lf 69826975260759) (lf 140747421515796) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1261038683667218440) (lf 8855391997673941401616) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953559197) (lf 7822230229749414133804) (lf 12953559197) (lf 12953559197)) (node (lf 1826975) (lf 1130537657895387172) (lf 1826975) (lf 1826975)) (node (lf 141304358772929) (lf 107763951239216) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 129755526299716) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 8855148807692109463576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 9371900847131911159852) (lf 12819292335) (lf 12819292335)) (node (lf 1594336947366314084) (lf 1130531061630828592) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 42333143965709) (lf 3211569) (lf 8560226106682844512324) (lf 42333143965709)) (node (lf 26941055082509) (lf 98966515908636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 105565330604086) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 81372987424776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398541) (lf 3195245) (lf 44533509398541) (lf 44533509398541)) (node (lf 864788446912544912) (lf 1294366) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16174948557) (lf 1130511267736879112) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 78074720927756) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7822230220957683957892) (lf 86871082516496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937314840) (lf 131953073193006) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843353) (lf 1130511268676403222) (lf 1843353) (lf 1843353)) (node (lf 9372058511608756486326) (lf 114359276273686) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 129757942218856) (lf 13221601413)) (node (lf 855771350710796430) (lf 7084324427007554584600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 8855256906177794457646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 1044942876092203076) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 3375425) (lf 9445804936808404729936) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 9371720694350722990108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 7896125303430559924288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994217999302828) (lf 8559964864919107715080) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 114910844559497) (lf 3277173) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 95668115193886) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 698140415009931276) (lf 16309215443) (lf 16309215443)) (node (lf 132506789224625) (lf 9445561705045130936332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615582834835) (lf 7822194185559232315408) (lf 100615582834835) (lf 100615582834835)) (node (lf 1007677) (lf 112163071557696) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 12349300792) (lf 1826971) (lf 1826971)) (node (lf 1153056760913526968) (lf 8707745990788493377558) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 7674674293757002055728) (lf 11208302727)) (node (lf 125905692565637) (lf 7896026202248525037592) (lf 125905692565637) (lf 125905692565637)) (node (lf 125358017388676) (lf 117659421818926) (lf 125358017388676) (lf 125358017388676)) (node (lf 7986815079) (lf 1130534361642156102) (lf 7986815079) (lf 7986815079))) (node (node (lf 25839664226311) (lf 3490125) (lf 25839664226311) (lf 25839664226311)) (node (lf 131403519221903) (lf 7527091322972686172188) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 116561923440716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735727) (lf 8707601867903835865096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7896071241543333707806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 698139315632504846) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 9445408587055846572052) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 7084369458605781860368) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056363) (lf 1966192) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 17181139072) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 101166076067876) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79174032212100) (lf 3326245) (lf 9445804919216218685488) (lf 79174032212100)) (node (lf 100067236438150) (lf 131951596797976) (lf 100067236438150) (lf 100067236438150)) (node (lf 7047094341) (lf 112162266251316) (lf 7047094341) (lf 7047094341)) (node (lf 16577781959) (lf 1130538761970434152) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480971) (lf 3408225) (lf 10671480971) (lf 10671480971)) (node (lf 62125695688721) (lf 8855392004271011168284) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071971074081079438) (lf 139653010145376) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856913489) (lf 8560172030501967134728) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 6346382602065745772560) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 139648580960286) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 10403086356) (lf 14967038103) (lf 14967038103)) (node (lf 13798732086116386390070) (lf 7305739396888977145876) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10268893333) (lf 123154966773776) (lf 10268893333) (lf 10268893333)) (node (lf 864795044384964764) (lf 7084369473998944649260) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585337444088922192) (lf 1130511269750145062) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141303419248833) (lf 129754184122416) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 107764488110136) (lf 155659)) (node (lf 12416393365) (lf 6420169582758764707864) (lf 12416393365) (lf 12416393365)) (node (lf 8523358271) (lf 7527136367765052981292) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 1130531060959739942) (lf 15101321425) (lf 15101321425))) (node (node (lf 1006739467) (lf 3309863) (lf 9076680890955053170744) (lf 1006739467)) (node (lf 1400875) (lf 6641539521041959993372) (lf 1400875) (lf 1400875)) (node (lf 1477224662940811272) (lf 8855401024664405458996) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1621357445551800420) (lf 1130537662861443182) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745353871) (lf 3539297) (lf 11745353871) (lf 11745353871)) (node (lf 11216124826914795126800) (lf 131951865233436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510223437) (lf 1130481580922486792) (lf 6510223437) (lf 6510223437)) (node (lf 70926084186217) (lf 8560181037701221892104) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516339658901) (lf 7822122127965194256400) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1130511268542185492) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 8560172037099036901396) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 127556637229126) (lf 4630618117)) (node (lf 121506572181645) (lf 98966247473176) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 9372026947921477763116) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1130511270958104632) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3506487) (lf 8560226107782356140102) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 117658213859356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 9371864823832450269238) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 8559955857719852957704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389090457605750792) (lf 3211631) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 7084324430306089467934) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353741) (lf 1044920334828765192) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 96766418878476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47830836387863) (lf 100065222246416) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 112162266251316) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1071941933532561430) (lf 680011) (lf 680011)) (node (lf 17249001657) (lf 135249997512726) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 140753327095916) (lf 1006706695)) (node (lf 1351717) (lf 7527055291976643887128) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 7896071250339426730030) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 3522881) (lf 9445795942803289505896) (lf 112711552966797)) (node (lf 61026184060971) (lf 8855220867485170778140) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510062301325) (lf 8855392024062220468288) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584177088541573222) (lf 96766150443016) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 936845489248256136) (lf 3277175) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 114358739402766) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 100615582834823) (lf 7084333429808762830864) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 139650862661696) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 13288824902) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 8781587010278994346006) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 7674737344151785357360) (lf 11208417415)) (node (lf 1026919682631049348) (lf 8855301930079440338968) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387742214) (lf 8855256909476329340980) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449927719) (lf 1130533262801600592) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3473749) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 7822284264148849655836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 9372026965513663807564) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 7674638242969750470664) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509587) (lf 6346364587667236257808) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 7896125284738862252062) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 882790748645785614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 107762072190996) (lf 16443662549) (lf 16443662549))) (node (node (lf 13745439023113) (lf 7822284257551779889168) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 7822203208151649861676) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 882795697320525860) (lf 1843423) (lf 1843423)) (node (lf 70927023611969) (lf 96768163708966) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 129754720993336) (lf 1204357)) (node (lf 253979) (lf 85772107743256) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 105564659515436) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 1130504673351368752) (lf 17248821457) (lf 17248821457))) (node (node (lf 11476787339) (lf 3457325) (lf 8560226100085774745656) (lf 11476787339)) (node (lf 11611234443) (lf 7822131141761518780444) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 131953475846196) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 3309923) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783057) (lf 95668115193886) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750395921) (lf 16845438984) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084186161) (lf 9076734907762302648328) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525670533) (lf 6346391609265000529936) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 1409068) (lf 1515577) (lf 1515577)) (node (lf 14430150809) (lf 1130533258775068692) (lf 14430150809) (lf 14430150809)) (node (lf 17114783927) (lf 8560226080294565445652) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 78582687194285503361908741) (lf 3244301) (lf 140750776959046) (lf 78582687194285503361908741)) (node (lf 990895282651873420) (lf 123155503644696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 7896017207143898185774) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 1130531062167699512) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3277113) (lf 9445777909713082318918) (lf 95118293049483)) (node (lf 130304007577765) (lf 6420241642551826022428) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 9371900852629469298742) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057627309) (lf 9076464691784659927048) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059469) (lf 3342703) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405043) (lf 8855211861385427648542) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653840) (lf 1130534357481406472) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507191877809) (lf 129751768203276) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836371475) (lf 131951059927056) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416622745) (lf 139650057355316) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 16845668388) (lf 1810643) (lf 1810643)) (node (lf 2105589) (lf 7305739397988488773654) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 140753998184566) (lf 2617368583)) (node (lf 1315079681447600132) (lf 6715425574329711493144) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 55530505150469) (lf 8855355985369596788782) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906676901) (lf 1153059506470518852) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 3162439) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 7084360458003596869660) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 117660629778496) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 114358336749576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 7084369466302363254814) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 1130531059214909452) (lf 14295916741) (lf 14295916741)) (node (lf 7986913395) (lf 9445480641351349747726) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 95667175669776) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 1671244) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 16846225512) (lf 15101304989) (lf 15101304989)) (node (lf 115457138711704186634616894) (lf 8707908120375079010326) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3490079) (lf 8781587024572645507120) (lf 1122313)) (node (lf 1324114369164197927) (lf 112160387203096) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 126458200121478) (lf 7822284277342989189172) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040927463) (lf 1130537660848177232) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 3490135) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 9371810766343270563868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 131955623329876) (lf 16040681671) (lf 16040681671)) (node (lf 9372026984762366017710) (lf 7305739390291907379208) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004465157) (lf 7526956208386795044880) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 9371900839435329765406) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 1130517865209397262) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443416757) (lf 129752305074196) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 8855355968876922372112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 9371729710346070769708) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1062939682415673380) (lf 17114587351) (lf 17114587351)) (node (lf 17249067201) (lf 135251071254566) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 80273610948740) (lf 3482023) (lf 108864805060676) (lf 80273610948740)) (node (lf 1269907) (lf 6715326495137909162008) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 7896161321232462676012) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 936845489918836784) (lf 876647) (lf 876647))) (node (node (lf 24740957888523) (lf 3457327) (lf 8560181070686570725444) (lf 24740957888523)) (node (lf 1053937981860438154) (lf 9371657643955939688476) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 7822284278442500816950) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 3228009) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607917) (lf 112160789856286) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965201) (lf 1130500272620437512) (lf 7583965201) (lf 7583965201)) (node (lf 62129454063665) (lf 9003074032256896827400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822122132367603810436) (lf 7526983229984559317008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 112161863598126) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843413) (lf 10403102742) (lf 1843413) (lf 1843413)) (node (lf 140204310421687) (lf 101165136543766) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 134154378182736) (lf 13221568645)) (node (lf 10551960982613777399830) (lf 6420241640352802766872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705568816) (lf 7527091332868290822190) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852630117) (lf 1130512371275055172) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 3473723) (lf 8781713142954398154832) (lf 95117487743109)) (node (lf 130303739076749) (lf 7895981168451274506268) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 131953610063926) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 7231799291609604079624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97316510998665) (lf 3178869) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308953267) (lf 7084333437505344225310) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 1153006725885853704) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347153) (lf 7674584201973245181964) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84023517546408279848181766) (lf 6641602564839673528336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 499763) (lf 131953610063926) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 11812429872) (lf 1827027) (lf 1827027)) (node (lf 2105577) (lf 7305793441184017317910) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 8707800042780114944038) (lf 4765048839)) (node (lf 10773348927599370608644) (lf 9371756720948718764056) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840311429) (lf 8855392014166615818286) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 1130531063107223622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17043571204107) (lf 3293515) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015240155303) (lf 98966515908636) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 9372026958916594040896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 134149546344456) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9371765731446508404766) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1098963530625744908) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 82473304375316) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 8855247882485865283600) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 1753174) (lf 1466523) (lf 1466523)) (node (lf 1008927826794610844) (lf 16846323828) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 9445881521099734106334) (lf 8781713111068560949270) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 84122371432581) (lf 3227941) (lf 8781713125362212110384) (lf 84122371432581)) (node (lf 100617059360903) (lf 8855401009271242670104) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047094343) (lf 9371810779537410097204) (lf 7047094343) (lf 7047094343)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671497359) (lf 3440987) (lf 10671497359) (lf 10671497359)) (node (lf 62125695688749) (lf 112160655638556) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 9372026971011221946454) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 9445561702846107680776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980840614172431630340) (lf 9371630615761105649680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 123155906297886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650899) (lf 1071941932995690510) (lf 16577650899) (lf 16577650899)) (node (lf 69826975162455) (lf 6493992585651732906004) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1261038683667202056) (lf 116557896908816) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12685058221) (lf 8855247897879028072492) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1107975678689460260) (lf 17114587295) (lf 17114587295)) (node (lf 17248952545) (lf 108863462883376) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 2483101701) (lf 3178761) (lf 130855037943876) (lf 2483101701)) (node (lf 1279038238836817932) (lf 86871619387416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 117659287601196) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1130533260654116912) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3244337) (lf 9076734940747651481668) (lf 42334217707533)) (node (lf 59926672416805) (lf 100066027552796) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 7822338321638029361206) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 6124985639985762959368) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44533509398537) (lf 3244397) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564880044) (lf 139648580960286) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027432081) (lf 891797947497889800) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107241) (lf 81373255860236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230220957885309060) (lf 9371657637358869921808) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 1425454) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159665344664) (lf 1130512368188047382) (lf 123159665344664) (lf 123159665344664)) (node (lf 17249001717) (lf 127553416003606) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 130857453863016) (lf 11074183301)) (node (lf 999886538786652302) (lf 7822194189957278826520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9445602264933595545776) (lf 100067235512366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564517) (lf 1130531062973005892) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3408193) (lf 9445831958406169002064) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 7084333436405832597532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 8855355995265201438784) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 9076473698983914684424) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 3342709) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638579221) (lf 9371729702649489375262) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 10403020812) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 9445669791436188024844) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118207768879251) (lf 8855211853688846254096) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 116561118134336) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 16845832248) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 7674737329858134196246) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 8707691961886615994416) (lf 13355786375)) (node (lf 125906229436549) (lf 8855256894083166552088) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358554259588) (lf 131953073193006) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047274567) (lf 1130537660177088582) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603766799) (lf 3539277) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 7822239228152575868956) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415751) (lf 9371900864724097204300) (lf 14027415751) (lf 14027415751)) (node (lf 16175194287) (lf 8707610875103090622472) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 8855301933377975222302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 698140415144149006) (lf 14295802005) (lf 14295802005)) (node (lf 64328208916533) (lf 90169885884436) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7896026202252887867526) (lf 7822239221555506102288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 139654083887216) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 17180917883) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 114360215797796) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 83572078723204) (lf 3162407) (lf 7305793459875714990136) (lf 83572078723204)) (node (lf 126456052433063) (lf 9372026936926361485336) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436383241) (lf 9371864822732938641460) (lf 5436383241) (lf 5436383241)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3440993) (lf 11745222795) (lf 11745222795)) (node (lf 35737416605713) (lf 116558702215196) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978771065159822) (lf 139654083887216) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856913457) (lf 8707745983091911983112) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626131) (lf 6420169578360718196752) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 95669054717996) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577650887) (lf 738675560972320788) (lf 16577650887) (lf 16577650887)) (node (lf 13798732086116386258998) (lf 7674674278363839266836) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10268893321) (lf 131951059927056) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 7822239236948668891180) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 1130512369261789222) (lf 193520556818512) (lf 193520556818512)) (node (lf 1157564758318907584) (lf 130853695766576) (lf 1157564758318907584) (lf 1157564758318907584)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3227907) (lf 108863999754296) (lf 1161938600137375748)) (node (lf 12416393353) (lf 6715317487938654404632) (lf 12416393353) (lf 12416393353)) (node (lf 4228309039) (lf 7822284272944942678060) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 1130533259983028262) (lf 17248821471) (lf 17248821471))) (node (node (lf 5033287691) (lf 3326247) (lf 9445615772429915291704) (lf 5033287691)) (node (lf 3154485291) (lf 6715326497336932417564) (lf 3154485291) (lf 3154485291)) (node (lf 1477237857080344584) (lf 117659824472116) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16175145191) (lf 1130538762373087342) (lf 16175145191) (lf 16175145191))) (node (node (lf 6420178585566483398790) (lf 3162467) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783085) (lf 9372026939125384740892) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583965261) (lf 1130484879457419272) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 9076689871766028861448) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525703317) (lf 85771570872336) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 116559775957036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 9076680871163843870740) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 129755660517446) (lf 2483200005)) (node (lf 846763051944411276) (lf 100065759117336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 139649520484396) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3522871) (lf 8707800060372300988486) (lf 86321394720907)) (node (lf 97318390292621) (lf 131951865233436) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 7896161326730020814902) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 8707529810309797806088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389090457605734408) (lf 3244399) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1130531058946473992) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 101164465455116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47830433718279) (lf 105562780467216) (lf 47830433718279) (lf 47830433718279)) (node (lf 12416639129) (lf 116560312827956) (lf 12416639129) (lf 12416639129)) (node (lf 1007699) (lf 1107970730551590934) (lf 1007699) (lf 1007699)) (node (lf 2023657) (lf 140747555733526) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 135255903092846) (lf 1543577607)) (node (lf 29140078338053) (lf 8855220865286147522584) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1107993270875504708) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 9445804950002544263272) (lf 6346382602072256233604)) (node (lf 26941189316623) (lf 95667980976156) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 116561118134336) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143666995246) (lf 101164197019656) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 936845489248239752) (lf 3309943) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973740197) (lf 8855247890182446678046) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287650685304900) (lf 891797947766325260) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9445818464106941382832) (lf 135249460641806) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782161559) (lf 7822203192758487072784) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 116561923440716) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 16845946950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 9002947939163911618582) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355901063) (lf 3408159) (lf 8560181059691454447664) (lf 13355901063)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 100067638165556) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1071971070926241872) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 3359063) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 7896071240443822080028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 139651667968076) (lf 14027382927) (lf 14027382927)) (node (lf 140203773452463) (lf 8560081958509419560968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 6641512492847125954576) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 112160789856286) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130511268139532302) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 108861583835156) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301653) (lf 8855301925681393827856) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 7895990184446622285868) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 891802896575283236) (lf 17114603743) (lf 17114603743)) (node (lf 70926084087873) (lf 101166210285606) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 130854232637496) (lf 1138823)) (node (lf 221203) (lf 9371648634557661675544) (lf 221203) (lf 221203)) (node (lf 8523341871) (lf 9371810775139363586092) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 882802294390292528) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624270987) (lf 3506477) (lf 8707800052675719594040) (lf 13624270987)) (node (lf 15772000427) (lf 7895918118056491204636) (lf 15772000427) (lf 15772000427)) (node (lf 5167996939) (lf 9372026952319524274228) (lf 5167996939) (lf 5167996939)) (node (lf 7449960523) (lf 6789032397843495747592) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898509) (lf 3342691) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607919) (lf 98966650126366) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418129) (lf 738675560167014408) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 9445669789237164769288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136348821) (lf 6420178585559972954128) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 139649520484396) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843415) (lf 1071941933398343700) (lf 1843415) (lf 1843415)) (node (lf 16577781975) (lf 8707800032884510294036) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 127557308317776) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 131951596797976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241712) (lf 98967723868206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 1130533261190987832) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3326265) (lf 8707908152260916215888) (lf 112710479093899)) (node (lf 103915728511117) (lf 6641602571436743295004) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 8855401025763917086774) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307497500845) (lf 9445399573259522048008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316511015049) (lf 3375473) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1130537656016338952) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 134149814779916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47832447049751) (lf 1179664) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 105565330604086) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 11141341222) (lf 1810635) (lf 1810635)) (node (lf 17248985273) (lf 7674674279463350894614) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4764852231) (lf 3326231) (lf 8707908128071660404772) (lf 4764852231)) (node (lf 1315106070263595045) (lf 7084360455804573614104) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11953940565911115702276) (lf 112161863598126) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547845) (lf 936857584546742342) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3260743) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 7527082315773431414812) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 9371909865326282195008) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194347) (lf 127552476479496) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447573) (lf 7527091324072197799966) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416787) (lf 1062934733606715404) (lf 16443416787) (lf 16443416787)) (node (lf 7986896979) (lf 9445525677347623534606) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985488007) (lf 9371729694952907980816) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 131955623329876) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 15838961772) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 8781695096670051434518) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1677860873) (lf 3522847) (lf 8707908134668730171440) (lf 1677860873)) (node (lf 1324114368627269638) (lf 9371864807339775852568) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5436399685) (lf 7896071253637961613364) (lf 5436399685) (lf 5436399685)) (node (lf 16577798375) (lf 1107999867945271376) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 3539287) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450033) (lf 7822338307344378200092) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 9372026969911710318676) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 7674674271766769500168) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 7895891089861657165840) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633258023) (lf 8855401012569777553438) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 1044920335231418382) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1103514964915290292) (lf 134150351650836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261021641035644936) (lf 112159850332176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559221) (lf 6715425585324827770924) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 1130533259848810532) (lf 14967038111) (lf 14967038111)) (node (lf 141304358904033) (lf 140748629475366) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 114362363281476) (lf 1089541)) (node (lf 1269899) (lf 7084261376612771282968) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 8855392013067104190508) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1130517867491098672) (lf 942183) (lf 942183))) (node (node (lf 42333143932939) (lf 3506479) (lf 9076689904751377694788) (lf 42333143932939)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 7896071254737473241142) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 8707502788712033533960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 3260777) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030833297) (lf 116558836432926) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 828747552714588168) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926083956785) (lf 9445795890026731372552) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7822230220957885309074) (lf 7822131135164449013776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11511056563710617616408) (lf 117659421818926) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101239449) (lf 738675561106538518) (lf 15101239449) (lf 15101239449)) (node (lf 140204310323383) (lf 107762206408726) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000375941) (lf 3326223) (lf 135253889826896) (lf 10000375941)) (node (lf 10551960982613777399822) (lf 6641602569237720039448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664571351088) (lf 7822239238048180518958) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315693637) (lf 936856485035114564) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3506491) (lf 9003074071839315427408) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 8855211860285916020764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 139650191573046) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 7305586267904576503816) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114908697043081) (lf 3195253) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 7527055295275178770462) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 698136016963354636) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347121) (lf 6789194529629104635916) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84023517546408279781031942) (lf 7084324422609508073488) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499755) (lf 1490998) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 11812167728) (lf 1827019) (lf 1827019)) (node (lf 2105529) (lf 7674728322658879438870) (lf 2105529) (lf 2105529)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 9445669805729839185958) (lf 9597689991)) (node (lf 99517413499013) (lf 7084369463003828371480) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554316997) (lf 116559910174766) (lf 125358554316997) (lf 125358554316997)) (node (lf 1892455) (lf 1130533262130511942) (lf 1892455) (lf 1892455))) (node (node (lf 25839664226315) (lf 3391821) (lf 25839664226315) (lf 25839664226315)) (node (lf 97318524477583) (lf 9371756723147742019612) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 139650862661696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 135249057988616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7527136360068471586846) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804037) (lf 1107970729880502284) (lf 14832804037) (lf 14832804037)) (node (lf 16309182643) (lf 7305586274501646270484) (lf 16309182643) (lf 16309182643))) (node (node (lf 6715326495144419672198) (lf 98965710602256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056371) (lf 139652339056726) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 16510050422) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 9445795897723312766998) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 684626317392527492) (lf 3260709) (lf 9003074054247129382960) (lf 684626317392527492)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436399625) (lf 7822338320538517733428) (lf 5436399625) (lf 5436399625)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 3318163) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 9371864809538799108124) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978771065159878) (lf 139652339056726) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856946225) (lf 7305793433487435923464) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321931657363) (lf 5829873768000938803216) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 131951999451166) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 1130534357884059662) (lf 14430134423) (lf 14430134423)) (node (lf 69826975031351) (lf 8707655917696434176020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84122774184073) (lf 9371900831738748370960) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 98967589650476) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1153011674963247140) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 114361021104176) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 4630585349) (lf 3211529) (lf 135253084520516) (lf 4630585349)) (node (lf 1279055281468424212) (lf 9371657641756916432920) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1130537658700693552) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888517) (lf 3277107) (lf 9445669822222513602628) (lf 24740957888517)) (node (lf 59926672416781) (lf 105563585773596) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 7896125297933001785398) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429734148749316948012) (lf 7231790284410349322248) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10035244958226898321416) (lf 3260781) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1080961229026328720) (lf 6420241643651337650206) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16175079633) (lf 1130512367248523272) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 6493920523659648335884) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 139649654702126) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 936833944711200790) (lf 778315) (lf 778315)) (node (lf 2023669) (lf 129752439291926) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 135255500439656) (lf 13221666949)) (node (lf 999903581552459926) (lf 8855211858086892765208) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 9371765740242601426990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1130533261996294212) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3440961) (lf 9445840965605423759440) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 7527055294175667142684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 112163071557696) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 9445408580458776805384) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936828446616682632) (lf 3211639) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 6715425577628246376478) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 738675560435449868) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107210014928) (lf 82472901722126) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 87421443301511) (lf 94567664025616) (lf 87421443301511) (lf 87421443301511)) (node (lf 94905178124558540946620442) (lf 123158187999296) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 13154607172) (lf 2056403) (lf 2056403)) (node (lf 1007731) (lf 8560181045397803286550) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 7305793455477668479024) (lf 10134610055)) (node (lf 98967590576260) (lf 100065759117336) (lf 98967590576260) (lf 98967590576260)) (node (lf 1026937276964839556) (lf 9372026949020989390894) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274535) (lf 1130538759688732742) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750411) (lf 3195219) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 7896026204447548293148) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 117661435084876) (lf 16040730827) (lf 16040730827)) (node (lf 17114718443) (lf 6789194527430081380360) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 5756068777307456864272) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 105563719991326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 10403037198) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675403390463148084) (lf 91269397528596) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 7896026205551489900678) (lf 100065222246416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150015983770) (lf 2080894) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 17181925504) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 129753378816036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 83572548509830) (lf 3211559) (lf 7674728341350577111096) (lf 83572548509830)) (node (lf 126455515504774) (lf 139648178307096) (lf 126455515504774) (lf 126455515504774)) (node (lf 7046995977) (lf 7896161325630509187124) (lf 7046995977) (lf 7046995977)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 3473761) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446957) (lf 9371900838335818137628) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978771065127054) (lf 698134917183275016) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 70926084202577) (lf 9076680864566774104072) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117108525670547) (lf 6641530507245635469328) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 98967589650476) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430036119) (lf 1130493676355878932) (lf 14430036119) (lf 14430036119)) (node (lf 13798700558169410289718) (lf 9445561709443177447444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12416393367) (lf 139647641436176) (lf 12416393367) (lf 12416393367)) (node (lf 4362592311) (lf 7896026213243641315372) (lf 4362592311) (lf 4362592311)) (node (lf 193522637217886) (lf 936839992360697894) (lf 193522637217886) (lf 193522637217886)) (node (lf 3162371) (lf 134152230699056) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 1106053) (lf 3260675) (lf 114361557975096) (lf 1106053)) (node (lf 828746454143238280) (lf 7084252369413516525592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 7896071249239915102252) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 1071947981182058534) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3195179) (lf 7674737348549831868472) (lf 9597722763)) (node (lf 10994736874783114616842) (lf 7084261378811794538524) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1477237857751449608) (lf 9371909858729212428340) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16175145189) (lf 1153059509289091182) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 3195235) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 139648446742556) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448785) (lf 1130485978969063432) (lf 5436448785) (lf 5436448785)) (node (lf 62129722695729) (lf 9445624753240890982408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516071190661) (lf 9371648630159615164432) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 117659287601196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255893) (lf 936833944576983060) (lf 15101255893) (lf 15101255893)) (node (lf 17114783975) (lf 7674737328758622568468) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 130855172161606) (lf 4630683653)) (node (lf 990878240020267148) (lf 105563317338136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 70922862567473) (lf 6715425586424339398702) (lf 70922862567473) (lf 70922862567473)) (node (lf 133056612319460) (lf 936849887965347896) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 95117487743115) (lf 3178809) (lf 9076734941847163109446) (lf 95117487743115)) (node (lf 130303739125925) (lf 1277980) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 8855392018564662329398) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 8781316786604770230280) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 7822194193255813709854) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 1130533257969762312) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 107761535320076) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 47832447000599) (lf 112159850332176) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 131953475846196) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765696389844098957338) (lf 1153003976569872406) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2023609) (lf 7674593214670058078230) (lf 2023609) (lf 2023609)))) (node (node (node (lf 2617319431) (lf 3162391) (lf 140753461313646) (lf 2617319431)) (node (lf 55528894341157) (lf 95667712540696) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704884293) (lf 105564793733166) (lf 5704884293) (lf 5704884293)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 3293509) (lf 9445804952201567518828) (lf 7526974222789667537028)) (node (lf 61026184060967) (lf 9371729701549977747484) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 9371900858127027437632) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573166) (lf 107761266884616) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1204243) (lf 3342711) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 98966650126366) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531270608053633044) (lf 936833944040112140) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445818463007429755056) (lf 140747018862606) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 100615985488019) (lf 7895990169053459496976) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 13959913552) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 9076734915458884042774) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 8560226095687728234544) (lf 13356032135)) (node (lf 56628540203047) (lf 9371810764144247308312) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036103) (lf 9371765743541136310324) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 1130534362313244752) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 3408215) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 8855301932278463594524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988943) (lf 117661971955796) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 8707655911099364409352) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 6715299469142098378768) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 9371864810638310735902) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 1130512367651176462) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547861) (lf 114359142055956) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301641) (lf 105562780467216) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 8855220876281263800364) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1130512369127571492) (lf 15101321375) (lf 15101321375)) (node (lf 17249067249) (lf 114360350015526) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1204359) (lf 3391749) (lf 135252279214136) (lf 1204359)) (node (lf 1286299) (lf 86871619387416) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 112161729380396) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 1130511270421233712) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 3522861) (lf 9445669815625443835960) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8855148809891132719132) (lf 11745452171) (lf 11745452171)) (node (lf 1486246156249423882) (lf 139650057355316) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 16040960235) (lf 7674476113383164837896) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 3178857) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030849681) (lf 100066161770526) (lf 132503030849681) (lf 132503030849681)) (node (lf 7584096337) (lf 1130494775062216712) (lf 7584096337) (lf 7584096337)) (node (lf 70926084153425) (lf 9445777875628221857800) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117110136283269) (lf 6715326490739862650896) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 100067235512366) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101255833) (lf 1130534358286712852) (lf 15101255833) (lf 15101255833)) (node (lf 16577781943) (lf 8707908119275567382548) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 129756331606096) (lf 10000343173)) (node (lf 1302559) (lf 1245208) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 9371756733043346669614) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 1130537659237564472) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3359035) (lf 8781695128555888640080) (lf 112711552835723)) (node (lf 130304007577741) (lf 6715389547731715719196) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386380) (lf 117659958689846) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080994218402152652) (lf 82472499068936) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697059465) (lf 3457393) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308936883) (lf 9371720695450234617886) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1107970729612066824) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 135249326424076) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546408279848181778) (lf 139647641436176) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 864792845495992472) (lf 117659958689846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 16845684774) (lf 2056413) (lf 2056413)) (node (lf 2007273) (lf 8560117995003019984918) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 8707655927592038826022) (lf 2617434119)) (node (lf 1315106069726666756) (lf 7896017195049270280216) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125908377247941) (lf 9371864819434403758126) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1130517868967493702) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582788) (lf 3293511) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169894) (lf 7896017197248293535772) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 123158187999296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 129751499767816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 8855256897381701435422) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 1130533258238197772) (lf 14295916693) (lf 14295916693)) (node (lf 16443662547) (lf 8707800029585975410702) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 6715425569931664982032) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 1736788) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 16846258284) (lf 14832803997) (lf 14832803997)) (node (lf 115457101795695841518534718) (lf 9076843001849941131286) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9739988966106397196292) (lf 3178789) (lf 8781695110963702595632) (lf 9739988966106397196292)) (node (lf 1324114369164140550) (lf 116558433779736) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7047012421) (lf 8855301945472603127860) (lf 7047012421) (lf 7047012421)) (node (lf 15638257863) (lf 1153035864219058256) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 3359067) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622125) (lf 7896125283639350624284) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 139652204838996) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946281) (lf 8560117987306438590472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 8855121781696298680336) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 117658348077086) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248573974) (lf 1130531059349127182) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 135249863294996) (lf 2023543) (lf 2023543))) (node (node (lf 1261038683667218452) (lf 9371864802941729341456) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 1071946881670430756) (lf 2089183) (lf 2089183)) (node (lf 141304358904001) (lf 101166881374256) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 127556503011396) (lf 872488965)) (node (lf 1286173) (lf 7895918115857467949080) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 116559775957036) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 1044931880975925296) (lf 942187) (lf 942187))) (node (node (lf 24740957921293) (lf 3178801) (lf 9445624786226239815748) (lf 24740957921293)) (node (lf 26941055131661) (lf 95667980976156) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925323) (lf 8855301946572114755638) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3342697) (lf 44531361882121) (lf 44531361882121)) (node (lf 132504104607889) (lf 131951999451166) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 111225898279995991998988336) (lf 9445804897225986129928) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7822230218758660702340) (lf 8855148803294062952464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405154423445291032) (lf 123156980039726) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1745049) (lf 882790749182656534) (lf 1745049) (lf 1745049)) (node (lf 140204310192311) (lf 108861718052886) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 140751448047696) (lf 11074117765)) (node (lf 86441664369572064459407374) (lf 6715389545532692463640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695665) (lf 7896026214343152943150) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 1130517868833275972) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 3350935) (lf 9445795929609149972560) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 7822338327135587500096) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 7674521149379438624776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559501) (lf 3228021) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089971177462849682) (lf 8855220868584682405918) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14295916691) (lf 698139315498287116) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 7674674273965792755724) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87421443301523) (lf 7527046280379342618640) (lf 87421443301523) (lf 87421443301523)) (node (lf 499739) (lf 139650191573046) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 16845766704) (lf 2056415) (lf 2056415)) (node (lf 1908921) (lf 8560172038198548529174) (lf 1908921) (lf 1908921)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 8707908129171172032550) (lf 10134560903)) (node (lf 125906229502117) (lf 7822239225953552613400) (lf 125906229502117) (lf 125906229502117)) (node (lf 116561924366468) (lf 9371900848231422787630) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449944167) (lf 1071965573368102982) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204103) (lf 3457357) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403519221927) (lf 7084369465202851627036) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 8855392030659290234956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 140746616209416) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 7822284265248361283614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 1153006726154289164) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 7674521155976508391444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 9371756716550672252944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1400987) (lf 1835104) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 16846340214) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 96768029491236) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 684626317392527492) (lf 3309861) (lf 9445795912016963928112) (lf 684626317392527492)) (node (lf 127005338427527) (lf 9371909843336049639448) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047012361) (lf 8855355988668131672116) (lf 7047012361) (lf 7047012361)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 3375457) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446959) (lf 7896161312436369653788) (lf 62126769446959) (lf 62126769446959)) (node (lf 999913480043151502) (lf 131956428636256) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 70926084202601) (lf 7674728314962298044424) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516071190675) (lf 85771570872336) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 9372026940224896368670) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 698140415546802196) (lf 14967038151) (lf 14967038151)) (node (lf 13798732086116386390102) (lf 7231952420594004721684) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094462613) (lf 117657408552976) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 9371756731943835041836) (lf 12684992669) (lf 12684992669)) (node (lf 70925010329681) (lf 882796796832153638) (lf 70925010329681) (lf 70925010329681)) (node (lf 17248821441) (lf 127555160834096) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1409392645) (lf 3227913) (lf 140750642741316) (lf 1409392645)) (node (lf 1279055281468424204) (lf 94568200896536) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12819226783) (lf 123156845821996) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1153059505128341552) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3359031) (lf 8707908145663846449220) (lf 42334217805837)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 8855355989767643299894) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429734148748914294828) (lf 7305577260705321746440) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10035389073414974177288) (lf 3309933) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8855301943827497320592) (lf 6641602572536254922782) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101206673) (lf 936833943771676680) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107217) (lf 82472767504396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17044108140563) (lf 95667175669776) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639157) (lf 100067638165556) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 1130517865746268182) (lf 1007711) (lf 1007711)) (node (lf 16577896633) (lf 130851950936086) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221798021) (lf 3358995) (lf 140753058660456) (lf 13221798021)) (node (lf 999903581552459918) (lf 94568200896536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151792) (lf 7527136368864564609070) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 1071964473856475204) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3473729) (lf 8781713156148537688168) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 7822203199355556839452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 9371864829330008408128) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 90169080578056) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7674638247921714299016) (lf 3228023) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864357) (lf 7084360459103108497438) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771796639890) (lf 1130493675819008012) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445818464107210014896) (lf 96766553096206) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 100615985504407) (lf 9371720687753653223440) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 131954281152576) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 13154345028) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 8560226081394077073430) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 7674728336952530599984) (lf 11208351879)) (node (lf 125355869642884) (lf 7527136356769936703512) (lf 125355869642884) (lf 125355869642884)) (node (lf 1630279) (lf 139649654702126) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1044949473161969744) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750407) (lf 3391829) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458745999) (lf 100066027552796) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027415695) (lf 123158993305676) (lf 14027415695) (lf 14027415695)) (node (lf 140203773485231) (lf 7231916385199915925512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944596496403) (lf 5829855753602429288464) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 9371810767442782191646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 738675560569667598) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 96766955749396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551422750854) (lf 9371765723749927010320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 6641611587432091074604) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1130500274499485732) (lf 6376054815) (lf 6376054815)) (node (lf 70927023743073) (lf 135250937036836) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 83572548509828) (lf 3227943) (lf 8560172056890246201400) (lf 83572548509828)) (node (lf 126456052375686) (lf 86871887822876) (lf 126456052375686) (lf 126456052375686)) (node (lf 7047094281) (lf 116560312827956) (lf 7047094281) (lf 7047094281)) (node (lf 9076870068535266164902) (lf 1153059509154873452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 3490145) (lf 10671480967) (lf 10671480967)) (node (lf 62125695672337) (lf 117658213859356) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770662473870) (lf 1130480481410842632) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084202545) (lf 9445615746041636225032) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117110136283283) (lf 6715317483540607893520) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1130504671472320532) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086115580952630) (lf 7305793440084505690132) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 101715094446217) (lf 5829873772398985314328) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088922192) (lf 1130517866820010022) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3187075) (lf 135251742343216) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p39489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211a90cc36704dd485e1a6834707b9485624884faa4271a2c34d46c38f921b0a908c1490361483e3378878a41b0b548a6520b8072132c22c44c9899212e42e2455d8cda1572904c7810c4d481646792050ef1481e45b8946920f25344838618a40b23d44a25203808e468633391a0a4031a3c359514186ee09fa0fbc1f722811dfe42c88648ef70a441ee46158efe18543bd51ff807a116a8fec66904dd45463389150a3f70b1413651f9840a01f28fbc4230be608f248bc917110947661b38341114e47628fac0070c9a156422d42ad8ab6064a152c2ad054a0f728f9c6250dd515e62bc85750b8947c6163826ca3df19342ac9184a3db0dc48ec4917916e245c3414f338036005c799482391ea208a8f5c1fb23d3015c03d51e78cf20e1e02d846a870b0e141e48386a3cb00b40939068a3c7076c0ec800b01e601da8f0c87f1067250441951df8c4621e28eec00b000e07528edc00703ad476632e804f04dd22060a481e506ce09bc0d888811097249c42543618f121e2c0ec435d86c20f041ae51d784161eec2ec840f0f964384119511580ce44528eac51d23a7178c30651d18bde1b5c3e9511b8842446a8e7cc71239b0f841f18bf4a3972f5c0eec7e317b907660ee800f03b1453e3c5914ea39300dc12e51c78802176c8b351c5892213da35cc15103211ad600880ad21e1187635c861d0d69222e498888a911f231444751c3850a0b42131c65104c547062a985c4a37f021c062423f878a0efc2f3823ea37b03e400951bb8d7613d28dcc41906fd46de0a881d6a36b186c30e86ea92a319244a851b380420a7c12751b182a2065a8d7c18d06b546b60438104a0d717a42e25069810e0322833d06920d61bbc83350fd842243f42e24cf9882633e28d5c5a90b5a13d24a4c37312ae22864a488a0a353193422e85cf0ac210d288ec41f223908ae107822aa34f085410780c6a34b14d43ab4935929a24d28d1c28b002546861b4826ea33f104c21c519d90ea24e64938938a3370cac1ee516383f6458a8ccc3c507ae0ad28cbc03d0325465633b8626a327241440d519182b215d429f518f8bc613da8c6c67700b209f28c5c54b230921c6438894d1039226e4a0889aa313252c44b518788fe11cc68e4e2f85120b826c8ce2f067a3642470c94911c14616019845aa307189c3e187510b89443e8878252a3030ffc21648cb9296232a8bfc5b10b8613424b6c05700ed259e4b68967035a257a8bcc7c322f145f64158872a2f7124426851798e9e17128bbc33d0c6200941285175809e0d9c13688a7872e21ec4a588a6a2e705440c940cf8be6108c3ec40cb8196002406751718a160482877c41b21dd459e8b385fca2df1f042f587970fad45b63ea837705d145ae1058407034208ca8b4c5ff22cf10c48b2c8ff1202230211ec211047933de2f28cf699f30a2418282e699ef1f043f88443882e1f62220c56d1022219a0cdcccf19ee1f8467c4195832a002c0cd407f88860efc220407d80fe001c03e516380ae01f2401c03d08ad20060028803100112d604484b5019145863e087810fae16cc3ab515f8bfe1f348aed0df11ed442e182910a90a72524429515b88421f6a8acc64308a9455e3228688a2ab18c412751538cfa09f28a8c37504fd453e20e87d48abb15ec23545518aa215742e2514d8ce209f28a5c33307b945262e684d4a28f19bc235514586560e028a1c03d032d22a689988a8a28305440ed47db8f821f6a455c927115544fe25e85c4a27b00fc009513b8a66171289cc649098e115289bc5cd0b8921064a688409aeb243c490c94b124115fe26d84e10afe17126b9cd751ae6171289ac651007e1162463c8f5118d44ce4a68870a2630e3451148798afa11aa406c80d10f1023e10a808ea25f19d433e82e2a2431724248851709a121b63ef8c20902f21b42ff88171205218e8908862a25b1aec173512b91ee17fa894c7c1050219dc33d87daa24f19ec13f512582ae0752869c5cb21a5448e08182e6a243254c47b417d831605f400942298b9e08a288fc4e909e6408288ec5f10422040c11f5111841e444288dc7c10bde1ba43ec51198cfa0a0288bc3f1087d20ae4a0882a908b249c422491b9282246a88ac67d04fd23964a988e491d7216447c4889929e2222474c90111d5204640888e8a22723ac48088a2a22317441f8822aa21f231c47a8876a21b0fbc88150d58ba243523eac7c10fa9254634786b0925b24b438b492f85120b8a496c95112a624b2409c813125d442e1f78438a2130e9c86e510787660dca882c0bf0455440e14482ba9033206444f8372a203204c41d8120a1ff22ec42cc94f10b143f60ac823ca1f714bc2b650f9865643de14483f307b943d60ae81eea1e70fd40c18434a1e308ac11383f5032d43be10881bf047943b6326845aa1d721bc482c94b10f5230e40b88c28fff1ffc4828618912724c4449489192a62242874c1510025439e108823ea1cb22e4871c95310c543864ac886b920221aa86fc95312a143761f68438a1b70fcc15b50d98862435e4a889531171435610780c321a70fdc115481587fe0f9410482ef0862025c460821f102a217a868c209012e087c0908859129e20da114c20f030a08a221ac20f045110ce21a83b10865433e10483e50439433610585db080208ca865c39107fa10ca864c49709e9) (ReplayFast.packedGroup 6 0xa4a991c5c502aa14fa984c2d526114c862be8908a63f00fc22d531d89c2171298dc4b3097a15da98cc4db0aef15dc2b885c4a5b74b6c128527f859649fa98bc55b10054c562aa854b09be139c2e253138c8649e2988c03f25d9158601e8560a4f300e493c530f85320c0a278c4ed09e147c633191f08d930d3c13046c7867e4c3a309c6c70c261b22987c63b04a14c362498694a6170cac1c1530982620c72454c8a9072d4b6e96d8172a60f04dc39c8322a60b020c16580e294970d040f28a4aa60707ec4b6530180420a6412752ff804e0cf412852fd806247aa90cc04f2431169e47085a6a5f7193c13052f9865610641c152f787e6440a0ddc1bb02b54bd6018805925d94bce322825ea0d714cc83552f18b9a497a977c1f500e94bb6338864525d709fc13e826121f2097a974c65104c14b9e0cf87fca5cb1ce434452e38ca2097a970c03104b94b7e02d8078a5bb17c411e52db908a21d296cc03300f14b5e02a8074a5ab060c26cc3f50ba210d2269c4d30b5a1362969c6ab0e810b7616e86770501250e16e8942a5a3004c0e381048aaf106c1c1454f8aae153a967c3a108714b36208843aa59717f441f88f8a59305448a152c786560d5a962c67b04f94b0e3be88b312294b061488626a57f056c00952bd8b72170c27b52bb85921b1295cc45f09f14ade31086aea56b105421f52b3883a0f7221bc4370e520c82958c859219d4abe1e1822aa48f013c92352ad8be6439a955c5c9099d489e0f29226a553201407152a780664a963218458a54716d4306494f858a253a950c3f108694a7e20d8238a53b0cb40ad529b805a01e294cc05900f14a5e2cb845a900b20cc40252958b761342949c2d723194a462f3823aa51f192492f45618ac243b2946c05b228d4a2e2f98240a51323c427c4de7892a023a6f2cde51bce1712943c5f104754a1631f92838e361a22940c04b058a49fe32e826ca4fb19d4235527b852e0cec40352338c921162903c1511219478e0528012a2db1fdc03f51058ff201fa878c5e721cd43462e583f50455254e2e58226929f038c8f0826c929b13e44a5c2d7128719dc13e49418fea01fa498c5e32389249e2f8842321cd24360eb81db0836242e2f890e6921319f4235490180ba478a47fc41d22d923d610790f091e70fac86848f18cd648da477c369240d2376023894091b31bd491948d7808e47ea10ec209043908d61058234918b1744882421f8412087a10cc2090431086e104821a846f082c11b4233841608ca118c20b04611f3e3dd87ce8f971eec3e547cd8f761f32452c8c5114921864628860907b231441e48d5920223fa45bc90111b1202e45b880a915b22dc4564835916e20d2412c8b71049123e47a848e901323d440448cf91ea233a416c8f51059234e49888d691a324c4468483b926220ea41fc94f107d201e4a788068057253c01548b5929e2352443c953110d053e4a9814e913f254c44f4329924e0ca2459c927128514c64a68530850f25341434829929a20a23fec94b0ff9186648686189163242c30c489d921218622d3c8f30b4d221e47785a6907f23c42d3453191ba14c2247c8d3091d0ef645a83bc901f22cc1de480791620ef2194c89d06510a1e4438286829f20fc0a7402b901e00aa002c8070009201640280048ffb1ff4002480990120012405c80b000946261079188a3bf01948ef51fd80a647f28d2c7c3234946ce31b91b2a3a31f048e8510b8826442a221c7c1088521e60328878a2af19c48ab50d3841e434a0adc21302b51d5e3e187568fa71f043e947d78f821f5a3ecc7c10fb108961078224844f083c113422d841e08b234ac7c50d2908ee108823a848308441204239842208e2893c063224d48f62f7923c8b0719e42c1515180c64542906c05f241945be20e916e819f1f04067511980ce446293cc4c108b149de1e883cb070149d60db8012a4e704b403c527181ca004a15fc05905aa09f215cc2b907860afa937c5ad09f549b6362926b8c1e1a0a934c0110189499e07a8140a4cb15ec8f352638b5216b427b520b8c92482a87cc41921f1217e42f83bd120222d2442c8b711094986100802f24b5497e24884d4a4bb00cc8f5515b8bd6456a92dc05900f5449e1be9126a4b316ec2c252578582038a1bbc37724ab19ec13d52538be2494624884f48d6b174435a524f8a8a23e446fc94f11bd493619c8172a49745e42e291c182b214fa2afc55f23814926165826ca48f197490c524581f6004a921c3752229490604485c4a28319ec8a0523f8d1e1aba91ec6e922b5486e0ff921aa477464c037520f80ca483a2a7c54f0b8913c627885c48b0701942c1846a9103013c44040038006038a903c047240d457e2ec915ea4730d8c88a52378e4a1a224a0c1e90682250248cc94d123113f624885c489f313e42da84fca46b00cc32191850b2e01ea31cc6390a861d7a4a0c369114e4682417c94b105d24964a08924a4670a7431a84a9242521ee43d8302a463080490d522f8d8a221445b892aa45b190c8ff522b8bca1832914c0f500f947fe2ad91fe915f254c45783bca44f0d045115225882e1fbc21f484d916e2132911c63f0d1e1c6c35952218a862e9290ec2012439481e33391a10e961df49038884a43f1e441c2521d805e01d290dc02f00f546262e7822690f7462443d48479296)) (q (ReplayFast.packedGroup 6 0x25ec2908ac291331bec08a8017113220a489993271abe020c02182c901422f7c6adc1611001226608a8017103a2264a328e070606356c9908d609bcb170c2dc85b10b7e3794a4a8e56a92f2e646d98cfd1a523434a4ac6fb0cae18c4a279326973336cc1eb8213079a085489e949519fa34a468b86fb08de346c2728d0105ce042c16494971731525610a8213227a36cc1eb83cd08fa11dc6a18e3f1c62045437d84e505ce358ca4a82c9292f14844cf54959c7e0f5c1e682e71ac60b245cc5493903a01ba900c6492401524625f855908a9523ea3e8d96a91b51f469c548b823604546a35489821e045469a54878b8616e427a548589e604faa41c4e31c61480625f9200a903084c107803b032551fe3479194a8fb084c108857d03ad51ee12a82b4a8f31924a3bc4bf08b151d639794738c7e1a22a38c71b247d51be335866f09e951b63388688a8d70da45cf546984260f341e9821103ae077c0fe8380a8cf1bbc341545da8ba36ca4dbc119094a26daa2ed45d1b99519602281e300dd518e041810b014551866e1846f1b915176a2e8d3aa8bf1ebc6a9545d853a0f141eb82bb171536a60188da8a8b744cc44c5459a8b200fc0198d0ca8b3345c0188de286eb0dd48ee54519a8611c46a18d4508f613946a354498bb65092908c56506c601140f19210a45f085410894509c0f0b2408583029bd715ec1c14d73a45e09b26a6cd73289235326b9c299053a37aa6b0cd6105920b147034d618b8616e42d885bf1ac20b1c6b95457842a084428d8104a8ab37dc1628d62a8a710042175451825e0412a27d133289b2444341544b842608540095449853634f2a23c1a304614bae33e806725d506160c68185075d511604f821ea8871a843538626a883173c04680870b8a0f1c115543f8392073c009543d883617b40e8823ca877175c2ec8ccca873106c0df8238a86f17b40e0823aa86b17b40e0823ca867106c0e68238a863428ca17c8eb0bf950b685188eb0bfd50ae3008121107b20f448154298c9a158422d9427817e08b2a12c2352847218c2fe5421a1be438c20793e7046a1aec06884fea4b317a492c84fea83f146490a50a387d6025c10f50998bb2176c5af4f09a1323c2423890a2a4031c7c900541d88da11ec775541b81de119c27c54198ae61712a0bc52f0a9150563c5841d282717bc3eb54118f420e12a07c5a90b5a4eeaa06c3c32805502e28d917a893b168c24e8546a81317a423384fea80f1084174c7890bd61f5a172c2e907960b92a02c18523114f861fa93e0a80703d436d830f05cd50063f3878923a14ffe3c4923c8fdb1fb49fdc6d927f54ff693b82e2a7f710843ec53f98172089a9fbc53b02b54fd623391c4a7e70eb49f953c9875a4f229f9c7f708794fc61f683a708794fbe02f8278a7db445427c53eb8b0624241c053e98d7a4f9e20785e10f994f9624c808ea7c7104c1858438a7c3060c112492d8a1224b29efc64b04bd4f0e20993c2a3e7188c8f953dd82aa4f6e3a8853ea6fb0bcc9be41538ea6054a915c7f1245544b6068912ca7b3172c9c053d788264f561d4843c888717bc22153d38f161f5a44ac86b11294f463fa936ea79f1fac88d53cd895e16742fc53cb8a3605029e4c3f108794f1e05c9110a78b104c186843ea7870c2c88453c1850a0bcc15153b78b964eda9dfc491099d4eee29093baa77b1f9c36c914ea7771b6c07a84faa75712649d548b184e646e2404c80911611a8e35486a30c4d4ee620187caa76f1fcc8ea52cf88224b3a9dac7f526ed48961899224a7670fdc05b822502ea06049a685ad00e2004c8d1938f025a023a9d6c0b327594ec6144830701ea1ba421082e6a75f1af43e653ad814e004a9d5c0e9011d4ea6195835aa74f16d426a53a589a24e8e324845aa7431dbc0ce8384a227444c1b9539f8cee09ea9cec5cb08694e6e02f82e6a72b0fdc9ca5399a1be1f329cbc53702b54e562e5934ca7270eb421c538f816e08949c782baa723105c3f583ef075a10f29c7c2b503024e363258260a717060c1ad536387de0c149b15389816e08929c3c313270b1fd49c1c3ad00fd4e0628f91d2a6ff017c009537d8d7a24b29a4c61f26914dc62e59370a6f71fd421f53798d5602ec15d5377875201fa9bac41726e71fac21f492d925a1f329b8c7f923a94dbe20883a308794d5e20f9356a6db059410e536b87a20ada9b4c59d095d4d9e0c68434a6cb0c2c9b1c413087d4d8620982e6a6bf172c950535d8eea1f2a9adc327115d4d661f3809f02de08629abc0f121e14d5607882e6a6a712bc469885ca6a300c403d534f91d225629a6c0b70455214642c8850a69700f491953498c4a1aba86ec411073643729a3c03b04b908de20782370f964d160ce876f07054d0e003827ca683172c115533f88220e8421e51718136036c178823522e24cf641d8868a67718f4980533983ea46da99bc6450062097a454c6c7067e22a299ac043021e01ba111c0350332083c11185c4a1d3017487453338cd209b20a9c153066d0b7602f82dc901f0b44449880ea52f191401f92969287017c4a147238e461a22998c03704bd4cbe3358688a65b190c344531f8ca24c7a438c63b068601bc4388250a65717b4873439988520e62975c651007e4baa994c03908ad4c9e3189300a64b194401f845c8d27226c18142938d26) (q (ReplayFast.packedGroup 6 0x1a4c3098db30e3e0f5c10983c5042a38e4252801300620ad46f482991705184e4a185c30b72184a38fcb930d2651742e185b912861c7c6a486138c2613da38fc55d1a5234ca349ccfd0b8616c42ae8b931a5213446d983d704260f1410782150e3e26dc6a38e651cbe1beca43915300260b0401882b51fb64c9c54a8b8310e6026434949b78aba084c10a8bdf1b6615745c98cfd0e3e170c2d88d2909a20f5c1e283cd056a521c8a982c105ce350c08c8d5f01ea26da6afce391bc638fc91d945b264d350e6a48d3388f2350a38fc71f1a4634a468684791a5f352414c8de899fb170c2ae8b9307ae16e41e6867104fa09fc1738cfd09e9348e6a382991fb534366918d4299fb0f341e9928d24521cb61d281c50e592e4e2ae83d7078a0f3468682b519fa34bc1718213042a2dec00985c3041e16c401984d1152e2e4c04f8d3a9a5f34cc6978d5e99fb34cc6978dc70aba36cc6c68cfd1af636ca6c6cd5f1a52363470084791bed36361638e3f08f239ca6bdcdad058e37426afc4f31b8534ce1e283d71a1a0ad46e3855d1b6651746998d611a2a34f4694847928a934f66b682c51c0134ce6e38db31a660f341eb82e1078a343415a855d28ba170c2d88d2909a234f45bd82991bc611e46f44d3d8b8616e491184fa9a670f5c1e28d0d056a371c2ae945d0b86084c2dc821509f6004c01985c30b6213446a1922308f23522697c45f1b8e1574a438cfd1a5211cc2368e389a5300cca254cfda8ba1a3c1e283d71a1a0ad431f8cfc9a470a646f14d0d842a084c2ae8bdf8062004a44cc6ed06060a647ed871f8062512a2aec71f0aba170c2dc84f50e3e15746868e4d1a3e22645ef945d07ae084c1e2821508e2345471a913d05693436a2e88990e3e15745ef863f0b86084c2d882151a4634a4686913d09a251c4a434d298aba1c7c2e185b909ea0f141eb8243056a517444c871f0aba2f7c68ac63f1a29348ea2e88990e3e15745ef863f07ae084c1e2821508ea11ec718913d056a348c68a8e569a47170c2dc91ba9a2b1a3c67ec71b0d612f7e6918e5f08ea39422aec8991b922f7c38f945d0aba184e31f868f0e3619f42e185b1265a1344357455d8f6e1ecc5ef86130e3e16e42e184fb19fa16c42688db3078a0f343ec843b1a7a347c6948d171a2a34cc2528429197e15746974d3d879a16e43ec85c309f619f4a458f330aba357c14080f51af611ec7138e6f1a7a39b26bdce211c92391469ec4290f9227a267ed45119f934de15a861c8e5b1e441c146139b661c7ca2e8bdf078a0f5c10a8213227a0ad4396948b002600f400a86131a7a34dc9078d39008a078c438945e8c2716e42e184fb042a084c009803d227a00543098fdb1b0e483c6ce804503c621c43d78e688c27184c8a94d5f879a0f4c2ae920f0705184e4848215042644f407a86131bde363414c859112c5184e16082150426004c01e913d002a083c2dc83cd0e02267414c8d7b0aba483c3ed8df31b2a01140a486130f921ecc6fa46138c26261c495809310151cb62dc85c309f6242410a82130026111433e8cfd1a3e34a4a2c81190532454c88a932d01ea1cb4a0087911a6626fc697c7c91a5d2f7e6af866f17bd3636916920f1b1a078c6d14bdf8e3e170c1eb85b9079a08541088e8105c62f7c27d523b9c6a378c380930ea2fb011c91d91f09e67399423d8e3e9d034a14a2e4d5f8e3e22646d983d704260f1410a8d491a46397c70081151abe39cc23d8e39227a0ad46f48299290a26726afc047022a084c10a8701058e47c443f889b06060a6423d8de9227a38e26acc13b133d1c7e44c8dc91ab21c7c2e185b91abe19bc27f4d5fa8ea51726acc3c507ae356415a945d0e5e1c7c1e6915705c6515c6adc63f256e1a224e4cdbd08e2370a4d8c9b1137626d417989e493770bbc17b89ba936326c44e482fd13853566a2e863f0e5e1ac431086889aa745f40514b99873e0d6a38fd45d0d1e1c7c5cc8d530c7e1ac26a9c8991b912e6644c8dc90cd6517438f83c507ae0ad43258688913351741eb8213078a085444c8b991a0244f415a92009a03138c680847d08ee520a680cd1b08de345a5ccd45d11321a3c6d983d704260f1410a8d350c9244f415a8b9919fa343468f829900424c9c23988731a3620ac2798d0128c6126c35b4b99878a0f5c10a82131a6a44f415a88991b66084423f84772916351c7998fdb1c9a0a6499384f324fa21bc43b813f1ad215f4411898b0106010c6ce92e726692266109821511322e6489e8d359a6a11f423f8e349a6b347c23c8d16973322646d9821504222e6467e8d291a1a347c37d8299264e0464439889b1c0e0c0c68082c117bf05140824b998426085423e847f08ee522c71a8d471e6639947ed8e4d0df60a64993887310ee226c4118303058e37f499080131b3a00f4a328d86913336cca2e83d7078a2e6415a949708fa11dc44c8d3d1a86351400d8649097e4d2c22a84e51a6e1564a448d351aa6010c43881e103c6523244cc3c507a6379444c8def1c7e0a6432484bf269611546c685591d020d7c1a18b7c9133139444c86fb1bc62f7c6b148998df613941e283d30c9251e425f803d08aa15641af88991af635645efc299264e516c70348998df60f5c1e684e505ce045400b820f11320a646af808300860b24561809f1852356c0b294929587) (ReplayFast.packedGroup 6 0x4b8a484c0671211098e01f8262a53f1054a1a528f8a1217fa945c42f21fe5112942c4350456021c0be5283831608b25ccc32b031a2e6292bc40f0f9548ee2ee935ca46b179420e87d6a45f124428b84faa44711542e89428a413178487190df04660dac3e55201883e040c12051bb8fc6469e2ec85fca3334a3c2685193816e4f828aec0b92809454e0d090cca27b1e2c1c151078bae17f2739c6d90fce033a72fc1d1253d110622082329caf08d499e81229ca3177c0d182329c9b03cc09e4e49a20e10aa479c2ff11e538fe188843e9c73176c3dd87df0bfe457c47b86bb21c633e406882349c6b17c4718c0f321cd38862fe8e17a2ba1f2a709c5f308461f5a706c1bf08360dfa700c6d7019d37f617182e7010e4dfa6fbc3f326d60d626f2c6e30f0e1f4a6f1c4910a2e1352286c50d0241365e3c487d29abb357427d4d81807a157c9d14d6d8ba208aa6b4c6dd0c4d358e28c925e9ac3026410f4d5da35a018427a4d4588421b643ea4d438f0e482269ac4230be6033c3eb86d1241134be211928a898f12442e284bd09f512de25b84c70b89191e323947e9a47016491a4d1ba51a17a43219185254e173429984fc9a2f190c22c806708b6451c688c5cd092241aa686c05702a207d40ed4d018426085469e4b8380ca160c5c14251868609425efc64929212e560328b838afa51a2561c4bf0d5d272602e81de936f015472440159392005402d85c3289504ae0d08d92802b00546848ac31b9a04ac5c1855d241626dc726846f1c692e0e710812b8256373438f8b82958704ac6e445c3800e00b42ae412b9b9a18fc561946d1586373431f932f1586373400a83d70b720f341e985bf05c604ac2e189c900aa015c6b094730cda1edc3ed83810b0a2e524e4c0151a111cbe014863d049d170e00a8dcd0aba482ca25802d0e5e2722095c5c30b72344409585c30b72015427f4b9584222c2c5ce8b951af62e3a561cdcd0e36170c2dc8d229393346c68f846d1a2d00566e680150c7e2f7c68094871b9a2b0c6809479139134065618213042a340403080129a0337345618da5002a0f5c1e682e11a02170c2dc84fb1b9a235c00a4d018cde18fc347871b0dd6189c2dc83cd07a616fc3c087d70f521d5a561cac31b9a340400a472f800e1cbc2ae4d01800e157401c8d010e5f1cbc2628d5a825704ac27f4d019a0211c423d8e4c9a0338c423a8e3482570f5c1e682e30aba0854108948702560412561c0070aba00e400a8dcd11ae371c23d8dbc92fb18f497f495d92ba25940b3897c92bb05bc0b4895c91af19bca3a481b90de211c0d8401580d637341eb820f079a34349058d6d1b9211dc23f847d1a6a34bc71888d7000e005401a80371a0236046f18e3f09ca0b9c31886fb1ac6010c08782c91586350c037917d103a206c6fb9133108e19f4484911904a221e42b2836302c206c46cb4d4383c2078ca4748d79b9a083c10a8da51cae03346fb812b052a0acc32e8d631bc6235c00d90eb22a934f601b80129a5f13142658e349a1b34346e68d3d1a5e394423f8e4d08fa35647184d2f88ee15740038d2f1b9934f66868dcd233215740038d5d1a7a11dc697cd2f08ea397a69ece511a8a11fc23e8e4d1c6248046f24d2f88ee11c4a3c8e389a1b157403580611a1a04fc6a14d0d8aba019c69e83cd00c20f5c17080071b9a138ca3c8d0d1c0211f46fb4d0d9a1a39cc23e8e3e9a1b46646b482cb16f635b4686847d1a5d35b670b847d1c1935a66b6847d1ac534f669e8e171ad211fc7094d699b9a11f47068d59897e44d269ec55d00c2019c6ac8d3d1ac211fc2718dfd058a35a26acc3cd0aba01841eb806705c2184c0358d589e670e7c1d581d89d030f5c1e6837727364502737c03f1c21000e00181b09cdb495c6a442ad807a0ab2732c7311cc939a616a84fe9ccb19c4a394e57898a469a724c127025a1572722c02d00f5389e09c807c9c43015495e4e1185564f7a6fac63b06864b6a6f9c7b706b537be16281e706ce4cd48c982689bd3191497248f191e213fa6e8d0eb049d36ce1eb83c5041e085406380cb1b5b00dc15b4da9826a4a6a6d2c213042a019c0094da38b8616e410a8211020a0b6427a45b18b86083c2d882150196031401c84ce9b2b178411a4d8d8cf211aa6bdc1ad0eea36926afd0e5085d357670b84771c21352603391529a8f22ec21542ad8426083c1564d438c2626b269dc2c5133d34e69938d33a8b60c0a691c72f09e921ee163887b23e133f631f8bdf8cd64a0a349c37f06ce2e3a309c55d1b6634ec08581151aba0154684455da8ba1574309871f0d252e4e0d080971a71253e025894e8e3f192401994768d271574a25871f0d26184c6d98da91a7636f414c932710e6226ca3084e309ca37446ae86fb1c0d2e0ea308dbc9133041c03c471f9b921a4e309855d28ba170c1eb85b9079a18fc39786890cd619c433782e3245e13fa309d45d17261a4c38f88990c26397a44cc55d042608545ef871f1a8e36cc5c98693128635a4085867704fa0b042ae8d291c6a517434785c30b6213441eb83c50b7e0ad46918fdb264e512c5c18873005e226c44c84470d662e143238562936f11cc23c8e308e3f36cc38f8b930aba34a4349867704fa0f5c10983c5042a004c01882b50e2611e436d8d0d17111c7ea2e8b930b8616c42ae8d2909a2)))) (q (q (ReplayFast.packedGroup 6 0x1b409155a9805e064aad3d4d3054551a63ee9468ab4b09941c052f18a324bc20eac05d03a9562e20b958aab47168c2b655a1882e567e3f593f0ab3b46b400391beab37105487344cf8b9a133aaccc5130249563e20a958eab2f1da43b293deab2b352427c55938be2507aac8c5f121dd563e068890aab1b105c3f7843a8e4b1cc43428725261a189aac5c7ef29b15626103859103bd152646f85488cdb19ac336467b8cf61ee2ac3d0ff085d56162959036888314bc2ef844090a321440f95583837a4a1aac0c53b0b09244e48d8912aaff0f94abec167043955ee373827f05c155860e188b086ab0fcc1aa82b304590d161f983452ac154d61f982552a6955e620a843caaef026410d55758b6a55ce055808eaacb55944335571a37a4a1aab7c5190e8555b629c87830eca52d234ac6a30d2a189a75dc775034e3aeaab5cfed06d24042ab4c46f1e01438620790e0aacf0cac1bf556590a607c2ab1c4471d8d558615383dcaabf17c4aaec23d00ba439aaadc3f3031202f4112407580ea553c0178224aab3437c91d4ffb9fc63cfc1658ffaaaaf46f411c55558b5216b427f5553892213fa336c66d0fb555462f484f4aa9f00b403b554d92aa48eaaa5c05500ea002408244438d76110aaa4c5ef1bca35a43ec55018bbe103c91d81ad2a010d261a483dcaa8f144c0915545913e215a706c1bf2a8a3832a89c5f1047a544c8735545870619ec13e805f0471550e1f9825503120d5aaa0c32b0f160e02870c28905c224bc06886bb21c236526fbc2571bed54fe00581daaa7b016413f50e1a1c24f9aa8ac4212a2954ee3c58e12aa7311142a355378bba4de2891c3090512448a9cdc6a92735448e20f9122aa6b02f415a55338f2207441c1553183420dca0c6c5cf031954be36b94e0aa5b17848b5437786ee4e7c88c827927de54ae0319258aa53030ca93c5d124bd54963f394d8aa370caca7590f90f86546aa91c3fd072210baa90c1db065a05441ab551f865a0d62a8ec07d1dad54163cb87daa2471b6c891469f87920cb48de90e68d3b1aeca82460f8d3e183c34e42dd85ba13d2a8dc32b21f210643e29440aa3317a44845517a63e134aa14c3f328520d5aa8ac6e50dbe52b2a89c1b72379544635582b89a6b033c3658d34aa1f124498f84d6aa1b53146b0550ba47a529433d82e2a253108c2f99128a9b31b5ca6c55098bde507aa83c3e51ac15416068941eaa0717bc36b8d5ca8bb51744ad5501a1c208ca9a2d257268a08caa7cc5f10db653e2a7fc5ab0b76135aa7ec85905f653ee45d8430a9f3040ca0f54f786120a2421086d91a8a529433d892ea9eb09d4497512da7ce44b46ca54f383824802a78cdd91bba43e2a77c19d07054e9e2d493a6a24f1ba489354ed8f8a0a341ee54eb87e6095c3b48358a9d317a4a0f54978bc2525a93ac1bd24e9539e02a8078a9cb1f743c594128f2b030c3ca54e384ae1da41ae54e18fce453aa6fc78b28e544068808868a9bb0c643a151bd81fe46f2a6dc7e723a153662f787d8a9af102c11a52458202491287bc213065a43daa5dc0fd2975535612a818706b9509e0c49426a8b7036c205945aa9a7222c42e54d1857a1cd415a54cf87e61aa412b82bca99b018c13e54cb8be643baa64c5d30b89531e0bd81890025531687f8430a98706fc90054c1a1ca10c28d7c3f5235d52fe8728234a55b50fc11e5129a252017c95654bd87a20f0c1ac54bb81ee004aa5cc177002552de11e90fd03b552d61978756a9670d641ad803b04bd4586197876522c1449e21094730512040c900912705d5456e3c4915a8d2b125c34a54b1865a004aa57c7690f7152b687b832f0c4d1e562e8822c8f271e543c954ab82f6004aa54c52d0ad9529617194a505cd528e21a94a30455529e96083dca94b017c13f54a3806a0322a50c22b086a00d4834549fa1fe10caa4ec7e71c01526e08b8f22a9330cbc1ee549781b608d2a4ad42906bd524e0319128a923095c15c548f9abe45aaa46d0e50855522e01c845ca91300440ed5487822e3b5aa42c05904f1520e3ee911aa8fb0c7c8005477868a0f72a39c5f308461f6a0c6c18d045951c63728626a8db0d1415e47938f26189a942c5cf250951a63c591d0a8cb1f9c88d5461851a4c32a2fc78b24795176461842ea8b7177c11a545987ee030c15d545786424002a2ac6df2619514620d83dca61f0fd49875447835a177c11954418c4e501413a8380a8530f4415e54058f0a1e3c31353df8d9a1b4c31345578656155a9d9c3f508694ebe2f484faa7370fcc184825705120ada36ac6cf0daa189a8b8c40b22e14df6206937ca717464c9d94871804a21c28afc7bb22bd37be0238deea6ff083ca2046b580121ad25ccc76b1731488e3269222a6f310349d751998922466271fc4151c7d36962eb90fa9a2f369468b42518c7609424ddc2f513754db62ef9446a6d70064a32536787ea4e2a9aec3e926d94d3618a9378a4ff190c97251fb808e49fa106c04b23f5053e106814ea3b307948ec534b87d6511292bc5e124ad48ee204923aa45f178c9174de58bde37926f1c5c91bc54cf602d8da8a667014c999533980ca51f2996c66f26594cbe02b9338a6430fdc9a6530f8b9e4d9a97fc64504c14b9e0329320a5c7105487846618dea1984164868b0d89231610788c4a40317c490052db807e) (q (ReplayFast.packedGroup 6 0x1eb41af56c787ea52c4a63835aad8b0674b4a56c388165a52b60c3fd22cd264e4c589752696264a540c09915015afe591934b150d5af605a801283770cb40dd42318bb6508c11856bb880210c24e3c9c1288e271ab5cc761021e044c76556b7a04240b423b8ecaad6b3b2c23e9014801300240038104ad67026404d8a94ad630efc3ed56af9932511c66554b9806a52e2b56c85926955aae3248454a9171924a4556a987920efc1af56a7805e52e403d5675acea2c42b52c10f02163a2ab51c4db0aee119cb4fcdb30ab95a5e1f283e3156d0446b4b81112d3e3ca2b50c1ad2d295a7e0848eca822304340888e8aad3b016cb4dc03100f15a664318232ad2f3d0c78c81171d253cfe1f28aa68ec33cfc3b08ff4ad2b176ca1182329513026c04b8a88a8ef0d2ca3b52b38f820cac9595689830e05dc8de49a78a22140c4d3549587e600e401e9494acf75a24b3d5693ad263ca408a8ecaad27046408d8e8aa9373fd4a4d8ec2ad2311ac311853eaacf017402f956696f70bec584499f933e2dea7f4c2c9058a3fa2b47c8d50bfd59ee5918b3305e226425bdcb912cf62e024cfcb7b133d54a635585192a515a364c48b1105ea2c2a6b6c0b91ad95a2e2858c0ead135a2458e82f513155a2617782fb13195a1e2ed84012d0b17fc4318234ad07142c4c456819abe08d2b3fc40b289122063318880acfb0ffcae08b2cacf70bc44d256798a4202dc0a25677845a004c2d5815aaceb2c2c1778b08a84b176c2009424ace70e444d1567185ea28824cfd66b133d2dee17d82f516f559be1f189bcacdb01b4288848294670bd417d8a32a9130034a44566b85de2672896d0df21c60a241838419225959a62e79320accf57fc3bf94468ecf03cca1b47638ec61d9ab32c4910176146c8a45663a69643fcae05661883638d2b2fc0f3124d511604f8699288959762058e50a71b0aec01d938cacb706547af5659874201fab2bc3a300fd07de0fb92b49c6317c420a8e30a68f0c9cb1d51c9a3924d1c112563d880e58f2b2ac5cf0455594e85986f721590a9615283dc93931d4c4e456518ea60752407c285101d0dee05e83798302089219bc4232a760ba40ed42a586f60cda0fbce1307e255e421185f3047a0de4aae8927019e083c3e0833707ba022c152822505d207dab27cf231d86042479f47538022003c082433782ae0cda1b2c365101d0cde3a98336ac8b17440c09644a55b17b4956479587ee1e52941c5cf07ee02f4941564d882a4b720d9c4090365592e1f7936eac031064b0046b1a3321ac20f5c1eb046559263c881d6ac371044b0d505185964142b23c0d12c71591605f8226ac8707449005583a37a560c00951838cf2460ab20c4470a8958fe2838124ac7b219c4509530ac770a141f38806a56b0fc495a54598d565162a98c327071e54c2b1cc52b275d56964328869100e224c19295a5059958de1c9949f26b958d61c98f60ac670e34a46563189d2497ab17c78b0fb5539620e94e4ac5b0e3c1b9562b90b24d729adc40526b558a62f786270f261b8c3ed47558eaa14ec19b56278fba4d8ab12c333070149be2d4926ea8bb100ca2e453d8a7a1d5ab11c7a10f561d5aae4c76d0f71543687190df2259143617c850c83671774ae441af87ca5432000c1b3000206bab10c43121fe57fab0fc3932b0e4d72b0ec51925a5244e489869aac370e8c21d5393882a4e4a4a4c1a7129158663cb923cac2f438c86f8d9527ce034435d82eaac2b033c16c8926829f05840a75505883a5412b09c66f0c4d534e1e08382a88b4f04a699444ac2310743c5960f8fd61f5ab06c41d0f161faca0955bbab76216a16dc7e72a75022e16d808aac170994167494988121dd44a4923a901705840b5880aac131d643dc560784e60b82b02c333234b1d8c8d2560380620982b00d0e321be4d141e8912caadf1b6cab755ff87d205bc10e55fd87fa10ba896c40f2259511e2039446abf7216410e52e9807e4ba2afcc30d082610eaafbc413060a10ea3b3c7670c4d57d601b803506ad51c63bf934a8ec30444761475d8ec218443ae46df8dbe51c2a9fd5ed2a7e0322af9c69109fd57c60038192abdf0d6c01d8358abdb003400380c8abd717842078232a413103c90455e9805a4a626cac40f1b29579e2e684d70b76158aaf2c3f52bc1578eae6803106ad57860c1933127c1577e36d941eabbb0b5c8a755db8be6040c90086e9247a57662c19552abaf0a3c0568de6abab1914320835caba71aec06882e4a7db4fb417255d18312096c1ae467b8d0a19eaa2ed45d0f99573e14793e4ab9b0d5cadc825eab97192c35855c98eea1f3a3bdc32b0ed21d94a2046e78f8a1dea370c6e10dce189aae3c1cd038e004aae2c103240244ee89d806305c10dbe20485e124ae0dbc11954998f865262abdc035006e0d7289dd57b05cd0a4e2e6913a8117022c14954278ba20fd4a1355c38a761712ae0c3e3086156fe2bb85e92aa556f643395bb90a607baa55d30f07ea083c2e892d5118a1ad4a5593b2aa67106ca9951af8ed646ba998d5b926620d5a1b6c36d05994d162f0840f21c6437c9a253d3883a4f4aadcc3570c9e0d6aadbc61d1ff156d63b785848d3f17c434f55b387ea06241ae8037044956c603281daa8a30caca285497a92e56be43583bcab5b0d6432594b283d7219c42981eaab57) (ReplayFast.packedGroup 6 0x5e747198d270d1635ca12fc3d907aa16f4018969d04be47ac918815b002609c69d693aa84b748c4102835a82ef5a9423c847d079e0f5432781771a4239ac018805b00f647ac91882051b3e36246f58e2923b237fa0bbc64f0c9618bc1e783d509ca05dc020806500ce016c6838d0f1a4e34b4681865d09c634ac34582cb04b634c43d3837f2b95096e3a583710c32221413841778c361394327864b0c5e11142e083c70b5e16f423584e302ee00c401d803704b6349c6968d031a5634142b1822d19fe135c43c857b0cae1a2c2a184a90106341c6988aed18ea01243a5880b0c3105de30d84e50c9611ac68583d90b820f1cb4e933d00f604e404782bb002605dc12e56a59b96584e3228e58ab971f0c3e086792f3537ae88a8deb121135c62728d70a60b1f143e196a4a407128c6704ac38f8a386c5618e149ad7385494091f11cce393c2798d6a9cfb18ac3168e7d1ab239aa73dcd591cf5352e37a887a85670a54bc78651008e386433a8e752406352c15992791ce2398437a811b10f5480ebc786751cea0a540238e1907b20f1c0488115057621ec6ac87011cc139760238109260939663e287c32c25395601b82a9025241a2719c7372b95363e3e285c107b616dc2d78e47230638ca6c5c917240519cebc786ed2b96362c6fd8e550dde39643398e5d263e156c2ac8d8511ba396a6c5d78f0ca21f142e083db0b6e16bc8c186751b163a1437790409b175e3c33a8d8b1c124c7cbcb85591b1e23747414d8b888a1bbc37c8e05263e5e5c2ac8d8b11ba39f2702cdff1bf2356470255cb8f8a572abcec7c50dda1bbc69395cb8556572abcdc57b0f315e6623b847d1c65519e3159466af2f19448ff57958c5a1a0abc9d79308e611e471957939c9e11bc71b57919bfe014c72749018afa07ec480578f8f8a1f0c3288626af1b196c32e8dfaaf17394c71d84711a495e26317862d1c855e1e334820d21d61cbabc2c29b049d5a6e02c969aaf07181c2bb53b98fc64ee2bc0c7f5075257e2bbfc9fb0d3227b2bbec3f104495dee028856908c51c8633587210d115de6379868b053e1a6a94ac5cd252a158abbbc1672b7655f2bbac5c923a95dce1f78313087d5dc635e915eaedf1aac3a1576d8802176c8b455158f825452acfc4232b3d583e20b960eaed7179c20a823ca26f06848b5838f2b79443e24891368c7718f48874253804a18ec129417183ca05240138170a3fb0f4c1e6837e90570834a31882b10fd229e45391fcaed31b543a1576785524b6a407c405101d5d961b1953caec7143c2828bc6aec3232c231493992721d72bafd4c5219d5d76b4793b8aeb71f8c64657598fc633eababc3f12ca957c6abc807f07de0c724f5c5110a0627aa504ca69147a027c5044e178bb2385a887d10f089928b600795f0935728b403689aaaeab1a645c5519da33a1d72ba9c21b2ea323ac2fd52ad882a4ab2ba7c411074610e2ba6c1a1080e5a52ba5c5cb045951b61f983d128d95d269ae877f1ca125261938948ae8f0bf4ae057458e2e204c47e5743a2ca1802216c38d08591f5621087d4ae830fa410e56b9ad7213e2b9fc40d1c414186830847d08ee4172b9ec8c3086555061cf95408d6b083c35a572587ca5c92af4c1332bd1573e1f89578a8ab0a44a2a4b9987ea2e62128c02504a138fe1f78e3e8a7b03ecae74335866a14f2b9dc3d7002a1a5c1e282baae73006c7ed4e39881e38e211bc5e1046d50862f09420a71f0fdc9c752d180ba4b42936c65724d94fae03293ea83770f940dd573781e6050ab9ac5d927334e642fe573397862eb4a808b10ae63100c1ff83fd18795cbea6393b2ae5b0d642b08356ae570fac10f57298bb2176c58d5727877e0e0ab92c3eb18155c8e0c3825506ad5c862c8846aae3f003400380cc8377561c10f417782ee06eab8ec5d90bb6175c5b8571b81b659fab8cc5d90bb6266ab8bc4011ca15c5603191b6938f29fc10f83e516b926364e3898cae27242427c571181b6535ab87c06508d55c36006800701895c2eb4c85fead4b19f4313564f8bb6215c42c90e311f208d408985fe9e33593cb528e93022a3c62b5cd3af08d5522e265948a8ec31d84b5c8e9302363d0a6bacd750d0541964838922a0c341842389064ae131da4b845495a92a115ab84c2570ca51a56313828d0d295c1e2ec9168ae0b0f948b44ee59dca3b7c2378ee0ae07186c235570187d60872b7fd11d06315bf60fc9172ad1f5a3c4ac4e179c2e17fab7dc5d92376100c9ccd39911ed5be617a82fb17d55bde0329570adeb59cc4d256f387920efc1ac56f1a73e50cc13e56efa232397c48456ed8c02459421956eb8022002c06456e989523ca2b73c15503255b96201915eadc716dc2e084f4a33f0fb48cf51bfabea46fa0c6c3f503195b862078b9cadbf01b40f8545184225142945c3eb25155b76816901508de4082b6dc0c1292a134ab6cc3e5043d2dee5888b7b131127be28189eeacef55ec8344ab187ea531ca589676837714ec0dd4aabadb22ac417a8aaaadb30bec1788abaadaf4fbc962930aad6b5ad481656d5a26a1154401864d06b95b4e320864506b15a4eb498456ada3190c22d56cf87c62cb2b66c9bf139a0bbc4f45495807e5252746ce8d1dba046477656cb881630f2710c5d91c415a4e1fa818900720892a4dd69329355b260c995cc8f5b))) (q (ReplayFast.packedGroup 6 0x27aa73ac4771ded39be3f593c89cd716e487c4851aafa059c4284e6791a623f2730c8632e2d38b62108e2c9cb745942174e53ad5a23e2727c42305d1392e1e1958c9c8f05a489b4e438bf623ac9ae486390c617ea720c40b2e9138ee0d397769c6f106c0df930a9c67111c80a4e2f8efe57fa716c6d905cd38ae2e880b9045938a61cd92cc9c0b0fb47024e25884650d2711c5d127f13866195841d227938568028ec508ee4022707c4711d99382687f821c9c0b0cac1cd835a9c07148481b4dff86560e6c208837e9bf710549ea4df991d618026f9c40d2e69371620e95409b83142c2ff4da18bb24ee26cdc1672ea5047e0ce81e30482034408f4d99860a44326c7c4152655362e1d3919e9b13104c717492b862e4e1241ac92b106a038a6c2d00308523fc26c1c6372f0935ce2d484349ae3195ca334d6f87de48926b5c6652ef518ee014863a9acf17bcb074d658bb6101cb854d31883e439a696c5e30b8934ae23e95689a4b0c2497b4d1d87da5e0268cc85b11c2151a689c3ed087d343e201842e894f129c80c444d8a861132681cfdb2e721b1a67fc1352a9d2a860b4816515412e965d28a9902ce288a561c05924352466084806e92270fc49e248f1a0c23b92453d13501764b6a44ec05725dd1d7e3ba8bb48e4704e4b4e46c980aa49ca349d1cb178119ce01d86c88c530f1c1e7843885670804713425b8f9241020bbc2b302ee4ba498f922d0c5105de12d81771b8a342c2388dc08c9f19ac3914629878e0f543b58df285670acc6e544ffaf3234742378d18856705dc12d82619b8a11dc685425fa30e348423b8e4e84b705dc1ec83c70062096c27f92ff04ba4ba413092fb0c96097c7298e5b2f260acc03e813502720aea159c0592f1a015c6cd8dfb00aa359c2db83cf07aa07840388205040238943148d8484bf13fc974803125fe096c02a805700b205dc12f8673056604d403e8dc1079e0f64170846f1c3235bc70182c5040a193a339c17709fe4ba401892ff04be4bec12d805500ae016409c867308de372a339c07d03c216dc1e783d51c7637e46b28d991c865e348fc82011c46360c314c3410ce513fe12d80550b6e05dc2e084ff09ed097ebc9825e89ff05dc1ec83c70c5201f409a81391b8a13fc2378dc125b61c7c15d44ff82ee096c02a85b70f8a17043e184ff1b9518a612d80550b6e05dc3e285c10f8618a43498e5309ff191427f86268d27096c02b81771b3601646fd80551ace01c40f083390b6e0f3c1ea978d0ce60814712467384820e2c1b3837f13462c3c06d91748c53096c0f0833900ae0164314846f0d260e2c44e875f078e0f543398d98913b0f1c1ea8df90ce70804339475f86ce229a349c3c707aa08141008e230ce747bc1ad46298c52372c12d805502ee17042db864511e118a612d80550b6e05dc2e086291b9613fe33584fe8c9f368470183cf07aa1a4c7154629879e0f6412d805500b20b8403887c50f86189c32282571c3244244cf43719ca6097e71d846d1cc1096e018807b078e0f5412d803100f2097c008807b078e0f54918820506e24eb4998825c86e300c403d81770b820f6403c825f06e2081491891eb2f26041c3e287c3078e0f3c2d783d5011e134409680e705665b5caf195b9052a0aec31386af0dda18a46e0846d1b8918a67308e151bfe5e44335887b1ccd0dc66d4812f011d097e01883d50b7a097c00942b387b20f1c12e82610c960aea12fd1eb2462056a0bbc1771b820acc12f803100b601ec1e383d504b74ba48f7825a856705dcb0983711c7644d498f82b31cde193c73886290c66156473b42b3ac2619449828e0305664b6a327c5c10b5e39bcbb384d48c530dc4b0981771c761944bc786751cea3564738868b0b6e16bc3e285c107b6460c73c931f0a82195497483390ab239dc3a5875f0ffe24ca1b8c17708fe0dc43e285c107b60f1c2db85af07aa18a496d865125d25e3c89a931f052a4c148c183390caa19d424d85410c9e19cc7338e851cf65e5c2ac835b1d061d2c3af893512221a0c38187b51d0d19cebc786550ca24c1422f889d0d06519c37686fb0dee2b0c73786731cfe1ed4716489d808e44d424d92db052a24444878919120a47ec44e868b0dde1a6a44ec45f113a398c7378d6a913b35646b8464f9c0a382434586ef1226519a314ce370c52390c44e8df9222a24241b184e30aca15ec7208e470cae193c3a592c2913b19742718e410c9e243c48291fb09ca3592327c68328ce1bec71e8e331c1d18a622f87c50f86193c3d893050c4e363c7118df909c619546c58e410dee1eac725437182ee117c3e285c107b60f1c2db83cf0b5e0f54314862b260a460c70283711c6e5e246c78e3d0f621eac71983811c46392c21d8e0f06d210a45d64371a5d24c7c3b58e7c84bf05dcb098d251a324ba498f825f0c5a1dac696425f82ee3464328978f0cea34ac2db85af0f8a17041ed91831a62195498f96131a4a0dc46908d5904be349c48d868b113a1d2c2ac8d2c86e34c7c2a0978f0caa4ba419c86f90ab234b43a5875f126a513212fd78f0cea34ac89a849b25b60a5432896131a4a0f641e38d5924f20aec693979d242505de3e287c302ee189c23487c30f8a05dc31386750caa4c14b52847908fa18bc12f8d211a1e34ac2728d030596012c1b88d130df6202e48b928086e3) (q (ReplayFast.packedGroup 6 0x59c10d844710ba216c46988e1095a168c2a357d787fe0bbcb3154c188020bd4a609710afab107c87857d38a221802be8c50b2ed95f3e0d19694af9b03cc94357cb883e03c411c57c98ff64002be3c41f21d15f162238482a5871794961518185de4602bd9c83d02455e562f185170c194b8e1f885cb26824b8c21a57938be25dae873955d25095b1e008800f2d8d4b8ebb5944125c55bf62ed9710a9fb0f9404b94fd2e5556c61c995b0adc71f8cbce4dd18fc637429f2c28927c95a6614497a1060e4f9617091032f660ad207dc289015603ec9f247f18bca1fc420b87d6906b20d43624e0987ca3824687563b833a438c86655bd8bd61f4a874c5e721e243a411e4c39a23630e2ad8c40129cf56f41194dd1880638826b4c6e31ad10ac600d80471ba209ba153c2a705620f72a4fcbdd0fc22f02a35c29d01455106043803521d14b268739235877e08aa8cacbd721fb2f04734c7e517b1386e310839f0656188c30d94409c170beca4f90a29bdb1e2c91a4dcf8d1e19d431349198086005c48c4dcb8f82108c87e4d818a2e083c24885e30b9216342cc825f1b02171487891c5250e056420d95b08ad714bc2eb856a9b770f541e3817706ae1db26d7c5c90a4a18326d5c5db2d3217ea6cbc7e52d291b762f784970dba13ea6bfc5eb1b2d35f624891349a8304bca734d3f8066016c23591851a22116269bc15103f215f4ad88065236e106c97383d90e3b0e7c8a2462980764bb227fc6592f290f662ad81f925910dc62ad914284bf37b412f8ddd0f5605dc1ea83c706b20f3c3d083811b5e36ac6dd8dd71afe51aa130c1290455097e1ec8ded1b96386c340825f04c20f3c1ea80591c1607ec92e8e2706e1097e38e83d91bba37b46e58e1b0d0205dc1e387c107aa097c772860b0f560d6431487fb17525f1c6a08d7d0ab6200c293899e87b337b470d85c10b6e0f6416b8e6887b337746f68dcb1c360f1c1e787c108721c7427f87fb2dc60f6227fcddd1b96182c12f43d99b9613fc6ee8dcb0d0237b41e783c702ee0f543d583590f420f642d78ba91a82156c01e880308b64e8c30d8741294a13041c1822b2df91c761e78ded078e10e40bb83d51bba1eac1ac8dcb0d021f143e185b70f8201649188d410e3a34dc1e38059246237b46a0817707aa0d646ee8d3f0e6658ea69fc3c71b961a040bb83d9056e1d046d48d3f17e934de0bb83d90b820f1c2d787c10ff6182c2cc807b006600b415a84d11a6e374c6e7471d8f561e848ca8677128654f4873838303f649748f5865323b61c742c687faadc71c9c12f563b9bda386cb714e1d8066115a70dc3d5079e19f443c8dea9c174b141c1827881c7044c0714df1853e2df26f0c38d2bf9377ebe28d7f9afe36ea6e9cc7917ea1a646454dcb9bba1ecc6e54d91805e015c0a881db0b0e065a6bfc33f1ba535f60bb8e0b1bbe0cfc70e4d4182ee35046f08df1068235f26a0cd91067e0d0c6bf4d3f82ee34fc6ef8d41053e386aa33c68b28ce241c4884ded8f6a37726a7d63b11750dc6bc983709a7f05dc6a78d3f1bd9353e14d82991a9d5f1e0bb83d9078e0ad4905910c9a6f05dc1ec85c1078e16bc2688d36af8b05dc6d54d3f853a34fabe1c10b1a712276017889c9b03172c2f180f91b020f3c1e3823d118a5f0687484349b03145c24885cb041e178c2e28d81017e46f4bdfc15521fa5ef61df84349b03172c10784d509a236044a957bb88020f9410f88592c9e53ea73ec3931cf9086e0b3821aaf7313546c0917aac0f0c0428a9168aacf1064144832b21f243dc10a973b2bea004cab39606af6f119492c57b587a20f0c1ab4d39853234e2b5ec0a92d79478e05891e29f273e4c76281e31ec13bae7758eef08e63bb2550caa117495ece325947e9a0334042ae51db8016476abd8c15d219d5ebe1ce92f8af5b0bb41c59600af5718f40148808af530becae057a785124d52bd2c0f128715bb628a83012dd945968dd91651a1d5e8e28a8600a5634ac447c57a185120c1c173579d87c25e72bcfc2ed05cd5e761c9842eaf370e7c9a25355883e4d52bccd425238e0b24b9a57918a1e5e3eb479378af1b17b4698578b8bca1f4a687c3e51a1d5e262d785b70c193fa60688fe8aee31f7cbb857858fbe4142bc0c30505695b5e20896d6aef70e6c8a257778bb24de2828c40d2ee13d367a6905120f15d9e2098305125d3fee7f5904505963d127f4cfe91ff55d4e20a9772ae8b02dc15a5739834235926e0c5d91b815c2e0ae821cadd30facabe56d787364c2ab52c40f1ca15a760368124a92f082c3dd840f292d44aea86912aac2703d4172558d88260c3421c556987e24b3aaa0c69926f944361ec910c9deb11cc23f8ef4a91b02ec26854458fe618329fcc41b04794ee62978167093a221a99ec0f11cbd4cae1d0910aa60b1f8cb7252fba91a5c5a714c3ed1c514bde6fc935ca44b3bfc9128f069a6303c469852ef81220502966c4a509463caa961c7e90c1949ce2009746a44b11bc787518787fe10c28bad0152dd240ba89bd7450c0143fe3ef90fea21b05dc15b50ff881e5cd2830c15d0122086a772c4ff2f153a1e1f594449d0b05dc1ec83c7060a0ada6c4c3051b113a0e1f884389cff03c44934e7dae2e4394a294e7b87ca5db273cd7512bfd11060d684409cdf105c7374e77819e1e84a3949eb8a1e) (ReplayFast.packedGroup 6 0x38c7a2882b1daa00848148663058e47c4135804f06c624047d144c581c63d1419ac02109ca40a2071c021205220ac76a805b11063cbc016889910563b544418f2f005a012c1628029004240a402d84c5206a11e481e894f1a2a1cbc4378873105e226c071830301021c3438a9041209618fc3d48dcf066a004a68ac29505363454820494f804240a44158ed500b64a342f4866f206a012c06890452d724854380849710f60a5414d90410c7e1ada262c82b1daa220c797802d0096008481484e3026a411433191f110fa44cc6c1872f20820a5426280c90102253a441c04b0c7a008481482992676042c041886f049e241425291f122f920ae00d8883105640728bec20d2089220e02380212052220c81e917d23e24a0482284f31e8945f600d887d22664c9c6c18f2f24164102441c0212052190c337804722fa3d1427284f3206a411408d91f1110647fc43c88231ede4dac7d1517d804240a4337801b10f23e8c6f788d78f6e403a415c021205220ac6c1904108fa40f4790802111ae40a2790c47b206920ae023886f120a47c4822847b041b138c81a407989c64112010c07900423b5400d847508e240d480e93130c8648b47978f6f022a1edc76a900f03d2193c8be9044804301e4334805310564074014846d206a00848fc900f041a21f489986c70f5e4122106d1f1041a41142748f44905701e4019864308b615048f7922d20923c847b74079a07a19a423b847308de3b5481a901d004220ac0198079264e01544378f45120a0832415d03d1e5e11dc2378ed5203a008401684c100f25f7caf693290b9e0fdc2ad8434825f4a047a240218cd204d40978f2f1e8a0a64010820d10565e1c43e849b203a44cc953915520795a663c2833307054d5e29a910ea6670c248815235847608e42d49234a46f116422d84bd096647862a585c494470d040f48a229cff002c00381da9cbb05241b581e50361377e3358645246d191e1658e5d23c24cca0f5c7e314c904fe20c830705120b8413986472f425a6435d8ddf2e760f741f7813f26ae07ac73f582394625fb69ae97e191d6441a73fcbc117ae2f74201982283d739fc09fc419060e0a2417082732d32191c6ef973b07ba0fbc5e08419060e0a2417082732d32191c6ef973b07ba0fbcbf697a12fc21aec58c840117522a9c9d88bdd0bc2608c5eb9825293e2f642cc8529145e04fc0b2839300d607ac0ce81a307061e445e958258802608c5eb934510ae57fc2c98bceb0471f8cb9a52e9857244f697484d29bbf1064bd086db08320c1c14482e104e65a6432393ad04260f741f783df0166029c05d80912fda5e84bf086bb1782377c58c93572b8e34bc5e58bd917ae2f7428493049bbf2f045d48bd9154e087c42b8ddf08021064b0f9601145e2f740dc913c9bbf527c6f691948c8f10643e18307221a5e8414482e10c8e5f846ef8ba8ad3310641e0833106664eb4b4c57e187e65f82c10c3e522cd607e35d981a8ef70e7c3bd538fa3264e3a6ddc7c31b750a9e0bb82a69b9717cc6e54e7d87c239f2975c17725d518a60bb86289bf70fb46fd444d804e1132695c4791a5525261c78948ade3250cb7851718bb645c2988c17726214bb60bb92ecaa230c54a88581d8fbe5ddaafbc3ef2bed5b1e00596c6aef71044bbd4e19873e3862129c34304a54bd60bb92f49bdb1fa46f656038c8a580a886c3c7221951863529460a96f5574a5b553fa91254fa3bdc4190ef55256b559494ade319dcb784695a7be1a52b14c41d2c51571620f95c4868b05dc1a2551b873e546ab49d30f2d2551de0bb9476aa63101ca984d358fce34d295ec51b1a224af410a821308ce5af4009845122fd606e248851b275d1d5e1998756abbf17a4aef581988025ea2c0bd601152d605620b87eb05d1604e12f8d10b0235d0cbce580f9182603646a97d2a8b30a24a2c510185e2440272dce5b0bf9544605d9510b01710841ee574587ee5d126a9cd9505924f9a127c0211aa6093ac04c46b09f1601e93e91c4a3db013c8f8904523da40eac02c4012c66511aa5fc3e50802176c73d8431021a52fab10c3e52c415d7e1f2975eb0070bd4880570788065c1ac00c85911f24a3abffc3e91ac15c1e3f19706affb152c8c857718a2a5dc2880d6fd01b64402ab5c3150281467603684869faf0d7c3d883568fdb17943f64f23aad6412a790c343233a094214ecfd71e560a74790829b1e455fee2ed916a88570bbc21557f987ca561cabf55d39b2a574c9f357758bb21f32ba5c7a71c253dce1fa974a9e3b3dcc78e829f1ee93d361ff91668587437c45782c30f993d2e35d8f4d05920b1c7a5485f90be4d623fcc7f92ee95e562e49794afef1fcc9ec57f586420ae2bf9c7752c595fc6bf897f31f0e11ec7bf57f388e211d47c057f19d3e3a742368ea0afdf01b40f94d47900e351ab0fc3e92c3d3f763ee825e9faf0a747ee82991ff10a7614f829d1fad58b6193962cafdb106414482e7041e0fdc1ee833106664f94bf5c0ab017a004abf4c09b01322ae2bf3c05d00ca498abbfd77f13793d5ebf38eb71f5a07a47ab57e7afce3a840f38f7aafcf07940f18eeca8ff0b9ca3f82e0afcb048c41e85feafc752ec17357e18656559c3e18177221a191c1ac57df801a001c0634d5f9abe08cabeec32b11615f6e2ed8e42afb30cac1ce835a91a7))))) (q (q (q (ReplayFast.packedGroup 6 0x4102135c0191ffe37546eb9479208209ac14a829f1e5e49e426081370c364ca4af684b50aaa15dc235426b814240f47b7802504ca4554437890504da138c098c4e51ff500fe00c8fff014240f46ea8dd7007e4c7c2aa854b02263b5423b847f205235f498e90348227081403d8e2700b640d42399028809f197432b8feb208a019c4a54019809e40a409881131fbe00fc00c8f45014240f46a0824b88e640d2027c13102263f7c00c8f451bae19446ea9185226a1734027413182263f7c00c8f451baa375c0989029263e15542a584f082633b5405084772079044e00c8f4501423dbc0128113026105ce23f903482633b5481e8477205211fc2729034822740f40899133122204c4820870702e609ac8144173a08240f4279824a826300847f58dd51bae192438f903508e640a433e8d3e82274c9c8aa8d831e5e0a5482084cb23c9006600c8fdf00423fac050903d1ede009408982c1059241140989041231a3b54087817284d718c432d868282e7028481e80191fbe3dbc0128d8310ee208c0108feb26d611dc7d192e7205104c600c8fdf00423fac050903d1ede009408982c9208a19dc16086310c92482c797810b01060a64127849b26861162089c1131daa043c098904124163cbcbe187130df611dc81a904509c640a2098c7071b060a6c6994113806605cc797920b0262410481487071b060a6c4399133113624441818113206a138c125cd71208905ce318810b01065f0c14c824f0e0e126c91990408263196c318920b20821c1ca278d828033028481e8f6f0ca204c400f80191e5e3b541258feb058a4a0443f8905124a243c0b9902908e649e481a424b81a20bb4135413181a20bb40988ed5049609ae89a969b114e4f2a125c1311daa1944050903d1fd60b14940887d10fe24144148925121e05cc8148473206a1c7c89a92792082126c797810b010651aa0b9c0a1207a19446ea8dd71a7e19d482286fb24d904c6328803f014240f46ea8dd708fe40d423b923709c240a2071cdd7263e44d407184772051038e688890881433dbc6ea8dd701c63d140b98fff026240a468d8ed50032043c0508feb00423f7c01f826b263e01942a08fa303c605249b5881d1082493497f40a19bae375468d8ed5021e010c0338d1704d600e47ef8f2f0532020c7368083003220c441988292266207c050824b02ca2462098c1731ffe038c7a286431ede09fc81a93131e5e007c1cc8feb0562116489a800702623f7a158d3131e5e020c0858643093612fc158904087334c4c79780830216190c0108fdf1ab244d4820849b056351ac41389210c9e1984822427f82e63ffc321827f0cd60ac401992a708b6126c2a08d231fd600847ef93372c061a2467e829506721dac376904120920cd63ae860f123624da158c4751da909fe0718501257105ce07186431baa375c0b9827f1daa346c944427f81c605cc81a806b08ea40a43db920f201e081c19a8a2e82e73d140b98ed526263cbc39c864324fe193c9968671208a40a43238fea82e7190c8c285971c4d038e7b780e300ba0154030805f1f463b548148feb03c6052400c84bb1fbe09fc7ff800725fe0ce497982951c2241048fa87b3263e44d46ef90492096150424d90450c661bc40b992131236210a13fc04123ea412446b8019068211d481a833526263cbc08a806f104222ac3d983992095038e0718fdf007e4c7c89a8559209209fc7ff854b1baa4c447f58dd704d640a402992f3052a0ac482284c5206a4c4ca3c8d411e5e410476a81151a9513167f58fff208a0a546ea8dd7098a178c88744c58e02014c43d851117ad0ac67ff803f0c861c8494b87b7209601ec807807f1daa0cd42148a2684ff126c2a08e111bbe4bcc3d992ff2082411414a904b067218cc34586f10d3624e448e426b807e451c9528d11263d038e7b780e31fd604c60128d231daa19c413f87af0f6e0d8c824900f066a22a2071c131205213940719034826300847ff826b1daa011c3218dd51bae19a407190350e7204c49898f2f09d241143db900f098a410431b829f23661a2c158886f0ffe0d8c1b388cb0e923e8c27384df08c648dc2b28e7f099a11548c8913e899b11442ca852a898b12fc98a9158897700847ff826b1daa006c321800700ba3e8c91691f508b63dbc824854103c605246fa433583d248b47b740e381c640f40108fff04d63b5423a902909e6451c907922d0f6e41142b28fa31ede220480740e381c611fc76a426b80aa04b496c40e3806600843648ffe809f462c27840219baa375c010902910563b54027901d1a3640f407190350e2609ac7a284f3208a0b1c19a8107024e34e47974335809e40744158ed5004240a401992de84d720ac76a8dd7004240a46ea804f203a346c81e80e3206a1c4c16292812f86044c43f8f2f1136482c181829b2081038e4158ed51bae00848148dd5009e407468d903d0cba18c427190450df60cd44058f44809f013c2629034809f038c7a2802120521c54380826b01c63d14010902910563b546ea8dd708f240f4337928d10f215c47d184f1009e21ec14a829b0532410479784cd23c909ae0718f45005220ac76a8021205237546eb8107098a40d408c8f2f005a09ac6c1872f20820a5483484cd097611e481e8577251909ae0718f45004240a4437890504d61c56279904484d7) (q (ReplayFast.packedGroup 6 0x11e481a846f2052008423e8ed51baa375c014803703f608047d18f6f029245dc19e886f10ea2414422921902e23fac10b8909003a139426d8fff1e8a15dc01180491e5e1ff40168135098602040634037804e403c00c901d003640f423c903508de40a4010847d1daa016c67f8f2f00463ffc00e81391fd6487403b8f6f001645dc437890524323e8c2be84e51219008e00d903d0032407423c903508de40a427190450c5e1bec0114027803640f400c901d08fa3b5423c903508de40a4271904500b618bc1028e2719fe3ffc79786fb26a23f7c011d301053221cc44d8e07004500966b9823c804713947a24021803640f432b8078803b57a46a4853d05a60b0488a83630cfa0afc7a289090aca016400d903d24c215f47b78fa30292012400e900f1bd6079419881b100262124018913322ee3f7a00ed5e91e5e020c00c901d004647e408392a88037007476a80211fbe00c400d902900b6011200dc7b700423f7c00c901d08da40d400d801d1daa00c46a086450c9e3fec7f5900f25fa3e8c1b38385266e2e3c172910b247a1ecc7138bad209616648e540218f6e403c00e8ed500363fac00c901d048600847ff8025205211b481a87af1c4e0acc824835d0b2e3dbc19f9220804b006480e8029003a3b5402d920f24621ebc7d18f6f209207940a4804e803b235c0128fdf0032407400e801b1fd611c423d9029206a19bc90784e51bd23e8c7ff8def1e89009600d8feb008e006480e801d08e211ec8149035241e13947d187af06ce4124363886f120a09a42718ffa803719c400c901d004a3dbc01f8ed50146006c7ff87390f6e403c238868920521904aea806720925c84511401b804e028c01f8ed500324074087801b1e89009e05180a1007e3b5400c901d004a3dbc0138671006e48347a2804300de207489987b7201e25f46f48fde806f028401f8ed5003240740128f6f004e3ffc0718f45006e23244129334806f028c338803728ea410201bc03f1daa038c7a28043014200947b78019203a375431a87af2092113443884a908e23f7c7979029006e019c97640e3814600fc76a801900364072051c019203a00fc7908ed4814300fc76a80251ede07a40f1900f22a23e8a01fc019203a00947b780270ce2375497a953d1fbe00fc79780a11e8a020c0719035094a04340898fff252641140b980a3053e04c20b9c4a50c7a20b448f97790263399482041139e8a3cbc81a810d0032407425280830c7a0a6412740e380324074a3a904109520a7c08980e31ffd044e00c901d1c4e4b941d28641201e412419e85430c75038e14f8019203a12a40139463105a21dc3d782532091028601f8f2f003240746ea92f51fbe18f402c914d0ce254f40128f6f241a250c7ff9045014240d4a3a90410952236448f88c70f5e113482440a180324074013846d20524a3491481e1038a3e8c0a487af2092013e2a18df4807f01646d4802d00b240d401f9029008b4a342c8807a807f0064236901c804b1edc00c901d24c23b5479092611daa00fc6a48025205100fe33894752082403c6ea8dd7004a40a403395191212445431484db08323f7c9078deb0f5e15c42a792f907820f44198904904460cfc79782bd1be1009600c84712039006e27284712051006600c801b245a40f200dc019007a15848248025007e3b540228fdf00361b1c8998911009e4e8c8208d71208a11dc23f820d2051013e2ad8018808b5e5c00c403f807e498400c403f8032156c98f8fdf1fd600942b09049007e3b5423b801b20521b1c69b886f1f462414923403f9fd600642ad931f1fbe00847ff803d274641040128201007e3e8c923887d226646cc797813300f900fe01e815100ae011400940258032403c01f80251fbd00fe01f900e808b00f440186b522e500fe00c8203008a00fc76a8019007a37546eb855b1006116c30d847708fe40a481a931b08d5011601f8ed50032003c0b9803d0ab60dc44018193069a130425e822a807f0064561921b03fe3fac02d802120523ffc713824a804b19443394019804a40a40228fa3007e403c00c8fff014240f47b7804f209211dc8ec8ed51fd600cc94c81390495013e0129029014240f48f784771da901160129029014240f423b925d1da90096027803f201e028481e8f6f1baa375c0128fdf25d64c7c89a8feb0ab215542a590490c5a47647d188790cea13c488790451ff63d14270804b206a09b437c8916804b013c01f900f00323ffc050903d1ede00943189177226624440228ed5006647bc824868301c63e8c8ec81e51fd622a433e976481c74c0c43c81390cea40d437c9044808b013c02281311fd5011601f900f1ede07a4050903d22ee21bc42392e712123e8c2b28045029248e40d8404f807e403c00c8fff014240f47b78dd50cb6197432b90291fd6411497592e712124a4c16b8fdf1f46159476a911922ee01140f1814906c6206a01fc0191ffe028481e803f0cb6013c814403f814240f46ea803f1fd609ac76a811301c63f7a135c033040a496a089c1130f624122089c0191ffe00fc7f580a1207a3dbc128886f108e044c23b90292486445448492111f4500fe01f8fdf00323ffc050903d0262044e76a8033022504c6050903d04ca011c23b847f205240d4135803909c63cbc13f886f120a04c4136427f9ede09448d9904917be) (ReplayFast.packedGroup 6 0xa8a3a8c75123813cbe1cf92f897bf018c5ef4025883e0a241fb837b004a1984a5d92752aea439a012c1b702ea0092793c4151e431fd49e44ed587d2087a736c51911310dee1fb837a903f1f042f9910f0a6e4d5c211881e9caf0eb48854e118f524442703c0ab0b56560c93a815a9beb0c349c24d8b87de22a61d6958c8edb0c146c5467b8c46186c3b6867a88b317c4b2285d104d64a1c45492c8837f0fcc108832b037e106ca1c94ed2d1211623bfc77f214537c61d687eb2be137be0c080bd2ef937ae0aa91429bd341943624ddf83b654fc0a889529baf1f0c8a545438b96150a6ead807245d36f646b845a9b530a2cae34d8387ee0a626c0c6ab2add35f693481d69ae70a7c3a24d598a96443a6a9c0c12489352e0368e569a8f01b4aa34d419bc64e8c890484987de212203cc07922e931f60b2816718f934fe93791d291a7026428388d29a4b107c10886ab07e60a24184939b1a4a526488680c10daa43dcbf14d3980da58fa69bc7c30dc134ce03695989a474ca440189529a370fd414c4d1987ee5e4a66fc30928b103f6202962c81ef0c2414483f7083e08449cd94992a6a1b5417397e301fa03dc66f90f69a2f1264ab94d158602570446088d50d3533f617d825299bf16bcb974bdfa1ee43e40ed4bbd8a225c1a561d55f2955288e3fa83131a25253e1c8948e9283454c65749398a0222663f38898926f5eeca5f811982160464b434931a1be495c3b790e32bd606741c28273268a0cc43d449218fd64d8a48fc4170fd64f52153d103056a4f9419982a6923b06846d5491b8fbe33c20fbc7eb03ed18ce9af85cb041e1f042f28cf70fe248ac26e863327ba171248cc76f2dae5c54bbd42998b964d0421a8035010f106c14c808721e1245e1f8937292031fac9c143998d460e620b9d55b21e64f840c185ab015649d40b983c902b6560a465c5ef11952366b1e916a91af002c29f48cb8fae1e04aa448c98756538a463c40305ee43649bc48a9815a49d2453c2f707fe45a244dc29f0e7922668e886d70f02379435186950d0e1cf21b7c40f0f76082c87190df06de22ba441c4130fea445a440c289083243e48709499221a09d4351487f8746580243ec8f7251d21ee1e1961a90ef394c9474875860a0ea48cf487390ca255492b95eb0ede0674b6b48718fee4dba424c313108b1fd4b0d4379a3c60de2421c64d08a921063b58e0490671ee434387570c4d1d8e3b187b90d0e581431348318f1a1e0c313482d8be203cc415c51b242920a62938140904b1e44b6b482387462502410c66f21cd207e22784511ad21944aab95d928e506be1ff81ae8e4710542f687231b1d20761fb80b70459206e2f6943f0481202e28185fe8fff1dbcb0747d988ce1ea605680bf002514ce2f685330b9e083c11d90e7259250fc1e7924084d703e4135474987ee4e22397c2fb22cd1c8ea20823c8e43105c3f786348e3f556c8de47158fea0c4c95a46c98a7607240bd929c8d8f1b446bf45a79a224af410a82131b7a03bc2d3469b8fca5e8a341c1b90386478a33ed2350cdf03ac9384669882a544a330c41f297608e21d2c3a506465802051c65d0836173c11c90e7038e16d48f180a30c9d197607594328cb7106c96e4651a21e14dc8de464f82fa4622323c0332745191602d97032309190602d927c8c7b1fd46fd463b8fc610ba0fbcdfb03ed18de1cf930a8c6b0c5c88b46338c06172c950820f0f8233dc26e854e8c53172c8e9460f8926189a2d3c4510025155621195128a8b5e543ee8d808a870fdc86980ab086a02f4be3453d88ae1154003970289cf169c2a344cd80b601da265c1752b05131647488c0897f1d642a244bb82ce3464abf44b5865654ca254c5e70b961832253c8c324e506be17a81ae88b30cac1cf95b9280a4c2a226c4030f760a141f18d4687330a241e08331056e34f4999437186e2428423890aa86e311f423b909686cf144466f434da1c6437c6a942d385ee1f9473d42c59b820afe47597fe857b4d74aa2962c8567145c4984219ab0e0862158c8d50bf90a7e03091468147478c957808e80f301e405142998bce571c11e427f8bb2176c5b5426da98a087a135c5f1092217448de826b079e0f1cbe0823c84d7083cbdf85c484d3100cb03425387c65c1a127c0130322065c055965484974354295424387ee08aa111c7e92f1508362f1851724a1081628a942c84071a3caf94201a93e2f620ffc1272a9d05ce2d4823c82e30f84b8341358f1251ca098c8f70bf904be2e3938082270fd46b6410d87c26012071c3cd0b721f62051d2cd1e4d028605c85d10be203cc96440818a3602e4a934079a2ea4b34253406f8be24852033c40d2ee1013e36b95088063437c87185e1006208ca023c3f3256501160ce95b48087025c798403fa322171201bc5e70a465112018d3a124ad00a63438626804f2ef45888d651759008e6b090a3181d00866728d61160d00763f189fc8037012404192a88033006c81e8019203a11f476a8479206a11bc81484e3208a0084317801d1fbe1c8c7ff86fb122e006c81e8019203a11f476a8479206a11bc814801d1fbe1c8c7ff8031004e138c02d80230afa3e8c8f68feb0cfa5a6c272953d1a9201ecbd7813f25c1008e00d903d0032407423c903508de40a44848feb09ca04ba00ec027201e006480e801b207a))) (q (ReplayFast.packedGroup 6 0x1ed47b48f6d1ec219643a58777128e251444288cf098e3d4c6b592471eca44647ae44c78aca06742be824b1eca2664231912900a63d7216ec1950bea27ac2958f6704f725744f94069a7fe1e240a981950bd2292c2888c2718c2131c16e806901a2552c2748d7f0fb61ed41fd922914362d1c5a8838f1f2501a62f48195098e1e242c2853b0a724ffc92c86e323da318c05780c1002601f413d806898c716aca8797f485bb12448e282dd18c5131e24893ff0f121f042f4911908ca119c2b88c6309ca138c6bf87db28c21ecc3d583c9079a056c8c48577098e47b431384c30ca609648c64c63a06e3d9c7f38f990f661eac3da902d206647648034c6182a606545258511184e12449ff87c10bd259448ee857d0aea4c0c27b8c610b8a37646e18d090f6611dc6e44c61a3ba4c0cb2884c306423c62613c78900324ffc4938e4f225251cc3d987ab0f6a13a40688fe7223e3d9c8169033200e11dc1a083692382309c63182f718c1292e2fa8789003206544f5852b206e3d9c2e992410f661eac3da92432066401c7cc836b1495490e8ee84570afa4c0c73a52419b8e1f04493947323ee13bc2bc5239851a0aea911c7c10512602a4e1d2230f29092eb4a84010816270a0a9c589049650040a9424ba47243540a987c70bea15943c493ff0032092c4f58f99206e1eac3d987b5206640b4803874b0cb21ddc4a38945110a233c9238d6b1fce3524810523982a650049ff92390bea22742be90d50a5627ac4019224a47317d491a879507ee14acbf3857d044a498c05591aca46b0fdc21a52298bb65a12912cecb202a11c48105223841e174406184912f71291617a83011489488618082f5166d48664a18388a42714542858cbaa423100c47b89032412230c31d520d880646ec48188c323dd47c64f9844713d9054e0a989ac896b0e7c25a51ef92e25e744ea438986560e228f6c6ad0d4a189a8c6d18d0025479620196e28f3f0d7c3cf8356a3835ecc300518b87ee488ca4a50918f561ed41ad47a38f361e8c1ad434982ee0d22784c3cb04ae533c19082b49ceb3c246958e7521211eb63fd94d107a21eb4bda40ab8156462a8d9c259057120f6300883d02490dc61b89224a31b468c6f3518b817a50fa8c4c5392c4545f62d6808ea29714ac27c5045a08a452a791c4f10b0907160e297ae9bc30f846f04d178a2a31da121c511206d054e2c481530b22345c66a82430802176c86a820f0bea29f42fe88f721c64334b7e916b046a06740688f230a165a4c38f878daada45dc3c686d32f6d45de35186950d0e5c22791cc4f2a36328a121d0d50486320620085db14fa17a42fe88f711fa240c87188d1118643348b5979d033a319c6408c7b0f22070422f85849a2f16245e08153081e16442ed90d5041e345caad9695284a17f47109735033a034406d88fd0ede1aec4688f232e9a496422f9177189a546c6505177a2ee546c0e08ca8a2ef070462a4f23881e5cd435d8e210ede509406d80d12d2a067492c8a4708ce15c407d94c729624afa68bd0d5081e176cb4a94250bfa3884b9a819d01a223f4481876f0d762344461925908be345cb718c79081e5b8c0e08c7e9a2f176c2fe88fd11a250945288a6b14de0f842858d172fa1090e1fb85ab0a76090c21a80bd032d345e08797c48383111cb36415382a6145437690d51a2d054e79181c102a62de486a9177261e286c5b284031b82240c461979d168d45de86a8a1b16ca44fc8bb8b691b8223dc86f8da10ede142cb7286bb21aa2dd45a3955b2ada4e6cb49869500da111c34284650cfe4a647635177a1aa142c5ba8b4716d22ce417a9693088e407c80a873b1fe144fe20185d921b30f848704f2383822d740a9d0d502a614543768d178bea1c7e3fd958482a7345c89f81530e3e556c647471f8e3e323a0a9d43d0bda43541fb820f0bea0ce48bb841f0512412487380bd044a090c01d85af056a43641ee82d519661fec0a983af1e4545deb988a7d22eb5e7446088d522ab18048a8c50b19c944fe68b943d07ee44fc05e955b044a00ec8a8911d2295454686a83f70bea411486c8cb30ff60e348a6c3af202144fe68b9049227e4124a1e871f229729442ec85fd1206230c61682f52196319289fd0d5208b0f8420185d9208a29ac870c3931cb541161f084030a163704b83890305ea230cbce8a469a2f3354822858921aa0fdc68b80bd2ab608946348c6b149a00bc01e806d2ac5436614483090569345e82290d50b121c7c86c8c6a8e3f17b4364871f2ae2419468b50d98bda31a4526845700da111c76390a180ee4c0c02a823aa0cb0f2caae91a2a09317b420f90e7047a0724a5d50458b1250f48d388fb10a629946628c9902d20e3cbf741c183822c6281ec6d922b540d65bc87df16e940a69f489fca03b0c4c9da500f93fa1f7c4fd4fff94fa1f7c53c4d179a2e50fa38fc6c90e3d007600e89e683830deca1a83c9286e070407c958309964fda40bc5db102e5bf27fdc00f000e065a7f5c1e902493df60f18f7c9fbf19ac1724e67801e11aa258c4470bf6399c258426d87ca09b23eacd430fa93e8e176873e848f44746214245848a091c40441b183623dbe4258004911f0f8c28a809b0d323e8c947859d095e236c461888f1edd3e8e1f188f9120622244618f6f85460eecba34f4582d207ba151c09b0d32) (q (ReplayFast.packedGroup 6 0x1cce0a988bb10b2433c0ae96d9012224dc03492210e6600043c485eb2ada0fcc190900112ba1f6c1e4909092bb1b8c6b48947a3da5242399c8bb10b2541c49b8b6480d301a489187328f5b1114269473380d2000425a82432e6214ee000815307ca14ec3558519036a216445d843105ea23e42888946836b0fcc2fa96d9219e02440ae925f09a64c7c3d6942928da0d7c0da90ec8a770f9429d88f91206216446195070e6610c229dc3e5128a22ec21882f50a76251e2ff85d91739251642c95070a762512034d11d00d110de180970680d3054c1f28001096a01a4b9884371206230c4a34437800212d4034973102a60f9421b89478862233e18082f518b510de03488bb10b2054c2c885f50ff610dcabf8a4528ad10de300851519d501a603488cf000101a621b8068928b17fc2ec8ce4886f054c0008945086e23e24a2c9eb0c0110de42c96d9219e02440ae878928e6249c727956d1ad213a446494e300fa10dca4d48ad915a2c0a478c32b0f2210641cf94ee919f55b43c4892728e603e427486e31ad247b43b491f72db650fa0a9c153154d22b658397771589209e17a91868ffb1ff4413484d88a20304269473b998e31ccaff8aea8aeb323c67795ff160d13be2ec975c84974c7c15c42438fce393a0d7c4910a3213d208ccdf92bfd00062c4824b0002054c08c8519206e1444426411982a613bc5e085910bea054c39d824b000204642ec85d31bb23774a0085e9048614042ff8dd111ee23e43b790e310b215d498c85850b7650844568a90823350040d78309200216445bc8401023229f4b2796d922ea2b5239dc24b02a61cec426c59110991cee000824b0e761464121473b82a6092c467873b0b2233140ca8a651ee2059c0b48aca919f054c277c001280213ba426c19504f63dc239dc0012246054c39d8591287a411239dd4010e760f8442688f922a9213642c802084971624125484b8a16205a0d7cb07126e2d9c0d78b3a8e772b5463d81af185d1cce17a8c4c8e4f541c5b2424b8b22092a277c9fd0bb217f447c885909dd14ee2fa853a849700040a994010bd21eac3da824b0e4e1464399884b0e7627f2425c5d90bfa23dc87190df0c2a2d7428c84032e6a1aec90a80d1284a2c6239dc1950a223d9c81990071f3207941a08a528e67146424885e9033a15f48e284f501a2017436d8729046246b4aa5949b13311c9e125825f0f6a1eac3d987a10002054ca0085e90bea174c42585010e761ccc393860111ee23e487188592d4623c42ba858524b216ec068884d2842233a426cb79284a29f463992f715d515d60ce8575109923c64fe920d13cd213642695eb119f2a445ae88ad9436541c89f8b40909b2de46408cd4909706544428511109a212a442c19504f627f47b3920d0a062782426c57d0a223d9c8199007244e3e6229dc50b06cd092e3d987a102a6065400085e90a761aac28c824b238a494c07f80f90e522134a1f95810025213606092e8849717a42be846508ce08f411d83c901f246249fb824b002514ee0a985f50002097c2f485d30e3e213439d8733110a08f411d8585077e0f2c07f80f90a760aec69e82b6910b08442f485790932137ca1f90e7077e0f2c6d682ba909b269c425d021205a1e5c237845720291e5e810902d08de11dc80a80331d951c7e10885e90afa15c4791823a8d3b438c86f86159b2a1a749f34573a1621bbc85b42dd8bea0b72000c589000113be4c289f3098f57fc4ea44c389d615da1cac9812bfe274216ec9eb2b0900062c8800084df09bc16e846f1c1d0b76811847d1d9109be809901708ee3b1a12cd1bd098d092e8f680c109ca13cc269946108a6189a0dac4bd0066521c81b41098426570a028c88504dd00060008153032a17d416e825906c600040a981950bea17a42b280690f22124400c87fb1ee2144481b8601049623dc7d28149021240ac0288d6b119a212c45981b52842185212cc00102a606542fa825905bb09ec3fd8f7084b3097c0008153032a17d42f4856500d212443fd8511206e3dc46ec824b1f4a0424815825920961e942b9903f0b8a11bc25e901e84b301446b588cd109639748a641099bb2124412f857709ca130c7a38f3102125472125cdd904be15f42bc902b097a407c238951c80d317d44f5871e809b2f3c5d28aa102de2802000c15300d21e5c00c841d287a17a4a82916f2c320d8c3e381950aca18544a288cf0f661eac3da800105ba09ec4cc824b033a35acb4c83831eca0964198846709e6131a000c06922de054c3da87ab0f661e5c00c85650f8e0d8c30a8945119e251c456884d0bd25414371841d287a58640ca804d2d320e141c18331000247b412c839509e613a402f8585235a16ac92f4395832a17a42b284c70082119c02c91c506423c6426083951eca35ac7a943959c2a23c472e8f3d021e3aba000c5f513d614ac7b38f992066401c0f283411cba00041ca8049284901368b787b50f561ecc3cb80190aca1f1c1b18615128a233c49e91330bd2541437187c10afa15d40e981cb009a13bc8f682592606004c26380af09d2134c98f85111c2a40cc6818eca89df0cccb1142598dc635a48f6845304b2194a026c5f513d614ac2e98dc7205a40842e2865909de118c0268f42898f4634057801280d31f1c0a981950aca1e249ff801900d209ec7b887b30f56) (ReplayFast.packedGroup 6 0xfd40c4822499f30bcc38b48379a7220dc41d88b511fa12bc2ce85fa98c734e441d88fd0bf52f9e01d8c24962b2c5462282ff17c12c5617c82f11811288687383cb22fa4b224ddc30113760bec5f34281a2320a0436984f8921f5c9410f47d18fa200ec4cf807d145e3b0c477c06d1359098e7ec826320051f4601d8318849f0a241274333802a0cccb9d4719ae3226644ea89f312e2391c4ee46ebaf0a272a1b8c6bd2e6909e613c85e91a92541433b94cd06e102ae96280ab04f919ce35e8df28ba7143cbc2403b807626b2261c50f245112f64fd90291331121e3ca80c30ce50e667be8fb086ef1a3c335871b0dd5093e139824f1a020f721b8c5eb0fa21612199c6971b65093e1998275073109061398d88839351dc15a4111a5265652055c67724b1014e2f4823d039246f201dc00102224d8c000811107de00ec9b782788077000401d85f50b2204443db807f00a6605434082ed062617a4280852b0e3e2f6430080ab11fa20ec46888130e321aec0368d47090e034422f955280a71644000811100761edc03f807d06261e943d798150aca1c7c288908f1e1a415485e88ef217500ee2c88001022200ec120831300fe1e9c3d883a910921bb42c4981506ee28bc12785190bea174c03e81950aca2c54550806d042234147518eab1d523a6c98c865909fe3a7c48780532ec1093e0008241062617d42c881110076162403e87450e8e1b4c34b86ab0d4600542e996ab0a221f0c2618e748483044400083ef26de0004c0a871f0bea33e42958001302a0444631859100fe01f413c851105da18045ec88fd1076093c12080d11442048a127c591000204441f78c63302a10f41fd824e8483097c24885e904221054120857d0af212f41b84cf98002605408885110e3e40da631c59100020ea42c481110076605438f8195009a3dc25e4cc6319d51c7e5ec87df17b9044600087b522160442127c511049e5b1467c467183ce3a62088c0010fea1ed43d9871f0b2201f4c0a87dd17921444088867101a2340a338c5e90b1260543389553236a116c13746718b2215f46a48cf882230004c0a87dd0fea1c7c2c8807d1792002406081110a0219c267cd21f145e093c40b8797ae9a2e3a38fccf901f21c7c2488001082a17b410887dd04be1ecc2c8807d047a4ab42bc857d0a221e5c92984bd04dd1e5e27487968e3f1f7400087f513d616242fa803b0ba614ac12f87b30f4233e407c92ad0e3e1e5a67ccd8f00012f265e48cf89b5b186c95b4d3d8c3e188c3444d038a22093c40b96e12451288603680ab8156288267cc24f102e2e6a640d0670b7a42b437d90b28b7b1bd438390ae8077000401d83130fea4ddc01d80010fea0c4c2de807e84f344649f7939f04f24954a954b15ae52269c2fd88f721c62c64431916b171d19c65cd8863163116f62c4800100761fd4189938300fa54a42f488490e2a083c1f78b150512104c36d85bd19f25d9ca52810122824454338861b0b0a11548928ee507b92c56000803b06261fd49c18849302a1c541c58a2f0a225ca42fd806d11ee23ec871885303e207cc58a96fd03422e3a58acb1502d22c3201dd0d500752c2e9d1917a807700ec00098150b222c2a631c7df19dd2c2e7ff85f50a5627ac03e82dd80da3b2a101c64b0576080c357424f9636093c585403ba1aa0b7401d85890bea16443d9852b13d6462c03e96b48ce70ad432586728077435401d464b8576192c15a403b85ba435401d4755a3e61bac8f692388077000401d87b52215074e13981d3243d16f62de875507b9318600997eb011d00ee5cd85110002605401d8817185f2de4127d78516e902aebc28a30807700041f785ed082a4a7c11e955d01560724bbe824f007630bc1449780985f0004c0a8bc9185e2e6a5e4c5150a162f22617cbd92f0a2f72613c3e915d1251647c85fa800325140008ba58bea1a4a529c1530f19292e3698a4582a645da4a2d401000225144f387e513f527064e087e52eb1251600087dd128a2704727851100021f7488d8a449383270466a4a45988e2d74431d6fd0bb6218a4e0c7df19a1251600087dd0fca1f8c4e0894500021f8c3f28cfb2ada0fcc00087e50fba446c1748d7f18b62dd42888d693006024478449c1938200043f187e50fba33ec8b7911b05d232cc1fd8c5b19162dd417a96fd07c258ca4e0c0010fc61f943ee89459c9e33ea399cc452dfa2d6a393cc93088e3242000c00117811b1e35d964684d35bf462342198e8a1d0c34286a2838b0cac3c88419073e0714985835b2bde45ca000c001135906d61fe83ff1381054e22a864d292901a66ee8dd91a2100062c481b500d2054c000956d04d24e6c18482190daa1b1ca3086270d0a5872363c9370d8e23e442c87268d8f24dc5b28dc116f109a60da85f500d2054c49b83e5000209a49ff87fb1bb2546c29d843106022dd229dc40307fa2d4a134d3ff1182235449b83e50a7617641348b748a771a6c5bb41b580d2054c49b83e500021ccc10c81b5104e2cec201853a836b00040a987331176216436386ab0002054c10c851903691b1e46088d51176251410cd56d07ca0fcc3c487e705d256f436383c907960fec365862704ae1da4a6794eb06be02441c5815d04311cce0348153126e0f94399882716711cce0a9893700d222e486f873316722dd44aed81d16f1)))) (q (q (ReplayFast.packedGroup 6 0x380e0008059302a317c02c87970bb617fc47b840f000200c61d18030985f10441d1961b07824d1202cc0591c060004c0a8e31185d016670180590002605430088f721c6419cbc28cb32a5a29e27eccfd91439380e00087f51c05016600098150f2250f48568c2f00b200043c883a308225b0c0ce80ab87060f0421e405980021e44a1e90ad302a30bc00083a308165b0c914819d243e1ecc2c48d4901a202ac003805908ae09ba856c3a308221fd418b8e290c6a10ec1e08383033a5b0c82247978f2e291a833ca7d20ab5d3465a4a0d95c25d34506403180623524022504b948e4bdc61646778cee5332822ca1b20672d1c97b8a90a0531a64596501594be3dc27f3d74d19650496036809b05e204927ecca9325ee2d227d8cae1269630027becb2f26962a4a022d0df21c617a4a1095eb24ae16ec0224f6f82423db6068959a9ebb2cac9a58a8e9e935fa44c3809f137d2cee61e974d16753d0e284850b12dd3c261768140800300045e54e618a1e338272ec1e52561121e1fb848693df45444f74c618a22467258ad1a318c113be3f184ee85470bfc151463b880618ea4ddc7e52dd9231e3f088c686f3002c1bc44cb8302132a000c49b000116f658a810713750d4e38685bc86930d4c1a4481f8422207a70dc7c326ad00de2e48036956310245584e0f8fc645920cdc9c10335309e1f08c268a77100429d4d9780762f4a48fc3ed123d07fe02a81fe9b230c148cf4d718832386a0e4d10b0512104c182973b07de07226afc4011abd07d60fa8d909563069cbf94aa18802365a52fc1e1154129261f995669423177c73046c38cbe1b0a501c3ff0806100459d480987fe100c4e647d191ee240c1a6973c8f1b0e4465044ab87ca2bca241c3e51cb509e62ed81cf91f217f2000c503000105365ae8095ae9a3262000c001029a02543f187e518be500462d414d8002073c04a81dd07fe1f943ee814d04f250048b7891d196509e6a008b74829b500453c409580022e940e7800114ca2d743ee82e907f645bc48e8c98802f4d2c6064001839e159413c8017029a02545238b390bb610042ff890311865e7462f8c2d189a1624277876f260a1aec20085db0bfe23dc87182332d0e06748b58903118623f446880d118763154195839f26160f2c0008be907c6514c0f384ab24b100063b786bb01a2000405b954324b24eac2338ab0812b025459c85db080217fc47b88f91206438c42c88c30466037c56240959492284420085db1486280c27785ff2d0e23dc47c890321c621644618233219e5b6468781490092397400f80951edd05366238017802e073c0a685d92f0a17fc47b8b19069a120c5ec44ab88be5f12241c5d90bfe240c4618dc71716000418a85211fe912061f988591a1e55fc867838b072205745a893a90ed62da20a6c27917b9037e1f290cf03ca514a00bc1cf04f2426400b85650bfe23dc47c88fd21c622d446880df0f7610348af8e170d761b043b787d1041648a440b95eb22d603440ce819f029a279c92c852108be4ebc244883f197a1d343be893d116614c448a8447090235c4255414d84f23c2206fc27919a9005e13c81cf002e0ffc50d85db2d0e17fc06888f71206438c46182331b8e067453e8a3f2f0a0d3453c81711cf62944505858923161e3200bc279039e426452f8a67142a1eec206978522be385c10585ff2452205c53186bb0d7e1b0447b88f911fa034406f80dd12d2148487188b511a213e49d7823308be122441f814d0e9a16245308447095612b42418481002e18ac404427984f2383c51785db0bfe240c46184012f3a23dc8719153046606745da8e1917513a6e19283829c1f073c58c427984f2311a682c19d1c3109e60e78d0516ba102c2ed85ff11ee438c1198279197933e66688cf9181509e60ce85db0bfe23e446f8a650b1238648b78c71198a05a422385470a5a1ed413c921e9a0b1f44525c5db0bfe23dc8718a65148b45ac64c47d196ba073e0e78ba50fba393a163cc4d13962fa417d888f04a6316ca4e8c5e839f1f440e780f31cbe0b1cb2f97311876317c52383910bb217fc48188c31a1e383c6818ac4858f292cb2f8a45039e0ffc0798e5f1a0a14847a18d03239a0b1c74d4f43ad2e0b1c6128f3d99ca5f5c5834a459496597c0e78d050b1214841ff80f31cbe291474d9305058e1aec1f083e524de4c845694e9bb022323a682ca4b2cbe073c1ff80f31cbe341467d8cb30bb20e442ff890311865b8c6878c8b1a062c0a682c2f72f0a32d4ba190ca9497597c68281ce948b1484079956d149613e42328a44949755b45254d0581e6397c53e8a5d0bb25e142ff8a791206148446182c71bc20f945288d0314150a06ba18430839f311c0e7803b1a0a33542ec85ff11fa20ec5328cbd13ce3a6c60541cf81e6397cb2f8f090a4238d4be68f4307f6073c66a828122be0b2c7f34f23997a33545748cc5181617646cd4f0999aa5e146684ee582ce5d7a754c2ef14790b1e98297070d760b1c16484f922323d2242fc28510bd3a6e178809b1a7138569a5935d17dd383ebce8c2c9b93323c25a8cb49b8f0ffc17795c09b37027c6cd4db382ce31aa67cc69919f136261f191809a8f4eb4ab54d05acbe1f42681c5ed0d92340c05880a50cde50fc11d4d038bda1b24681867d287e19bc510485f87d60824193885e9a07) (q (ReplayFast.packedGroup 6 0x17f48bb87910c6d46764818b5d118614ec8ce842f07ca2a428cec39116a145f642c935d2db20244b9d951b168d45de2ed88f711f2240c8718859118645ac64c90cd01be2b7a31bc41911ee23e448190e3225a21644618cd508024334bce819d01be18dc56a4ffb88025e74556927315a1391e9dd8141028612647fd4e459c06000200bc01715d5380e18780f50db614840a181412836391202cc00108260c2c02c91170f6a3a0a02cce0300b2391a85ecb070fbe2c0a6cdc1671b35391ec0a871e80b3016454880590002380c104841306161f74689981516f22d1c3dd83e926ba215c85e8b5108120c9c45782832805016602c981517b9294e2ed8e4680b3103c02c858914a50166701840f00b1459647b88f921c621648b5935d18c945569ae934b17e9380ec0a80010616380c8aa8b790616455454885d916ea45f4947887511f258ac5a35155b02a455458385db19f621dc9478c2511f221d442c935d191d4556209917722ca0f448aa5187aba6445402251558bb62c0c94788f721c645548b58adea2ef176c209918721c654348b583d1051245548bb51878bb6215c47b935d26964a3c64588751841380ec0a8001230e2a447018d1d168e462ea17935ca30f00048c3918aa31b14849f6518ba17a4626ba68adea30f176c3fa8d1d302a0c2c8c382890bfa42b647c96ad2159461e2099402a30323dc871916b19653ec647b88f921c621648b58fb0a2fb2dd443b8b2ca2ef2ffc43b8cb2a2eb4d749a58b1ea2cb176ca868130a2ab0e8c9a2514da6ba4d2c5fb514191ee23e4871885922d64d74633511f88265dca85ec30b0826503442250ad91ee23e4871885922d64d745fb8c2f17d936461cd8d90839302440e44ffb805a033245bc699111b142445b888d27813d2e0848012916f235445b93cc8063317c3ef8c5a80032e6c000981500613a6e34c8b02806300c45ee4d9b8342539a0a9c63507964ed40a94c29a696027cad348d3a56a2c6a33dc1a1148512c628197da824b2164b744031979600c409287c70e3d0d9eb6b819485372664a9689dc824b0a6c01d812500621f7400084b10752573c5c58367135912c614d80310a0617a401d8001024a1f74258959b256a573c06882ed171610342ec85fb11ee22448e187c90f4e0062258c503007610342ec87bb17160a141b3899912e227541058dab07ce17ec0ce81a111ee277445784110f220e8c74d4367a2e22c6214dc12500020c5c9da83f100621f7431a83cb02a6472403f8415082214842c4867b01220d9c14d8a3e86cf17641b3829b8a0617647fa8fdb053612c45e7467baefa05147fd921a86cf2cb45fa8bff1c8e305a0a9c3f1016e5d149c6977c824b176400081531c6200ec2c48503024a282c51f97512695049628185d90bf623e447e885910760d9c55b812513090d9e9a589bd11a6305a0a9c5d9006200041b38a0b143619ec18b85210b12054c51f8945a696086642c85031289054e53785d90fba054c10c8a508cf700ec4b89171147d0d9e0008031081a1f7402c858914a619ec1b38a911332234c5b4467b88221e441d1936f07820fb41c083830cf65332529c5d9062e294c5488b2d16d2140c6cd4a538bb2294c28185fb1b5623e40d0885915be4d2c5ff4a5388221e441d1884507820e0c0ce8a438a0636aa1b3c40d0a06218c6d581a113b901662ec87dd0aca365c18888490a4216240a9805915222d1c5b482198a0639e202cc50300b1054eab6815304321b4c8bb40598bb236ac2fd819d034223dc56f90e31c86365463280d114a5010e20687bb268d00c60188c4d006229ac0188001148630a401880012b1633942ec80010fea010c2f48059006217d42fe88fd107627b47a5959b256a0d9c06882ed2b553d2e018805913da5c6c5b240438002016401d803113da303c57987f50076032c0214d8f8bfa23acb74405980623134000981500b200c4672405980b230a2627c8d51867143c3004c298062174c6704a43b02a339202cc0310002562c7188c291486313c02c8b3498530004ac5803119ca0004718803116ca00043fa8521062e20de20685d92cfe5cd42fe80d10d7623dc7a584f9185e446202cc0592e9a30ca02cc7f5062e10446178e290c6a215c614935d157900c628180311b1e42b402c809b148e316c17f8699106d01666c78059139542b66c7805900762fa26c7c03100b2000485e911f1b1e60545f34d8f81360bc440b8601285603446c788fd107642b288fd0bd302a27f285ec03b0bb25e144fd881716ea17b46108f6f8bfe23f441d82f101363dba018c031173542ee5408f308e7346c4112403180021fd4c0a80590076180447c88fd10b220ec01884150bda42ec88f91412b364ad4068823d206e0bb439c90bd024545068928c24a23f17b420a860111fa20ec47c88590fea176488f959b256a034411e903705da1ce4bf290bd8afa42f288fd1250b12447a892d0a305e2026c69c8a0aa23f00ec51f8a950132086c60b50bb8bda10543fa90bb256a573c11e90371c4e1edc2be8ed7217b40fc23b902aa17700ec857c9bd0c0223e442c90668063180447e883b00b200ec0188817215a2cb2018c0590002605430088f721c65c644b889fd081a26648b5803113b942b6178809b1a72286a833d34b13092a0604d8a809c0717645bc40599c06000402c8e311671) (ReplayFast.packedGroup 6 0x437c66a923b2cc232625afcb5f161f332c55dcf4516b91df600083170fea0fc488b92b5108a0fec0ec8fa50efa5f3c41bc1a7161d1df63fa831707e2445c95a83fb108a01fc5d197350f6e1aec7234017800220dc00b874d15d1005e3a680171996343c8834017a2461df4665910711ee23e487188592d7e5a9400b477d9996441c47b88f90efa393c8968cd4906f000461488371c622bac5728abb2e7e1dd4b308ad6906f20dc5b34ffb9e8a48ec5424b6795d62b947a28a86906f20dc5b38a911e8b103cbe748378fea0c5c5468b011582148441b4c29800230a47a28cf5220e23e442c8cd50fea37ec71f914c9e8b000461496611e8a441c47b88f921be216491d935d269632643fa8dfb1c7e2fb27a2c00118523cee7188cca9e570c5c4114b5f96be31245258ccc98535c746148f2b19ea2cec5258b789e5733d488388f91c9e3c8e5258c5e985330a488388f711f2438c86f96a524762d44727c85916ba0c5c3fa88491c5245d2614cc291c9d39769a58c1a9a7334e45b74e4f96de17f469cc8f721c630be8b58cae985317f447b88f910b24d2c66583170fea21246178b2897cf38c46664ba399625d345b84b67958e2a4c525c40b2f9d27aea8d83db233d262e1c889ba927b0e4c5d14885880610045b341d38f22106410783f5073e35c4195956d1e5e074c373862703961decadc95d100260d6443dc28f069121b61f285db080217f472d8e5d2d291df68bb919c8e9b1fd41868413280621ec522427990b209e2000c00117951c663ee8e4f033507060e08c248d8f0e3c7a246b785f6223a24bc69905fa125a347c09b1d363caa02ccf3b01322ada000c001223a0162298c97926ba26ca24bc3e32cc60eec614448983d6299a02cc059145d037e1c59601146d016658c80df0fba000488d8059174a037a0e0c7e31815016602c871f01bd067e4368c2480b3016406f87dd00020c340cf803b12261f74b2b85db17162ed4553877f22d5067e06f8059003a037c02c900f0002104c06f87dd00b20c3468996570b121c6206fc0df27fe000206fc0df00b2067c0e085090a16265a0e0c19f01be2de402c89990bb217fc47e883b16ea122404d81c08913016401d8b2c8537100cba3419f81be01644f580df00b2067c4fe85db0bfe23f4409883b11f222d42fa8be701360a6c67d419f81be01640cf849683830bfc69c419f8bb617fc47b90e31b2a437c9f392570cbe1aec06895eb033e17d43dd916b11fa23441058565008a58e422f8489110e1d343be893d038214c224bc5f500b2037c295803b0c3a5dfc817429b8d320bfc25781210e2e122436340df9632176c2fe85db01be016401d800111ee240c87188c322d6125c14d850b0d1e292c29d97a917fd1a3e3478c2530323352347c7912bd60674797918117810a6e87189fd081e279cb37863b08620e2c17696010535125e2ed88f721c645ac18687f507e2586c86f90e3230e32d2101c4192335037e02c80df04065a0c3004481a1763cc44ba809f1315080e06f805900763fea06fc5db0bfa000402c803b0406176c47b90e322d6240c46188f910b2437c24092572bd6037c3b7819d0a02142c4ee8f2f0b122212240cf4913fa3354bdd8b0681bf176c871916b0076103caf584812d2e037ca29843107160bb4b0089dd05f62aba240c03b0b123c8a101c5db11ee438c8b5830d1a3a1fd4856807f07462b7a02cc00104061f74a03820300b217d40cd82030902000452287dd0d1e0c3c2f486db0a424eec3a28743092e1a1c35b4a458db62912722cb5107225b3cafe4a45861e03d48c6420384062c62347c30f0832083c1fb8289016e440c3258dd70d461b54a7a459d81ce03b400942038bb617f4722859d0bb6120400088f71206438c461916b1966142452292732d0e2ffc1fb80b7060e440c144864b01a21abc34782e50bd244541014a459c8a01642ed88f721c62912722c5db0bfa3914200859d0bb6120400088f71206438c46190cd046a5e740ce80d1054e1e447978b7d2e8e2e9a8c0c4012f3a2ea2153c419041e0fdc14480b7060e0a9cbd04e4580b22f022cec059000239142ce4e478a421d12722ce450bb617f481e85db11ee438c8b58cb511ee437c9f386bb0bb61004871823501a20c3c8c64e458bb61e4472285fc849f05dc1274e45880223dc48190e311864334bce819d1e5e2ea22cec5db0bfa176c47b90e322d6326481e8cd511ee437c187960127ce1aec29087b50f6e1d12240c48100b2167231bcb5d0fc62de22cec0011c8a1f74a0389c08903016400084810c6e391c7fd93ff0bfa16742ec8a928b3b17f42ce85d9165e2ddc7be809f0d3214249a94e47800212048c0830f0baa03d42908e46a303000402c84810c6e17f47fdc8f910b2380e548934b161118de2ed8e0323ba17f420085db11ee23e448190e310b2230c8b590cd2f3a067406f8ffb0c6e46049398aae8c6f1e4431b92f8a3bb176c8ecc5fd235b2ba4687c8f910b24d2c605463787160e7ca2983e3155912060008e450c6e12049ff8d0ea2fb17649474d0f96f217649478b74890300049ff8637235a45f448188c30a765e745bc8a911206230c47c84811a1e0e4459e517da35a18dc7228001060e016448188c311f217d43fd8b7922fa37748f2919f150546b631b805916b9467e1cf8a488c6f016400093ff0bb6))) (q (ReplayFast.packedGroup 6 0x370448188c311ee224428584ef0ede100c41382f5076a10cc1c58b190656550c1fa841b0aae45140e381cd04ca468c166945101a2170458a4737802e089c6e088f910b2541c5534227935a005c1708dd10eea2ed400b873705c21d7c8dd890311863d1420188ad1b8e57041768b9b044e2c62456c73705c23d14b308b2c8ebf46ec47c885917164d2c5534737802e000439b88ad0ebe2f4c6e889938eea27723afc75f1326230446a91ba9327100c6578cf12e9a432c28497852e6a2dbc1768c590d765e9a456c9ad0e560cac00b873707e600045e98f451ba246ec3b788f911be22b405b818d073e550c4c9835906ae1d640ae9417179d264e1f98177163251444abcda90aad22b68dd89031186100c45682ed1e7e10c2456c4032e6a1aec7a288ad237623dc86f981d17b11cde395801700022f4c39b875f8ebe374239bc9ad17a63d1418a84032e6a1aec39b88ad96325e9c5cd473788065cd435d8dd10ede0b041cf8b190a42106c079959522891cae00b872b1b82240c46191e517511cae00b91bb1206230c20191ef002e000439591bb1206230c8f28dd10eea3d145a3966118c91cae28185d90bfe240c46191e51909195e0338cd08c63106c68c40179782005c5ee4247834e068c5a941c9882a288a00bc0170392091a240c8f721be48ec4ee41c9800212040e488ad223a2f4c31886568dd703e4ae346578a16195c04d86eb18b60bfcac7942a8dd7142c2ec86ea8caf3084bc28be88c63142c37683f10fea18f495a95cf206e47243db872b0e6e1e9c7f0903f208e410c00c86310cae1a2c3b88907289922b60008bd31e8a2c62411d6d72ef616de8ed8063236e57320e4c1c9223a072424087151736019c5ec41c980022f4c2ec85fd11ee437c91d8f4503922d4418283f12e9d07260008bd3090207247a28b3900022f4c7a2806716e9072600081c917a512060008bd30bb217f447b90df24760fc4240850913f61fd49b789dc890300045e98f45133212044fd9785223a272a240c5d90bfa23dc86f923b13ba0fc49e84247802e091c2ec85fd11f21204285898510b24d2c4de4481802e0b842ec85fd11ee437c91d8247019642bc2408adf0b6e18743478ab68dd717c47b745b7848e16dc18688228b6f42bc56285d90bfa23f441d88f910b2449455b44818bb217f447b90df247623e442c809922aa55dca16821b02ba2ffc4208c16848f091c24085090a1627ea240c2e10bb217e447b90df2476091c24086eb13ba2b7c43a85b68dd732ccbc28c3a89030fbc24083052e9d120612384810bb217e447b90df115a17642fc88f910b20264abb82c504360574375884119d65e1462a46eba096019c64544818bb21bac6c8848113091bae37589fa8b6f0b1463244819c862752123c31307de091c20a937a85c300045e942478bb200042fa8bd31e8a17f447c8859048e032c4c984810a162a0479487f50a55091e0008bd30bb217f447b90df24763d145a8800117a607247a28b750a125e1459c83a3221507261f785d90bfa23dc86f923b1e8a0c4c4228b50802f072400b8cd51c620004123905516f1091e1f88c2919ea3c8c5bc40178392005c00085d905c22c1458089570a12091c2fc88f721be607491d85b6848f091c284905092af32cc664923b0eea25240d3895718de204498790fb19852c062ec8b010a122c3c7a285f91696556447b4b0f96b25ce464a4b0585c20004b308b0e96032d6c7a28cc885c3072400b8e3105c1089e078822685c3176400082e116024a3c47b90e321be2c147a2923b16a12c160008b6f0bb230ba580ccb3081233c4506c7751c410b861f8800105c230a42849785141a3d1459c4a0d8a125e1462c42e1800233c47a28b7483930724170887f9c623352170c2e10392005c71885d70bfa23dc86f923b2cc2325cc0e85b7a23a30c2170c1c900022f9c0e48211002e00042ec887f19922b9428488770bfe5e1460388f918860c1c42c841f01e234c4be5828926ba16dc1708bdf18d921fe71881c9802e000443f8b0119aa5c745828b790bfa23e442c97cf149628347d8914107622cec0e4821e960b5c742fe88f910b22c145bb8f7d0a120c4486e8fd8960b17f447c885914962c14583887726ba323c62f8d9118492c1662e8b0506164d7486e8c8c96035c746798ccd16022dc4947887711ee23e460e90e310b20c448b5935d19624374643487f80025c7400b887f1e8a2d747a285fd11ee23e486f885924762d9c7fd8b4f10ee4d74284978516422cf443a8b3096cf17f447c88591e8a2d9c2849785174530a6185974e96cf2a3c7ae935d062243745a2487fae3a21fc5b38cc916b221dc284928f2f0a301c47b8c4321c644b48b58c9490ff5c7443f8be516da34e49474be5995e06846b2850919e121feb8e8b6f17ca0c2c678928f10fe23da5f2cc29062233c4284928f2f0a23e456096ad17c930a686e8cf10a124a3cbc288f9158258ac6154ba38bf223dc86f923b1e8a2d4459c830b21ba40ca113c41b21ce08e42d4822696bf1d64a0b4a8d8da61d12441c0f122765f2a3bece311519005e00080170efa0c3c441943b16be17f447b90df174603c469897cb0b52089c64c923b19a9089e32e80a3038e478c47a813b005e089a5d1c88319aa220c55d4b5f9996220e18788828efb005c000877d28762d7c66585fd11ee) (q (ReplayFast.packedGroup 6 0x568c25741538002005c0a982bd17491c5628185fa858f0fcc108841b073e0cac9d495ef06b253b4a758349280a255a15ec7dd1c7e1c54424841517a6288c15e8aa9058e19ee28589fc857b19ec285898513aa27742048775034e0af233dcaa7058f175c7218ba882a7000400b82c717a6245c3ee884902a619ec363cb79196a27f40d184070a1636aa33dc67b16310b1e0008017058e1b1c48bc6370cf63352363c8490d8e2de465a81a3080e290a363c0170fba0c4c424911f0cf62ce45a88a91081a1dd40d382bd26ee2d1a33dc1a3081e290a250c86b12b206ca163cccb19ea2dbc424840f0cf632ba0a9c31302a501668b596cb1ca1005e00084a1002e0164081d23d0f42446a02cc017122e016408180010d8e2f4cb2f910711ee22442eb84250b6e10cc86583931242142416383ff114e0ed44a08dc717fd25063c594730d7644dc6e9960b1b89248662d8dc71841245e000801700b2040c3638921220e23dc87197171c8a517c48b492199e2306c9398b6e8d8f52743f394d928ca0fec25086c72f9e245e59687939b8e2ce2363cc1b1b8e3162081c0010206128646088d5076f441c5e941038002005c02c81030d8e5274117965f224e2f4c1db84a1095a272c4c58c3a89435274b2f8bd3076e22241dcd0cb17690ede117965f224e175c48b86310f161e4ca3986bb185a31fc64589d5111214bc28488a7226e0ee41db92cb0942318a48bc3932f3a0ffc25689bb1395222617b82f513f51e4e3c58e191b8a19dca3946c780b200043634739a1962d42363cbd30bae17f447b90e32e2e2c62347c50905fa5db22ded0e312822dba2dbc5bd136114c659b82fd16390a9e284891710ed040e0818059002e0004b4b82a715fe175c2fe88f71206438c46197171522548c56f953b0f161f9ca3986e9158a0ffc6e3916705ee2ad2153c10300b25a5c00b8001054e175c88388f912062164461934b2a4614c4a4e85b717d2517c5ff45b787fe459c17b8b888a630a9c88388f910b24d2c4368b2c854f5a5c1538c5928be14c445d9523195d14c642c8e5c854f5f5c60d410380b2005c000810317a6175c2fe88f721c65c5c1538b9b224e2c62256cb75224e316a153c5d717b2142479f88a68207040c2eb85fd11ee240c87188c32e2e5274a928a91083a0f94a918b508207527408142a38a4222620a6c211008e0e7c3c994bc823f1f9c36c94e129ed040e5b7886d15fd016600b80010bea0534083850b0546047c02c8bd30bae17ec47b88fd11ca204ca4e82a702061ba4900923d033a1dbc2b7845f22950a9e2858c470e7233e202cc11f002e0a8c0a680010fd6041c0fb80cb0a1617d45e985d7293a1874153852b00b10a9e285942d0d1d047e08f8bc081fb069c07e411f802e0a8c0fb8017029a041c6cb850b0bae17ec47e883b11f222d442c88f711ca0a8c2f984230fd6583c465876f0f4a2a9c04c95772ffe047c2b685a3095e12b434b84452e122ea2151c14d05462c0417042a3854e142c0838017000217d45e989d90c3a1fac1518b75205214ac85b42a38a16175c2fd88f9111223dc871945b2f9e0eec1d893cf18b60a8c5f442a787de248400b414d802e1b1c58786c70a620a9c00b800116760fd40a6832b073e38642db8dc49677332c2eb91d8959f069c0d1898e93b3562c00b46c78d8e14c600b853113b22b3c587d65f13cd2b3e567853113b22c0600b8b5328be0532567c5311676276600b898d87e2248620b85ef0fd61e5eb0787a7087914c615380010f2e27dc2eb85fd11f2216483385308f2f005cb2f8796922f1a649b44797854e00043cb8ccb0bae17f447c88591c2a2ba23cbc2a70002005cac587970bae17f447c88591602292c8aa93cf158922b663e8acf02d22bda3cbcb6f19e2176c94788f910b2455457f42a7854e1b1c5e047398d7639da363c91f002d0a9e153801700021e5c45683f7122e175c2fe88fb10a61ce44ec89d1034e5d34363899113c6108c2f9976a8e731ce49d88b52922f22b44fb8c950e722d6420389168e7302dc1fb91f72cd239fc39c4917992a19ec5ac48ad961e332a3cbc7971242005a3cbc2a7002e00043cb88ad122e07dc2eb85fd11ee438c4c68a4b1311245e20b8311122d1e5e0008017054e22b43cb85d70bfa23e442c89d526ba25da3cbc001002e22b46b787971c622c02582d35d16052c062eb85fd11f22164582850920891e5e5258796915b27dc6b78be51c622dba153c017054e2c046c889e70f820c1c8cf47938f820fcca28828b083a0cac10894ed04ae09543c995c728e64864697475f94962d72153c01716021d7c4568b3b0bae17f447b90e313ce0a9c06880f126da2d7259dc001199522b61fb830511592c3e2eb85fd11f2216459d4b01802e000459e8b0113ce597c00b4b0196a62c04665475f8ebe175c2fe88f910b22cf459d475f802e0004587875e96a72d745258c46967b583400b4b01960227da59dcc7126ba2ba2587cf3b13ed2c16547935d16891d7e4fb875f160a17542ed961116b12c162ff928f0a022c0444c8cc88ebf23e442c875f16030fbc18888ad8fd6586a3afcae526ba31b239bca032f391cae6008dc7187917061f18c24844f0f8c1f08bf6802f2f7400080170e56089c39b85c10a1633f45c545c18a162f4c2778775176a2f4c2858a110b82083ca8d8b9a8b83) (ReplayFast.packedGroup 6 0x5e9420f8882883b1074b1749b180e2004a4c5c32b2bc919de20e9145261619dc3ed428b85164eaa4b6cd511aae1f246aa4329865200124b1c7f30951255e3f9858d0c1a2506be680f32fce49bc93e9262927311ac8d5492192423aa4531492185ee0bcc51c49178d0e1b52489c7e727a522d652e877514e922068988a2489431284a23481187e622023f7c6870d521d1a1a6c40310ae21641a694fa8f2f511c52e478d87ea4ecc0bd91e304551c561ff838d064e353c215444d85de0e34193844c8d730bbc086467b85fa0c044b1464f8a3e03cc0a04633940e29840b78a4c8bef421479c84a5211d168e3f885e519ee1f0410785cb0c6648ac26e9418898b131453e456f9436139e53e8a75098b540452e437387e20dca257c78d1979127e1c783b38e2a4d72146c1a703462d3211cc239159a05a4576423982ca059c63a414d8fce08e2023c39f065608440a68047051a53ac3b2962883df1fbc18686d903dd0ec62048a0c86e71f749b7408d981e428c4f640239796005e00b80231cd2005c3ee83731c02023215ec391085502361b982bd002e008c3ee80010bea0ec428585f71272127c0468b2d13320ecc8e8911b282a09843b78b3916a2117c21581a7098a15ba046c001002e1f740118373057a0ec449c849f0bee1404b8b81a310ce2044a6c86d723a217bc1df876f0ade117c13084f509f246ac04694a2893f2dbc60d911b282a3164657839122a6439421543b187622f4a215c3e307fe10aa1d9c39307222d1c11c8b5086e7008c0ee8016857b005c01187dd0002077470081dd0fba0dcc1d9849f057a2a4224fc5030bae28442fd8e5316590ece49c83b194222c621b9cb6f15fe100428185db0bea390c6d58c85034208e465742bd8802250202cc4a5093e139a011c0170046016487e421990ae1ae442d40238432016400b802303ee1c7a011c219082a005c3ee80010c9e384c3b7867b0a1212bc5e985d70bf623dc47c88e5116a54ec7188023130a2b7c55b809b034e1a6415e40238bae17ec47e883b11f2216447b889f269645544de8bff1a26008cabb8099034e0bb41d883b306e512be28487dd1c261dbc71f8bd30bae17ec47b88f911fa227c4728859116a20eca9d89ad176a069c2b68aa70b463584abb8099095e0ec41d9870b06e73fac1b9464f8432016400b87dd0002193c2eb87970cf61f7c5838e431bf6323a3cbc50b1c62403a33dc05917b1086610c867b002e1f74000879719962d740d189130a1236ac205911b188d244e02c867b043233443cbc3f1082e005c3ee85ef0f2d23fe1f89364843319ec02c80010432332c2eb8b5d11fe334428491ad0bf523fe000801700b219ec10c8ccb0f821f742ed81a3122614246d58ae90816101c7218c47193223fc638491380b219ec10c8cd091ff39ac9e9421991fe000400b8bd30bae244c10c8e0292272f4c3ee8917123e244a48dd14f1b8a19dc70c4913a82a244a48bc1a30bae105c3ee85fb1b5623e41d8840b10b2245c6b0934b22aa26f45f4830b1a25245e88d8ac491ff000400b8bd30bae1f74b25891f11fe08645a3935d152123fe2eb87dd034623fc489c5d70a12244c43388a1196617bcb07876f2a622e9a489d16b1ca2102c61c48ff9b5617ec205840715be459443a8c3a91a7176c617467b80b219ea3b1c1a3081e36aa38ac1652b7519ee38f80168cbb0fb49b7464f923633d202cc0170fba016470080170c9e0164a348b5d0c9e00045e9824700b2005c3ee94d907f6290a327d58b00b118d63ee89128963105c3c5936f0746534a130d4d9077e474429086d70bde13e486491ab1a861a1c1308744848f069c0d18b4a84731e2ca70839f0d961b443b1859a83df38b447f8e4a82fb03cc29097cd24de13e4a4493b300ca531a0a9c1a70eea43ea02cc01702a6016425881ef1749028e32e80a301ca4a14327817d078202c48f195c7272d07be00b87dd00021054ae783f10c6a37ec9b7838b17a608e4123867b0bae17ec47d885317a22eac0b481ef034e32d2123c2470bae17ec47b889f11ca1c544908bb48e2b31fc5588ca884730fc420a85cf2eae5284a9f82388d8f09cc8db44b18002005c0a980590962245c66544b18002005c5e9971d09621c5436387dd062e18d41fd88d31283068c52148d38fba234a38ac3f10fba0e8c20895f90c6a19ec2fd88f721c61c544a0809b163244045ce4941933659744e64715965e26fc5f580db26d912c65e9971d0a0617ec47b90e32d4a2c6202cc153002e000402c84b10e291ae647086b892431dd40d38da48e2b50ec574894503811ae610493b8896300047188bd30bae2a9c12385fb11f221649a58b8a848f142c4d6405982a6005c000805903822ba466586372696215c87196a519a9016600b87dd000212c402c8f4917a6032c35c83ed26de07641238f1e8d732f4cb8e86b91e3e068c54989991692142c72146b983b2476c1d186b91e4a3c6c0f4896d1d150166b8e831719ea1c5468e8e2916f201644328859184a4d2c583471596f21c54490886510b245345834921948a016238ac317108a10441e18b07229a215c8718e510816500c62f44b1ae3a12c45e989210bf6142c4cc8985137a51c4b5244b1ae3a1f742588715124323dc47c90e310b25a9470144b1862e306c5b78aff2696215c87197fb195e38a42588c84857b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c534469f8eea0ede91d934f1b4909969b395b30d3d06d63f1840329f90236132808d036a0edc6cb89d5185a175c1ff85c115a60deca8980670846323a1dbc265011a06d44ea808d0dda10942db8265036a30b421291cf0fca209c45d885917ea223c8518c7908b22b4a0dac3b71b2e06fc0b985d70fca1f644e58985036a0bdcc1047d9837e175c3ec8ac5187622f61fe85c08fb3175c1ff8aa70b831f941f29606876f1f943768425063e16dc2e087d9076e272c5f48ac50a2a2294a1643b78dda10942db83ff0fca0c7c2e087d92d2e10c446088d51c4a0eda452ce2509691f661d588bc8b831bb421285b7063e1f942fa97c88aab2c1c61290a313f902360468b9a86cb0f945de408d84ca02346cb836513aa322ca4e85550adb1f8c647455585ea0ffc647855515a623b4ac888f72ab231922aac5d730410d964d68265011a0d943ee87e30ada33ec2118555119515b62e081dc86cb0bd4132808d02e6365c1ff83650b82175c2b645c19a6a155646481870aa915b6c108b0286cb0bd42eb83ff06ca6084583436587560bd42eb83ff2e7e60843b787751c6e2b7a046c36513aa0d944fd84250ada099404681830b224ecc5e985a921de5274b3783ff084a2294b668481220d0db64fa923b13b502361ff8425011a090c5e985d7133e1c62046d66b137a09941d5828507fe59bc21888bb10b222e444890df130a27f410497d70f7617643e68da1100e023435d876f2b2638dc068836d13b90d961b28c8b0b821f8c3ec45c1a93a170421291cf104e230446a826511db323c6e0845918f1170621291cf104e22ec42c8ad321462fd21b2c2f507fe099421285f507561704a4e831f11da1f7460080cf225232cc61086bb07c60a144938db51b623fbc7f180d106c923b61d582f511da22f680089270f5622f2476d49d2d2e209c45d88591842428c58148bda5aa59dc9f04719ad2e459a2e0c26503ba1c642e082f507fe16445e988a58bae459a38cc3ab0b222f4c38c88a521e616a487788bd17fe1dd4b4584ee917b1f8c2ec82f507fe0f8c8b348a58fc6176417a83ff2d2e209c8b488b90a16437c91d8da10ede38dc65047198fc60eac96a9697104e22e486f923b1b421dbc71b8bff075638dc41388bb10b24b548518ade8a5b14448b444b58bae2f4a132c265145d0ee62ec88c705b70f8c51f426584ca1f94011821105b62754616851506020ffc2f884910772365c01d85d70c0226ecc1088f707160e4456990df112231942e8879507ee4de420d8631191e1f043c5841d0b8a1aec0aa89bf1bae14fa1dcc9d5185a1f9421291cf0707603c41342db84ca1f9401182db13960bdc1ff838313fa0ee46cb80470bae2774c1083912196069c4c288bd0f2a214c87a43b98fca0ffc17b966f08620ed662788c087071f942ec9379118e2564b3788d5220e365a16dc26517360b6c1c1804713760e445da438385b617cc1ff83010fca08441c183f52fa623dc481889111865d1c865843317fe0e2c959878b083a1aec4df43838a2a1f94b4b9743104d0b6e28a87e505b6365c2eb860111ee437c9bc8bdc85b70ffc3f282db1a2a309216dc7e50bb24de4c06895884cb28bc4d683b9084a17d41328c0100460ee41328c8b18b60e7c25a83ff05ea2f4c2eb98211606509c8b383e318420b6c0238bdc85b70cac20d8e210ede0e0c8a281c700c60962132c26505b60772132cba9004612d45e98b9b073e0b6cbe988f71206437c44888c3104e0ed45ee82f507fe175c20d87cd1b421aec3b7914504ca0b34068959287730ee44fd842513ba14b42b6d49d003914b6296949d13f914b62ec83b11b2e59bca9182b1856223021dcc3b9084a08442fa80231966316c1fe82f5114a1f740cd87191c261f042f98bd30ede175c2b6852d0a5e443c67548a585ea603c86543b997360ee4a4e81dc8adb0e440d3856d11da230c4528e48986314442fd44f78a3246f427b941f238a1a9c6e747d9a93a323a1dcc2f52fa6240c46183b889ef17442f68491237a358c3ec84f6907b01b4288883c985f149c05d86ab227a5442615c40125f530a6872971698031f74a9d819a854b08443e08423019e384c49382a523ed2fae0a1813b0a4e03325f3c527017205025f2d6651c3647b25efc4910b9a45244a8917a9677174459d460f89a64524227860e927303bc49c42a581160a925e8c06503ad2eae0a8919682a7054c9a781b2900b3434be646e187ca231a172c0f50dc20b92070c04b100a03825d1c0d12b8e34ba337c311259d056e93a85ab0b5208f411d83c901d619bca5c815a8bbb01cc93a41538bba054a5cbd5e3040d2d9e18786db2c2505e61988179272d2d4e08496bc96970bbc5cb4a8d8a422a32587c0f50bd22c3a59ec04312a92cee5498e2a962b003c00396c8961f1244c0d85c50a721b82580c0f11cbe17c490084910a3613ec0e6c1cd300d134622884d095db22e46e34acd829205b400d4ab181a2607a0d8c1630361225644a91c2905717bc07a882a952717a405c820f0922146cbdc482b8dd220aa4ecc27100e62762530c3d1065e51fa51cc41b1c1928361838289271d220e1838289110519f605b866f0cfa06f458a48ab81de004a002c8ab000909c671a97cd079606dc0de827124e92766be680f3036e06f49d6813a939b04a409b926e937f0a0cb0592769107) (q (ReplayFast.packedGroup 6 0x26407c8ae919aa008c4e082c7261e14642f88bd3284e331435e86bb2b2e054c64c841b073e5b1caab91bd03990b1ea1382c7138103e607c8a6501f20dc457486c90bd91bae3dc92f32de51b2620680232e6a1aec35ed42704d6564a2f6c0f906e22ba401185d1284e17d43fd85ed17a600ec364831f0b6e387c20682112e6a1aec24891bd2b7d17b64f3942707621034033973f2e6a32cc3b786bb08360e7c38e85570dd61cc227bd1bd2b250dc607c8cd4858f55b436485ed09ed08ae297953881f30fb41d482c7141608ac35e84151d060fb42f8959b047a557407c94c72efa39549639520858f10540118ac30e460dc44c2956d00460b1c3fa85ed081a176428c97350bfa1aec47e81af11a2117c23294430e7a1a046304371930a1c8c01183a9082a0b1c3fa8d130bea0dc42cd42c7858e23dc86f981d16051cc62f896ef2aa51c8e011841515862c1a35ec415158508ae1158000858f180428a8b028457174495087230455026604c87dd1bf62e920e4c85919de05f6b748c2481330264046817d004638c4532417d8132023443f840d02f901be29382110be2133c03741259c62303204cc08d0132049435e89e6824b0b1c38f81252146216447c85d91861049609281c917810b1e16389e90d7b18f480743718a3212442f882110b9a133c3b5837124a61a9c350873123061ee2163ca7d058e365c5c690a3012e0bc442e883b0a225a72163c5d70e3e0b1c092850da1460de642c88f918610dc628c85f10422133cac9889b24a50b1e38f81c919a9049631e81c081330234092802301320b1c4b885d928620de2163ca7900ce5e147a1896a8133008c000897314da299c53b850b082a175ca168a411446008c4b98a6d000229dc2eb850b0bfe23f441d80990be229ec7b6850c824b04941b88bdd0f5a20f420685d917a65cd4b9f85fd0d7a1dd447c8a7911be33ac6108cb302ce2d7c163483d8f5a10345e997352e7e1af43ba8c2119661dac16347ad881a1764b9a94310d7a27ea3a4c06714f11d0628a8df921450dc601d821706e215b64fe8cfb0aaa14546fc437180760dc403383f918410dc6206837113f50fe6851818790b223e4be94125811a061c0928bd307f214642f8821114fa309466a91070d560c4c47c885911be15b4677852f02ce086c2a380910f5915b628c84cf283e06bc14f874087f3103428c85f12e6a1aeca0f81af01fe0fe48a392d306262f021fcc63d18150de653281c9147d04965e981250bae50c44fe412586f22f4c2eb9107286223e44f9812512e10de610885f10a32133ca0f81af01fe2f4c8a3876b0bae0ec4a18973f13ba279c3b783a30fea1ee20c3c08d030e00ec61289fd14fa0bc404b883c830f00ec28c8187181628fc4de87f500da144403e8f0c830f1764a1889ac81c31aec416408d81c20234616406f81e601ba046c08d2cbe061a152c3f90549061e046894701c228242b68749030e2b4c0dec0f30be238d4be683bf036e06f48f183791442560a3a4c7e52eb5061e1ff87670e92323463d8187190d1d261f285d9118e2e9a2b6c0e10ada251c070808d177a300233ec74926420dec0ba85ad0cf93006be68521036e06f42ee91e315312ef6046894701c203ccbe68521036e06f46a385dd01225b6442c88bb14d3371c5be45dd9c6a0f2cbe68e4d27561772504c08d0296251e4a3965f011924b62ec86bd0d3224b24a3c0e1128e26fe0118a50928f03842b680e1011a0ffc07985f10a36485435d9735191d23b605d86ab2a2e5442369c6752e1d133e36984911c364f7ca21844f099d03860708b9a9193106c195839d1c190386046965f01c107763f28a78830f14242eb83e505ee45a2070c4250bea1a4c070808d030e07723c6c3f31c6a09c41e49722830f0fcc71a82710792061c12a83ab06ad077607081dd0f1a232486a8b068f1b07743c688c9804629f23c6c1dd01c20ffc3c648b5928e189a3c6c3e5042229f43c68cef0ed60b1c65a83911cb6175cc098cf48f1b55fcbfc8859072223e46e4910719e90ede07985f10a36485435d939883bb02340ee82d1804628ba0eec3ff02fb03cc2f8851b242a1aecb9a414b8ece03cc2f897cd037a052a0afca0b1a064c3c5378a752cc25f3452e88b5033a0eda070c1dd011a03840af815ba1e64f8405880a502b5057e04680e1171603cc2f887672f9a06f40a58dc7118223548dd8f3c8297146c8e2927d2429038604684250bea03841fa8d6d02961aec68180f32cc25f340be87fb1e8e0b2c7f6911900c655543c6414b80460ffc0a597351481052e01183ff1b8e22e486f977514f9038604680e102be03cc2f8851b029648520afc0231415052e55b86bb07fe371c45c90df2eea2c1a070d69702be0384b4b83ff084a008c490843111762164b6c8a09077229f2070c5f101e60ffc083822f0422124428d84fb0d76038416882f72e6a308a070c3ff05de0a146e3975f117222ec448814b10b2470cb6c8083003e03820afc1072d2e03cc0af88c9004628fa464c1072d2e03cc0af83ff01e6564c35d973518490b46218975f1172230486f88d52eea290488381671832604c60e415f87fe08bc17782852fae371cbaf88b91176224442c96d9003e024c0a580e10d76564c0118a6a81c30b3c07082d0829708240a5815f115e1eec53e488f863e16dc80047d98a2a) (ReplayFast.packedGroup 6 0x17a49e385db2cfe0344c0d91c50d7611942fe8df311f22c1c53e81c9062202ec3aa46eb8bb617f447c88592e9a32a45ff96e915bd067e0208b9b008e067c5cd804711da162400087dd0076176c35a86ea90d7124428c85e912591bae1d487cf12e21bac4f947cfaada14642f494e9238a23149ef46ebab1627f44de956d092214642f4840b01a2002411a886510d221ac42c889312b25ba44c285d10dd61aec49646eb875214648e187cf05da1dbc68988cd2b2e1baa496c1af1aba1194479d4431ac523b60008b9b0bb6562c2f4971b0bfa23dc34e89fc897b0bc48e1419fb02a00ec20585db097a3ffc80780db033e0bc447644bdb02a176cb8d85fd11ee437c25e48ed8a22352a475cb750ba62de23a0cb7513322cb43a08a9091cf011c58c48cd8e861d14465c685288523265ba899900ce2de22d3c5eb0f82146c24885cd0b4e4af4c098109088a03bcb5e917e911b2dd43398b78808301045e947dfafae2bfa020c0410fbd21fe2059799238e0bbc608404180822f4a30ac7e70a4e124402786d70bde47446f280ef09ea1e048a3887e808301044468614918b1a1c2bd94ae911b50045d2487fa8861cf23c6c5d1010202e458546b58a22218a30ac04117361e3430a86b50a32162443f888c913728fc4368ab6911b5a5ca00840b0bb61c64bcc82ef17191ad60208b9b0d6a1e3240bc0d128911856020878d0bd250042ed85fd11ee438c86f861517851ad620585890a3216442f485d128921ad4b9780d127e91e3602080470f1a2dbca0086368f1b011c5b785890082011c5cd8b5d2802146443f878d102d21fe4768d968f1b230446a91bb16f10ba629388ec80832e6c02380410f1a33c43ef87dd13821f048b782e9079a0fec6888b7519a232cc43f8b030b2233ac2ed8a790722366a43fc5910ffb176c53c83910342454ca7390e302ba22e43ca842b18411e363f28ccb0fca1f744e0916f05d22d7464c83fb0f1a1644532478d8a1e2472332c50f05a501065e98bd91736011c33280410fbd1ddebbf95b68dc3437c4ae40418b221b842c480411b2e1e3428d82f707fe17d43fe85db30422a84505819d0342386456f404185ee1b8412f80412d2e143cbb640418bea1ddc18f887f00821fea370c5910dc11d66596809713311b8617b83ff0bea1d643fd887f0f1a162441e86e090ff00eca3e47598b121d646cb878d16d20bdc1ff883d94363b9454847598b120bdc40b88bb1182216446a87590f1a5a5c50d8a912afa2da23acc589063e400402086010eb2257c4ca957f12e9205e6e38b2c8ccb19943efc591000119960238b9b16ba19943ef851b0bea1ff63fd850f206d1e361fa878d1c551f7e2c8840b14ca5a54ba6819d1c3232623d6cc0b14ca33146c78ae88eef0fd459d4665808e2e6c5ae89e708c7145440b40418f1200643e383f50ba210d435a94c70082119c7f9866508c6233445987770e961eac7fe42b981760ae2370ca8b16d609fc370479f8bd2146c9fa478d8ba2097c54942f385e60bdc1778b2a85e72d6c1798b228eb314545ad8b2b102a2a3a398c3e329811c8e0d68daa80e7057403946c987da0eac0c18f212efa0f2499844998a2a1262341c32b07ea060c9f08683172d1af6b628e188bdb10042ed88f711f2438c42c85ec8cef1ff4a3145eda19a08d42f690ce8cd3505461d45ed959a5b620ddc937158901ce1d383ed046608d40ce80d1040e2e5c038807307a2379ca5841a98bb6438c90490cd046a06ec70481a90bd906c61f5972b0126087400f81b08c7b2a4c3ca45ed803e006a0a6c7e722de053224cc1ad1ac9122687f8399956251221b8c3eb2e150b1e1f1826b85fa471a023c0471735099647590a284af142c68b4229a1aa008a0edcad328622fd20dfcc8b0fbe323a0b9c39903d2079c7ac40cd8be20fc4462826b2b35011e0238ba8813317c46a496f1035d023675e8ef303ca3ab2023c099008e567c0468bc080a7145447940478132597c04c891f013217cc211808d23ee5574029803b07e6011c0ed832d02a203343ee8e131196095c3cf40cda93a47dc01d84230be6557402381db02a20fcc190832d19a2033417c89e6819b424480040538bea527418f85b700a617cc04680cd02b6124421185f30f8252dc2e6859a80a7249c2118001026a55b40298d6909e613a4229815f9fe63fd42368ff082b7008c532412581a2206a066c39f0f1619da04cc08d0132057c718815b075605cc0668aeb19a61e340a58125197e0fac04f869913822232066c1730b2250ec1d588c902b608442fa859701e617c471a97cd0f1a052c1e483bf079e06dc11481bf0a021774afa80cd093213ec8f9853f299108a60b989c0837f06fcb47981d2476325a0dfc40d199232e460382f3125905ce1d58e350a425f343c683c9077e17740fc933082bf02640b9808d19aa2e94046809902be08a401d8bd3037e32643ba973e845302344f38c0b039b1764a18415f82be05ce20a93f1074e05cc33487ab29a905ce31e8415063a44220afcae90b2205cc5e98cd503064ecc2d490ef07ea08a4662852f25aa32f41d58c990eea09943ac815f079208f40ce8da511ce237cb20415f8756579207cc8f721be48ec64c4099811a026407c8e31039a299c0f581cd02be299a0e6c02302262ba207cc099011a03e43ee8dfb011a026407c8489011a))) (q (ReplayFast.packedGroup 6 0x21b466843718eba2dd2034c06901ce1d7450d8a65141628fc17e850f1cf501a60e5806901ce0dc42628ae915fe10ec55b44c58eba039c25a886d0f5a33543b5974d19320e7c6e28e1900c605fc0eb4371881e15b41b88ae908762bfa1b8c86d1e8a332a0e5c75d163101a603485db06e2072c44d969710da10044a79273160e2b7c45c963b1c31072e07381ca86e301a42ed80e7067208a4207837115d22adcb4b894f24e62b7c45c84a788320cacbcd437180d2176c073886d039716243d64069867208a403493ff094d01a6073875d16ba2cb417e85f50f8e100c3fd883d00d22da2073c0e714f2039c3ae891f03962dd46788f4519f5072e073891f19f61d740738b75081e176c5818c21104a219442c96e90b1233aa073c75d123e072c1b88a1b14fa0ce4114875d123e0ea41f68a75141628fc262832b10e61f4c411885912e25c04073815d0f450dc648f81cb147e1d7450d8a7d1416103c2ed8489286225c20e5c84103960dc4612840f0adb5f3c60d4371839621042b686eb160e33d4883974d11f20dc465a46eb99ea5f840be456d8396210420797cf17a5072eab68841067208a446286eb1ae21e443b486270f8a072c2b648c58bb60ce4114841307521bac195934502611bae2c486ea90831d74504896b165a5c745b78a91220e231447c8371908221641b8476987da1da42c481c494131d744b5899588562dba4b5c4a70bb21d742c488c58bfa23e442c8334894f1d745bc44958802176c2fe97cf1206129c5fe443bae2e4394939439b918a10042038a5481cf10641f6830b073610ea047c28f01ce1254054808e92bb03b4530495995fe511c56f482386560fb441141cb86560c2c20983ed2ef65b5c13a82730396529cb5e855c928f36545db426584ca17ea49ac32b040605dc1ac491d960e1f8c57441eb83d629f23b2cd710ed21d943bd92c128861b54986417f8b9a14dc0bf89350ac514d62e68451031e24742b18535288524d696d855b06b924b6afd88f892431ed4ba5491d88a2063cabd95e692371d94a5348e78dce1dea3fec7af06b905ce17d8b88811b05cc04647d9ada652ca33fcf930cfe19c60f286708cff3e6c7cb84771d5d19b6336867e8fa721648518a3e8f3323e442c88f721be428c5ff923b18491b7e7a187d912d50cbe1e8832f0dbe0b8a20fc0f1083e0844183828907e65e9c05d949927c91d7e183828907e651ea3aec339223a08a2368c5d70a2a5a3ca9b4229845228ba35ac61f0c361e62342d34514f91346300849394f214544b842298452008c3aa84930c1e40741d487dd07da146421e83c907721dac2e696f32b5a4b6c9df40e98b9a124407780e92d7a1344009460f923e1c7a249c7551736292c24944fd99de540465444938452011c5cd83ed09264f44b06888c892708a40238755123e10ae5a883b116f10cd65488b692dd22cb215ec7c10bde13f2115ccb30a2a2772114ca2f04521bb43aa85651736011c011849b04561f7421583ff0fc60ee42a0930f0ed60af414a83f30d562c640d18e5110ca216419a8f3303b2246c9d497b1160d0cd67d083351f390af60238b9b0eaa08a4115842b077217d498787dd16321a4c3aa8b9b07fe394487188b910ca21640d180230ed615043768565008e17d40a681d9057a3e8486796d90eba28440ae8091126a140494a8911089e152c24986a11a860064a5a94430d0a13fc7cd42bd956e0af456f442b804608ac5ae83b90d6a10aa249d149092616ec9d3876b1a861f4ca5a86d10c1d1ad635586b52cca279a215c023261e102c728886510b215942fa8c0b15d2428c4f386150d250ee62b282db8bea166a115ca4b163108a63aa8b9b008e08ac1148a6503ba286c53c8aa10ce606740d6842a845317d48ca875f04520b6c436971721c62c0c47b8c3285b7175c5ba83ff05ee6084548422b8eaa175c5cd804704560b6c49081dd14ca0ffcb4b84311172438c50d9447046629e40ce83b9085729f470c8a5c85b708ac16d88ed1382102c0d18e5110ca438c42c88b90ffa1f94610842b0722539465947fd93821f0447687dd00462ba4b92821d043e36acabe815d01221404662876b252a17bc5ef80e31ab10b6e52588e68457247416d822b1382292a16dc2db03bb077453242db924224742058a650bae0b6c8b3422b923a102c1fa8023261e292ca72822b0fca1ff4659422b8346008c2b281d904560c7c2db8f908457068c2058dab1ca2219446f85d11c5602e40ae8501198a08ac8bd491d91ce23b65ba87e516b9239e17991071206230cb3e8b5c918b175c2fe9695120606b44618cb314aa49cc51b47cf8d3a23da3aac04117a50e665ef84fa86f30de49a540418b2201020e4c3992e69067e2e98b0680e723e442c88f721c60facb95821d012201ca020c0410002239c0cf81c9062e149c3aa87dd2ada23349ef86870d4e1d1a3aac8e7033e01040e48b9b08160004a2480d107521fd43e7417d99de05f458341c9973616240e49815179200049e381c908166054ab683a91ffe1f742ed90bd0eaa1aec462882510ca21644764825846645ac0ce8825196523b6b748c21062201fa462c40b21fe143c6d5891d033a209465a4755a78e42f428d84910bb6606caa880d108ca08d443290e310b223dcb74821b0bf602442878c210622518445a41c9b02a16241f680010a36) (q (ReplayFast.packedGroup 6 0x8a4b1381dd023e07aa04ac069067208a42fa8875012a546c4f585b91bb20c243fd8dc505ae107204ac08f00d2025419c8229023e00ec0a6409580d2365c2eb808f0eba025436f85ff11ee438c3cb8a1a812b0ce4114806910ea365c2eb808f0eba435404a80e314aa25a424c8a6282fb14546b240e392e224dc5054095943228544af8a13117a27fa047c0950bea01a404783390452038c08f869281c7023c04a90fc818b01f47574095811e1f74034833926c608a2047c069067208a40118095011e00ec3e083f30eba031419590f91bb238646e286c72121031619c822900d2008c04a808f21aa0312047c7c1084243dc1f983070176023cb9d9222818b1d7419c822900d221d404a8d970076076406282ed01c6068c7d287a12479038e883890311861ce458840c58eba01a401d81d91b2e0ce41148875012a1f0421090f700460fcc14480c5012203046fe86e501c6068c6c98fa5293254543d587b523da37da071d10711f221644e340c588420fcc144973b0576192c15a9223293247b41a28a61065e09541a4912f25ae09dc976867e811f0fcc14483070176023c3af82bb0c9625740094095804601a41f9833904520a243ae8875018a0c249a689eb1b2e038c04a853b2f9d038e034833904520a2401183f3018a4d346cb830913d61d7421540c580d20ce411488750bea1feca7885f5067208a403488750ff61d740e580c50aca068c0ec8fa4818b072c0348d9701c60314987817c818b038c0348023067208a418383f3051202ec15d86a5056a192c04781cb0bea21d43fd817d0ba21e542438355018905f6436918881c701a419c8229039621d404a40c5a98e166c076956d106222d43dc82771fbd01a619c822900d251940718069018a008c19c82291a3a07aa0a6c75d0add038e034833904525194062802314fa0ce411480c500021d74b8e80230bfa23dc86f8a1b081e5a5492b819d0ede3cbc27340c580d20ce41148d1d01c617d40a687dd03d61b646bf859b261e03120a6c069067208a40a6930f02fa1f9c062417d80d2038c3ae8339045234740be8589029b17d40a6859a82fb12d42fe88f7143629f4253817c829b038c0348339045234743ae8565207a05340e9817d943628fc5328a7d14ba0f8c90891ba829b286c5328a7d0bb617f447b90e32bd63654024840f11f22164b4b87191cb64844176838b2c02281452b81b1146d038e034814d01c60ce411485f50fba05f468e8ba482fb4c3c36c8d7f0b35038e0348339045205343ee85f502fa03148e5817e818b1dac2e684210db24fec6a280e322c216cc2da8787288651546a18687089e1cfc2b184d70ca60c3c0c7887b018905fe0348339045234740a6818d0bb605f42c4876b123a07040e2839f1ae214d4286801d011e0c3c0bf801301da5f7402b8bea838b332c66a87630a22291400e417d831a01a40a683390452071414787e317a65c5c432885928ca05f2147c339045201a40a6818d038a0ee419c82291a3a332a0e2cd1d0aca40f40e081c50fc605f442b90e32ff643344788370838b1f7468e903d123a55b42ed8cc52dd2215c42c90e311f25fec2fd850119320e7c6b887650f22510c0e287b907861a1c3929768831b1d740348339045234740a687dd0c6e108436c915b27f635148b084b50f0e510ca2a87d50d0e1cfc39e850109c2389c2fd88f910b20cd4227826e829b072c0a6886d0bb601a419c8229031a0a3c26c85db10da0a3c200974d284a5f3cb4a80d1033a575ca63837106560e7c4584371996a40f4657428f88025a5c4a78adf277a2c1a0c6c3390452072c0a6818d09b21004ba68dd1284a5a543b780d1033a575ca63828f176906364368aa6829b072c0c680690bea0dc466a814d01290dc60e5840f031a0ce4114974d1c425a543b7819d1e5e3262170c5fd11f22164a18972b13ce02441878828851f10641398388831b01a4073c3391a3a08a2034c75d00d2039c01181dd05c2175c53c8a1b147e299453583e305fa1004284916881cf01a40118a79067208a4034802301ce4f3c7ff40e780d21d7417080e70bae0ce41148413004629ac262887c81cf008c50d4069867208a407387dd06e2039c03487dd07ea0ce49eb822881cf01a40c681cb0876039c26c817b284e0fd41078a75051e0e6a073c3390452072c034843b284e044c9ff80e6887710ec034818d09b205ec0e5942707ea083c14784931fcd0a3e19c822908320cac1cf86e70ef624d4147801304e622c46e2871d033a1dbc8eb8bdc89275d3424a8c98887701a426c817b0396509c19c822903a610ec047801301da1e7a21dd3ff087506360e58069031a124c5e993c7067208a420984c511ee1342262c3a921c6511c52e832b2c1a1a12249c18d00d24f1c0e59427067208a4c0a80e78ba2124c0738a7c831b072c2628bd3031a3d14ba68cfb2c1a32ca0c6c069098a2f4c9e381cb0ada06345cc80910a1e180447b88fd21c620ecbfd8bff13ba0bfc699456d83460ce4114841307ea083c3ae8f45220e5d3447b88e50ada0cacb0686e719de1dec6d289191c0915b69e78cb4898b01a49e381cb284e0ce4114981503a610ee2e8974d196a08ac073c40f22be48a435d80d1092217a4a0495d704be3d2a034c339045201a43ee80e706e3446c4e040e787da4f5a034c06914f201a407383711606) (ReplayFast.packedGroup 6 0x140238b2c80e73354a808c98804f02940398339012a009c0028b9b0eaa175c2b2971b0bfa240c4618dc713ce0cbc13b40a5812a009c0c183f5000a2e6c20583ab2e365a540ce89bd27c22e5c05280b107360cb44d8407386720254013800517360eac3aa86c91cde262c2059695035a32cc3398cb4804f01cc0138355067200145cd840b0eaa175c2b296950bfa06744818e191186371c0714073812a5684013c355067200145cd8755004e01cc1b185d70bfa240c4618dc715d2175c2fe89031186371c47c8859050a5c94487809d19aa024e20596950356512406e87bb01265cfa039c339000a2e6c3aa8355004e102c2eb96950bfa06b448188c31b8e3262013c005004e0fb45cd840b012a5a540ce96d70f424cfa013c339000a2e6c2058755012a5c6cb4a81ad004e24ac4ee4027867200143aa85d70bfa23e442c8b9b08165a540d68355012a009c56f934b00e633943398c9e86ab00145cd840b07121af41c48355000a2e6c2058c0b2d2e5e646124355867202541d580050eaa441c208832b06aa23da1c4c339000a2e6c3aa840b0711024e3b8809288571dfca2d43b98772101e4cc83498d362dd219ac8f910b24d2c5e541dfae8e2a92071c0e3031f332c0d68c9881c7176c47b90e3219a063c1194005812a165c002407182ee4b1a013c0e315bd001688e8095000a009c03890f30b2216a40ef816313290b5e5a88b7924762dba0efd11d004e0254002807105ae16448798335165a0d2420386010a0203d40ef4407ae3a17f21a4c90311862dd41e89746866b025416b93c3223a009c5ae42d7a23a009c04a80050692101c215833517a6441c03894651206230c47b90df05ae266c91d898e885744740138b2c880f0d2488e8027012a00140388b2d066a2f4c88383b99206230c1dc83d187fa2d421dcd7a92e8e265a1a4d11d004e0254002834916b90e6eb62820684ef0e6c66541638fce4fea013c095000a058c013940f21e5058e0028027012a1b24038833517a6058ca32839b07720f8c2ed85fd238e0bec24089de82c7001404a833517a601c41e88027066a51940b14027812a0014013833500e2101c163827719e1101e60d83d197fe0ee620096a0872f0f8cb0389f284ef0f8c2009695238e06b413b4389ad2a06b45ff407183060fd4107832b0832239cbec40278bea025488e80050756060c1fa838927864f847118683014a02c4af094b100e2081c0ce80272ec62efa1c4c095000a0e24737859117a60e5c1cdc5db0bfa23dc871944719310e5e21087c10756060c1fa820f065635c4bec95b912350e2604a8005223a0eac19a8bd306920c8c88388f721c6511c66a96011931058e0028bd3223a02541a48c0d081e3884a8096950ede058c5fc43498756060cbbe92d52bda5bac4c5929b2b110cbe1ce868285c310041f185db0bfa471c72d82e106535eb447b42e187c6176c2fe91c7242209de17e8cb2835324dc20081a882c70674bd74005a23a0014596800504ee025455b89bd182e4f0c605972502c630941708c21061e10042ed85fd1cb623dc908838b2c022ffa170c2c1052317b46194163800a025413b89bd2786302c20085db012a17f4b4a88f7033a438c70c8bff288e164460d4005800a447458c4005800a2a9a049c5db0bfa23dc1059695289222bc0248328800b176c2fe88f910b25c040ae972b012602741f5816311ee438c19c809503c20d2418783ab05c21004a128483219a0344024814905220cbc0028396865f48445ee42918fce38b46a283d107860a44adc8d4285c302549e185db0bfa23e442c934b11ee438c65e832f19aa365406882e08693176c2fe816304ee0b044f98d1d0bda279a0b1c5db0bfa240c4618277012a058c4c28b03278649cc57441638bb617f448188c311f2216447b90e304ee0b04b959701013a0d244f989fb02c649cc4f3822b13fa104c04a83a707da176c9ff87eb26e627dca2380e306563714ab0894b229d0d262ed85fd1206230c04a93c3069233141b8d27319d50d262ed85fd11f22164b808163012a4f0cb95809d07d6240c46188f721c60b041d5834906e2471c93982ed052e33ecb00836f19650dc61158cd48693176c2fe88f910b24d2c48188c311ee438c04a8591065e4334939819d19e238641a2d44719650cbe04a93c3105632f213bc32f04ee176c2fe88f721c602541a283491572103c71095eb0ede0674bd78aaf035a0a3a1a4c5db0bfa23dc87193ff17a6511ca2f8ade868b0cbc13b85db0bfa23dc04a83ab126e0d1419a8bd306920cac1b88419268a30321b8c32b08260d569a28c248693176c3cc85fc868b09dc49b832f0bb617f447b90e327fe2f4ca2393cf28be2fe2197c32f04ee176c2fe890311866064a1888f910b223dc8718095020e0eac19a8bd315d2511c2098adf06564d142aa43358b220252197c42104ee176c2fe890311866064a1888f721c64ffc5e98ae9288e0fb43f5937315be57746e242d785f614ecae04277a23a2a4404a827728620ad62eb828f8b222f4a13bd11d165909569ff8bd2845757ac00d8d9483d70bec8e341df8dd249ba0e9c2fb1529072e5408a89164907160d68d5e83634f8496a96eb2bda077a0c7c407193106360fd91f682ff32a491d8cee829b441c297924e81c72774115942d17fd02560478a2e80d3025404780690672)))) (q (q (ReplayFast.packedGroup 6 0x471a197d8210bfa0bb447c8859072d077e2ed85fd1206230c0ef42c78bfa0bb447c885925de5b62129c00515a22ab41638a82837b0cbc30088f910b2094c0de8437953a0e56aff8bba837b180448188c311f2216429383e1037a100421882ed072a0e5e9778ed4872b0f843008903118606f4200843128a60e2c47b8de1065b0bb4554832d302e2a6a0dec6011206230c47c809b037a29fa129c005065e149c5d0860111f2216404d836304a65b6473d80911e11094e20085db0c02240c46188f7000a2ab456a83e31b8e094c72d921106db2e6c176838b2c022b221b1c00516190d5654395ff16ad0cbe28d832e83bf10040ef8a94865f17d43fd9036837b216410495ff1daa5d0459381bd16d50c960028c70857f0afc2ff41cda9f2011a0c6c18d13cd06f61f387bb0806094c93d863a831b12544ee40f98a2a0f9421b409b8b2e026a071d747269631da04dd11d008e038c07c8459299638940fb81bd17a6175c0c6949d0b6e07341928c0b197a33441f3809b116d0c9600291cd1e99073661d8be9188e073462d418d81c603e40de81f723ee532c2f98423223a524c22c81b7124e52748de85b7063e1874bbf8181209e41dc7ba818d12421e843d58ee720b6410446e9074839b0f9c1b640f9837a038c0e68325223a0a3cac88047135a0cbc07c85150a1633847938cbc81f3011c19785d90bf223dc07c90df082a48ec7908c3b0da232ca197c5d9000a100c8e6849522ce0bec5ff41cd839a0c940de80e3223a27f40238cd518be309467284151e420f9c04d88b719f5073619281bd000a089c0e68bd3286e50d4a7980d107f627f4b7c8431117e20ec4f78121184a026c67241cd837a175cac881cc864b116407141cd800a089c61289fd196a0becb6041bd837a038e07188a5039a2e1419780e3039a4474023832506aa50c40e68afa86ab26e44c189e307ce0824a6587eb13b6376c1938480864b038c712911d008e0f840e680e3065e2f4c2eb832513722f8c1ff9607293a3052192c5d7064a0d541028815293a314a1aac04707c22afc1ff949d2c0e2be2192c5d7138a0ffca4e839713e107360e68e2501c5073607184230be60cbc0e6835517a6175c88388f711f2239442c95ff064a12721aac0e3084617cc1aa823d17a606741b1910686ab2ba40e6c1cd01c62f4c2eb910711f221641aa95ff07ca50c40238005299639cc5f68bf306db0ff4b03435597a6441c48188c3039a0d5402383e1104e2b121aacbd3220e240c46183551bc2530c56f435597a6441c48188c3039a001455697a907fa530c56441cd81c6108c2f9832f000a27dc88388f711f2239442c81cd072a0c9611e819d06a9073619789f7220e240c46188f910b2073402395ff090d073619789f7220e240c46188f910b2038c00289852bfe26cc0e694cb139d07361fe97471ce6274a071c0e30906073494f911d064a0db42ec844d28623012226c5d909690db62498cc6864b120c88e804707d2073494f820901c60cbc4e289b913ea278c2068dc7050a11343dd88bb100e276c192841b0e59073624180e306da13140e68c16898b33a460c85d728610db688e804709060824071832f138a27dc1b689b8896b100c0da8be305ea126628897048927306440a8c5681c70cbc24184990926176407184a7a85e57fa24ec00513a250c45f74493800a124c42c88f9220e2f4c94f8cd48933120c197911d008e57fc42c88f92376011caff8859117605bc1f28499104e317a24cc42510125b34baf4493abfe275c8518bf6890756442418493253e2ba2249cb070bb217f447b90df17a648ec56f44838be243bc241448792f2371c4bd4483a23a011c241859f0b42176455c8ae10e2a2b1a241d11d008e121c1f08425065e120c555852c8907121c4c385d90905121e1ff8403158d120e1f0842522ce396c555838d12fd0cbeb2f9661092644742418e310ece0824023814b065e33a46528c1318a21134660432f8412121c1978cc6890f121c24a8bfb186a5f5c64d4495a476435c6f04493a23a011c2418afd2cc22b6c249876715ed124e91d895b118637842494487983232ac66d83fd071a4a2a241d11d008e120caff8859117623e40a58487220e011c24c849521de17542fe4499a87a011c6f091bb0e5512566f08c371b8e2ff2241ce31223a052c3b3966109062b945608ab30fbe2bba197d11d2cc23104649832f2a99124e7188ae2890f38c4002848709261eec24a911d1c6a1d9cb3083fb1972301c621885f1929125602394f318d9124e24387671999121e10485d70a5e33543dd80e302de5984be6819d0d3e32445fc935910ae216c42c888711c223e424e85f88907038cbe6819d09061a7c54d44838bae2bd455c8ae115d62b1c1c68d89118223544054481a996276c49380d10fd64e0c06782ed2c2a1aec40789c486db56444fa89db167a0db2227d43d17a510ee88e8df087132c0c28a898486c723dc47283558ffe3692197cc050086324a196c2ef152909de5ba850916c9038e88e804681bb03a490a40a5842614dc15e4027835a1a7a002c339000a1d545cd8047004e029406e85d70bfa240c4618dc716b903760138339000a011c5cd809501ba24ac48f888c81bb247c0138339000a011c5cd809501ba1b2446440dd867200143aa85d7014a009c023899928622a42052c0270672) (q (ReplayFast.packedGroup 6 0x77c205823510ca21640a4801b0136024c0b681bd035203d412985db01a2077c20584c283bf30fc5f08877188906f60498cd102da024c00d80d1037a302c02989e6837b09fc04d801b012605b40ef85cd01a203d40e580a5037a130a13fc09b01262d720efc00516ba302c068805303be03d44f341df8bb631c466295ff10ae311c87194d68397146c07441bd881e102c624417993c6025c602416d95d2024e0bc809302da24dc4d6417981362cb4049809b037a59ec0b68179039622ec42c87592db1072eae08dc707fa280ca978b30837b026c59681bd0136024c0b681cb28ca100c58d41cba9fa26220dec09b012605b40bcc3491331024e00d80930bb60344200823521c622e407a8b8b1b8e2e6a049c2a7013605b4049801b01ea2ce4beb8b648127024c08c809b165a026c0b681bd06c6280c1f281790b165c74b3a916682f3113418140e3837205e2049c16d07ca006c04d800501ea038c0498b2b163e2c741ff84312ebe22e40b7851b21be2c9cc0e85cd01d20294597409381ea072c04980f501361e4c45d88c110b22354aff8b690b4e441c5b741cb813623ac1798c5a837b03d400d416d80360344002816d072e176c200823521c622e40de8979155a0f840e98430837b60644bb416d80360e5c2ed80d1080208d487188b901ea2adc6e38ac48233500430a404f8fce149c18786d91a8a1e04466401b8136001400d811902da013c0de8b23136a300c5f785db0a160afa0dec09b003604640b68b5d0bb650c44f341a9800a06a459189b518062fbc60485db30025ffa0d4c1a90bb606f4909942c837b278443b89e4835306a44c888db10c2428a027c1191816026c08c81bd009e42640b6943106a906f60b681190136006c00281bd164626d45f78c090bb614542ff88f910b257fc2cb8c04837b05b408c801b037a176c4f3820519a106f608c827e82db2ba408cc09b0036001419a83e506aa24dc08c81cb2db2216445d88f9104e05b40de8b25163e2c7428582c51bc217fc15a8b2e837b24dc04d81cb01963cc43f3836e82db0d5404d801b066a0f9449b811903965b6442c88bb104e23e4065800502da37840de81df06da2c7415acb210bae58645e941bdadb2216445d885d11163cc449b83e505f653f470581b5056a0eec150833f1e5a06f43cd923c837b06f45bb4119866a0d5449b809b00360464027836f165e2dec1b2436f926e06d458d4119926e026c002834916562c7c28a836d0bae2f4c2c58119164d0db649b8b2b01f22cbc28a83e50b82229c1fe8b1d28be2c821a4c9372146216447c834886ab006c4d64335956e0e5c19a834db01e606219ac01b13090cbe04d8998865b0c9cad79446864b302c04d9099197a50bc9a542c9ad0e5db41649304813b176c2fe867301390526604934b1975027647b90e32bd623e442c97012e5602740a4822ba1c608aa181c8bb0f250bce501974711721b8459c42c781362d92153c09b16590a5e04d890311861e4a00dc597003509fe04d8b5c84a72a1c5918b5b16aa3a1c59941a996462d6c5aa809f054d000e1f284010bb657fc0b7885710b20d34baf90e3035223e48668235220e0c0c0248003112d07161c681c4843f176c2534003905e211c001421d96fa0bf45d341df964a2cac8be8b2e837b125c442974682db2d1458f8b41092e2a0a0b1c3ff1671038e1798530803f0ffcb10401b8136001400d801f02c605b42ed85fd11f22164071416d967e0d5442c88f90b22441c5ac4163803e2ba2071c0e3180a57fc5f740e3a6965c0465b816f18d1007e00d801f01c6176c2fe88f91206216446181631bc205b40de95ff066a305a0dec1bd158a371ca978aae837b4ef456f416d82c610042ed83e11cb6471c2fe88f910b22354105816d2bfe087410f833b170a4d2c14b8cdb0f760ef20b6c32d02c7176c002816d02c600145fa41638bfa23e442c934b18f1038e00f801b01360d8c071839708b2441c2fe85d516d2026caff88591176058c59c8dc70379038e04d839701c609fc5b085fd120621849a58b2681c757fc42c88f9220e46ec2c88b70803f006c00f85db080250942fe969511f2216407181df2bfe0b1c60b40e38bfa240c46188f910b2041c04d800504a6038cc1090cf2db22fc45f982f71599007e00d809b003e0e5c22c82770c010ad66e38b35092e2cda00fc005168a094c58f84971681006e00d809b16ba176c2fe88f910b2007c1ca8324803f2ba400dc01b003e0ad402784010bb6126c0ef9821284a17f4b4a88f90092216486796d92bfe05ac0b080830cee0b1e2ed85fd1206230c1b842b5803e026c1cb8459056a17f20dec5911651007e04985db0802007c29382c702db001454c401f8802176c24d809b000a094cc1094250bfa5a5447c804910b2433cb6c8149003e020c33b85db0bfa240c46192731915024e04d83628037026c00281bd213217f447b88f910b21cec21b90df21c6041c0028b3f18d62b2c5f793e71b2a57acb80972b07d61aec0a4816d0036606c1428c6d06de024a0dec1bd0a020db424085db08020cbc0de850106da1204196c4010bb60f848e385fd1cb623dc1c5838d0659120604d839716f246ec22cc8f9089b2164aff8b68872f026c53f436d81360d8c2ed840106da0b1e163982086db10042ed8005155a2b542fe83e324225e6472d88f706da) (ReplayFast.packedGroup 6 0x3bc09d813d05da1404bb6413f810a006c33e8b750036435450691930cfa2d1c1f08b6516720ffc17b8431118223540a4408595d22c0c0cf8085027e143c2ed83e1029709a4562413f8036143c2ed83e12d0e17fc06889031186514c6f0838b027e2b7a042c0852cbe2a42042ca91029659843b380850a1205320cfcb0305de067c2848ad305e62e6c020832506050bce2ed928f11ee006c9d8801b21c62c1c896859112b1067e56982ef05e62e6c020819f0a1e0c9620085db0bfe23dc87182331a0a2562181d785160d0b1e05d851b058d0bce00d830713d60bcc00d850115e602ec16342f380364ec42ed85ff15524c1435d82f30956098c56c42f381ea0c1c28d93ec85df006c0748a90829b006c074867d11062a8c2eb85f911ee240c86f88c3029a4de454b4085803619f40748aef010a2bd491d8ad8858f0c1c93342bf8a32133a15ac41927f909863f3826084a717c41294099a9f20262153c51f2e6d02962e680a480831594020429781de1e7a145c3ef0cdd0a0614a801a811f07840474229867208a213fc3390ea9005e24d8016814f029c145402383c2008a13bc3ff2f3109a63f288a684c71f8c9084253842219420efc7e52c0d021600d8883157a0bdc1f0895b11860214b308ad8829b2bac1f08ac715c20bdc04240e99106011a04ecab72ffe2fd200dc5970035026ec0a8bd2812723ac59c40278bde12442e6851b014a03a41cc401b97162f3c00d809d013600140ef83f101263c843fa88a908224724013828f075a14bc0a6910720223f8447c833f067a15220a6cb9b2e362d1a013ce6f051e26644fe802713b9024e2c8809d03be00145e98ba90126006c1d68e6f029a441c47b90e3288e111c5da8bcb2ad20c74209911112622f720efc28f013a077c00285d7220e23e442c82532862131a129d10711f2216447b90e300360eb404e809b1522511c56f89852e362b1418693bd2c0215520efc09d0136077c1f38aa702de06643a041df813a094c002809b013a006cc0a81de84a700145e985d715a650c44ea41dfae52268454c8205174d06662ed892d0bf902762c8801b1256006c04e8e6f17b2077c2ed81990a121a6400d809d04a62e6c9be8bdc83bf02740cc801b013639bcb8e81df04a70fc411bc3ad27c5077e24d8b7904ee2dd4aa08b388333006c495801b03324f1c0ef8cdd00364f1c66c801b1cde006c9e382372ad20c2c6728ce10ce6313211bc01b278e32840138ce483bf006c0cc93c7058d066600d892b013b006c00283ad0126077c12984110332176c08382370bfa23e442c95ff0aea02746754237875a2c1c581840f0822176c28797910bf22b1447b830b27c6438c86f83c1078608dcbba80d10d764d82129c5db154e17f447b88f921c62164aff8ce7288e32a20efc09300360eb400281df082e1fac9c1843d0782094c0e1c78b229e12c41c081c31295094e6328c85191606b42878d6483bf024c083800515a6322c04e8c8e837b31946429501191d06663c587eb229e4e0c258933f03860f044a5838082f314acc04414da20e23e446f852f000a05342a383410686098a0b6c5d70bb62d6200dcbc11716164400d41498a061802082c5d9029101260b689d48037024c024801b020a0f8c8e382ef173504161f1868f28ca2f6200dc01b179502161fe842c8093012404d801b010a0f8c17d97d1179502165bc84032f52230446a8dc116c901262cb809b2e3a006c049810517a61bb41f1808517ba2f3c3dd84010416441c29788f7110e5e64a1297351ba25a54245848d0092197c41a40858dda0f8c6728cd90f76100410591070a5e23dc443887f284a5cd46e880850cbe06a2082c09301365c7400d840107c604143478cfb2f320b8462d41058bfa240c46192731b8e338c1708c4a8127026c58c401b820a006c04997d313cd041647b90e302f2006c04d8199020a4ffc1348b5c833323dc87181790036026c5e985d7020a2d74b889447188e517c64c41798136024c00d817913ce5f4c4f386ed2132126c47b88f921c6437c66a87bb16ba082cb888d952bd6495c9f380d101a61aec32f81a9107e159c0cc41a98d1a1b142478928833353a45e94179803633440bc97a3020905e60bc81050136006c84c88f719aa024c00d90e32bd65c4462383a50b22063a0bcc09b16ba006e5c5801b069a04120b6c1c513b9041604989ac80371244049801b0ba2026c082816d0a3251943f3950323a2358c8cc86a11a8505b60b6809b02f2026c08280930c020ee4a2f8296820b05b4288810482f314545ba416d81260cba0a4c4031cb5041617d83e301362de420182808127006cb22915d0a361e3200dc17900360344049816d0292041413f85db0fce53641fd823510ca302c42c934b197905e6049816d064a04160a4816d0126006c04d84910a3206f45ae81790b9a162c0cc85ef0dae06bc03081a92b3a04149789199042a1a848c194da83531b5c2f781af00c2363491e41998136006c049816d037a2d740688c0b033221946ca8cd48333216485189e682f3001406881a919aa1f9ca3280090ea65674638819902f106f60a4816d0126006c13f81bd0b9a162c0e580e3014a01cc66541bd837a046466a41bd81a206a20bccf311ee205bc0bc41a9800a36544328859072a31c20a4c16d0126006c068809b037a06a407a82530bb6))) (q (ReplayFast.packedGroup 6 0x7ce01387dd302a27dc4cc8985139639044b894150b2e2774b3389f2829f082c19640d98bae390a06ac405064e0fa410490a3012e0a14178885710ba4d6c448888b0b4a1ef43df84bd059e0a8406880d501b2099c6978245033a053a0dfd6fd01b6102c4348893088612f2014d58b005102a6184892e8053500405487dd2236009c3ee91d11bca14643c08899063200a2054d4e5015102d617a8b9a81531f7488d802717a61f7470089a70bae02a459c85fb11ee438ca238c3a815302a420280b481532d4443180a8816b1c8c58c40a993ba009e01382a50e3d009e0df892b012a2ea40df8f2b037e0c5c3ee807f0716009c4958001278e0a945538a2f26ba216c429885721c6059429383b303e601ac0a1814501a202a405a92ad163206844a342d391a62dba152c1bf302a009e0138bd2837f06fc87e41c381ea577a0dfcba5004e50045e94027804e0b4a073ca1b021a2d42072ce79198900c68898da4804f520c15281c3045203940df80e5004e0a9485e81c31ffe00c40738e411c6240d2152d4e5054a070c1148ba8854b070c01382a5061f30ec562810d148d0bce1798aa70607043451742a5854a070c01382ee85e7297456f8e4116a10bbe5538a2f1c822c620e1c2d30fba039c1779659267e0f041d0841703850bbe3ee80e7082e4fc45d482a5004e2a9c5da8b192cce0ba62cb8bce85a7039438f42a59c62039a148c3c12e4d039e87e80e581ca24ac07382908547068c41b429181ca1d3415282a30522009c58c8aa717525d2472096e0854b03944958a2e854738c40724029a88600a2148d58b01c900a63a187470d9600a2130c63303ba36ca072c5f501ca1a4a0eec16502d22b8a072c11901ca0774148840100460982148c11902b5077608c80e50fba008c7008a1a821b069c24f40e58232165c15180e5004e043420087dd29ca47443b7819b03ba32842208cd883bb175c52181ad128a2ffa0cdcafb08822b7a086c0e50fba5394a6c91d107f61dbc0868c91088232da086c565031e290a072c7dd22361f740138b19008e039419c82a4804f17d408682e901724f1c0cd81dd036e009a06ecbdf014a03720eec2d3021a0ba49e381dd0bea066c14882290bae15943ee82ef11da068c17987e5198a31c4a728a5319310bce6758c8b02d23344ad88c8a85df47dca9d8e231cfe46c2174c2d105a7043438f8e6f21fa043608682d3278e2e92169c023145e24ac5d2810d82320432164ca5d148e294435c8a3e821b0434168426194d6140c6d581ad29ca2972086d65f059215943ee94e50dae148413091d11bca479c23580ef028649bc17690f316322ea40868bb485931c845e042918fba446c3ee88ff0aca2704290826396ce03d436d9712846f240c461979d07fe2b12118c08503de011c528814d083e00120f7d65f029a0284718804f0bae05340428a6514f229f46138495118e29745808a46809f0b2413182370522023c0a68b4703de2b4c3908c712e2e438c45c804f185e29a45cd41ef8346023c436974d149608c46388c65173603440f742c984c608dc148808f168e3d146474291829a08dc0e6428b8232053211bc14d0232098c0a68291278e08dc078828b029a0a4411b80f1278e098c55d913f04c508de0a68291278e098c11b828b046e053414893c704c60b246238b5d081a5f3a164c263046e0b1e73e8b18846f08dc148c2632fda0a445748b0707623cac56f429184c65fb42eb814d07260f8473e8b0715220384a2e428b99aa39f45bc4263810a28ba078c30f01e22f9a11bc0a10299067e0428a6481bf0bb4a80810505c2037a0a6c08505a104fe1f088c68277142413440e987c209a453c40939436021600d800306220fbc1d6843907f603a405d8093010a140440b814081d3000c49582e9010b024c001801b06220fbc1d6843907f6240411b828b010a52145ee922922be1aec7f48b9a810b024c2ed80850006006c18885ff11f221641f783ad08720fec91480d10736418409d40938006006c18883ef120224ac11b93930125000e5e080e9003605342cb82c700360c1c9d88289058202140838003052233bc1f285db19b21424947819f04c610646544003803604fc9d882c919d633ec00d830713d6021414081e1020e000c64542c9803604fc9d8808507ca0b2416080850bb6041c2f685fc8593176c6538cd719da098c405414d81d202140a686651735053600d82c9029a2f62164c0e905a60b24174c5031cc10b4e00d82a305920b4c174850319c90ba604283e504ed0b4e2818c4c859302141648b9b05a62f62164c08500360f941518b9b05922f72161cceb02de322a074c0e9163106de2f780bb0a361734b3280a523321a940e58d43242a1b8c6b48be507a64692074c01b05860c1c18a82ed010a03a4b2f8e35036e1d9c1fd850105d250ec6238bbf2f1e3352174c3e92e0a5c1c2eb8bd48587006c4ec8b1884e3240c4618de11769052619d8148836f09c405985dc833f176489540858036021418a8aa7271659e20a6c6ab2cca0ba20a4c40d0f760b0a075c39d1491039618a8d35124e47dc07580e50d5206dc93a93ad236504fe290831505121b6c07a940308324fb2042c08500360fbc1888aa7271602dc1128def027605d405388aa810b2f04042801b016e0fdc112817506f6464c9c5813f00362ea41f080a70026) (q (ReplayFast.packedGroup 6 0x48600e8733021b2d742318c46815b02440568ba3024103f60aa819681cf024405f80ad024a048206cc67b12de0bec51e40d592ea26ec54740cfa81637ac15e4001803a000401d801a813b10041e8409b8802058a04cc01d14ca25c449b8a1a80d329944b88a3f102a291a020d3cf008207841148069008e2e6cc0a801d168e292c6424069813201040118069278e026cc0a8afe81374d7442b90e30fd66054718941505a5026600e80412fda008c03493c7158a38c400e8a4b152101a604d801d0082008c03485f3019a011cac597ed158a0e243f5953b2c1e180456f876f11ee0c9c1c78405034e2062034c04103c208a4ac58069173627545a3801d2dfa438c47b97a3191501a602080690fd600ec5e989ad1632175c00e9423013901a6020981517a61fac20b801d00d2026428a860111ee438c44f809d167217bca0a87d716a21dbc07e409dadfa5fec33440998fd601040f0826680d3562c6108c5b16ea06fc4fd4041945e4e440204053803a5c6c5484041808207dc00e801b0082011cac58a79147e291c50580531c6225c2029c209050a0f9c00e8053040a428c068859f0bae215c6978a7526b6074452e40418fd60102014c01d00510106a0a981500d2007400d800500822942034c01d0036291a020c01d0036286c00e801b03b2102c51f8a7514ba0a141f381ad1b4e053a014d3c70299007600e90fd00520102021c5190061010600e8ba480631b5c8e88de529ba1e04a21401d80620074307402791ee438c1a2401d806202641149387003a00c404c80470452010403480270fba010c59680d5003a00c404c804700d22a44073827e81330fb43ee93c480d303543ee803107da009c03483a72bf22e6cb7e90e311ee043413f4043874e0fb40c193f1267e06c410383c92bc500c65d4801d803a00c438f4021808605d42658021001a5faa021c37b2a260f241fb82251c0e10d2010c5f1030205d426591bd1441007604c8043061a1f7404e8021003a2f4c00085d10db614640f985391199007604e8565003a0b6a010c09d00861f740108bd301b20002010c7dd0086104cbb980ce803b00c45d280430c6a010c018826507c207040138d97084a00743f1828f03360082132c0310382099448e8031004e00746cb82a5197a066cbff42a580860a3e18487dd1b010996b1380428383036c0188265123a009c00e80e70381099606780da83e7577c36d956f0a3212443a286970d4e554400a8e5909e1036e2c48bd2819f175c04e80db004629ac0678a0b06f228fa06dc0430fba036618684130db6146421f9657119a0f0c31194a4813b37d4021c043013300c45d24043973602640118a2f013a3c9c021409d8132010c01182cf145d010e04c80230fba010c1899383145d010e5c58099004603540218a6b22e2286a021c09d01aa02643ee93c908222c64018820b2dfa45c4432804319c9027604c80d5013a03645e9800101aa026404e80d9051d010e0218ca0813b2cb419c96fd10ca216404e8c0e81b32c64215917115e5026604c80d91735026686a809881b3026406680d917a62e2c06a80990ba2009c1f382f1050a0aec3dd840d1632082cb7e80db04ca525c35d832710d62ed43c184110746569206cc0990fba0aec3dd840d07e24dbc5c583e7050a2c640a78bb481332a9c0f9802701b22f4c6cb80d517360aec3dd83e91716026415242bb80622f7206ccaa703e60b3c06a82bb10920c0c52e851101b10aee0cd82ba859f03543ee83ad2ea655e41e083df14722a9c5cd803117ba1eec5c582a58412428c142885726b62ed20f9c0d5004e07cc1528d9717362a9c15d885721c65bf458c42bba1464d7451f42a585de2ce45628031173a103cba48a4683e707cc1474245a14657fc60c41f383e62b140f980d50b2e315428882448543216476a41f381aa165c0f98a9128b6438c47b810c83e71f740f985d70542143459642a18856516c7178c1683e70fbc18997730d560f2c15d80911daa066e42c88f9021b175c61840e78bae143204cc1d10746026490f40d5804e26b2067c02712e100c601885f500524652018c7dd01ce54ec0fb802703e600c46cb810d019e145451780d9154d033e01480e703ee1f74a9d81f3004e00c40cd8d9680631f7488d81f30fba039c06786bb1c261dbca9d85f303ee0844c0a80290f822f4c2eb810d0336145406a802301b22b7c5628327080a069c1c7962d0062228c57d88e92952443a06aca5d148e282c06a8a3e821b009c4c28971021a27720f9c0e70052009c21d40e783e660540738bd30bae39bc2f7960f0ede2c6451788d917690996b7e80db081622520f9c37301cf039c01383ef26ea0c146cb87dd03e6592c179830e83e7039c1f79375154e009c6cb81f304ca145412282e884cb00a45ba830503e600a42cb8b9b2dfa219442c95ff1799039e3ee911b01cd066e5818a79021a32ca073c19b302a2f4c0f982a10a2a539455380e701b2291c2158a3e83371f7488d81f3054a1454c0a8bd30bae53940cd8a9104ca2cb20cdc5150b2e17bcb07876f059e2b14205819a859f091462a842b182d0a963ee911b054360545e981f3005230845ba8b030856316a0f9c7dd223607cc73780270fba099ec0a89f71332272c4b8840b0346394443385ef282a2284b0789dd0ede58b20f9c7dd223607ca122c5d71cf1) (ReplayFast.packedGroup 6 0x1262ed801d000a006c51a873112c900860008041003a0084042822918e1009e0478c70804300040238041003f2d745cd801d2e3601044f34001803e008c00081190002007c01180410085000600f8021004620ac000801f003a009cb0f80212cbe026a013c0212cbe000400f804102ca0fa400e819916b90006024801f004600844158001003e009c00e8a91046e176c2fe4049acbe008600f8021072601248fb819d0766012488e8041003e0124010839300d2365c2db831f12423fba034c0010042175c1f080988093008400f801d009221b4bf696371b2e03644cc4049803e01a4010800100920952034c0210082007c00e806910da5fb4b1b8d972cf501a600f802107260004020801d0092365c2db888f063e1ed47f740498726007473e80d48043008488e80210be608440008041003e078400e802306721f0424880272fda05945e98d97052616dc18f965a804f00040208ae88043007c00e8021004e5fb412a40278002010400e801f00422a1c57389810bb614542ff88f721c65feca2f8ad6803f009ca4e801f223a009a00fc0272cbe0294020801f009200744b88a79148e01a428a809d01d1029600f80011415012600f804114c9007e013949d004e012400e801b224e0f8402080031b2e175c11780010672026400f84ad11120ffcbaf85970585007e000801d0082000c00d8d970bae0f8489380990b2e00740528515139627cc444801e814b0f841348e7918a902665818389029501260008041003a006c0018d970bae2ba466889e70a2a165c0724027803a009c1458048804f012401383e10002010400e80a500360262052c7e723a21e046f286d7003a2264351869501ce14043438fa32ed90126000801d009202140a6882b004e0f845058a47013629e417b84312ebe22ec0b7885914de3b5404880a4813b175c6cb4049804e0004020801d0132006c6cb83e100020ce400e85d70186517c024809d019e071449b8ade8187175c000809b0186033a04cc0991415033e54889990b822dd2061c5d707c2000400e80c3298206ea061c00113f6261433289ca804f0074013828b004e010409080439cda010a013c027008200740cf8041003a365c0a74027808200740cf856500820074010923d0f16279c5ae8cd11932063c0be40218082058c4f34001803a00840a68119003a00840a680b9014a0084b2f8027021a0074010814d0ba202e40428001041e0ce441585ef0102033ca05809b0f2a2544bce80c3083a22e43c485bc821b0004013801d058d009e00e8021029a02e4052810d003a00840a680850672009c53a85eb0f12030a086c01d004205340428001067208c4013882b0bde030c50d878b0591009e00e8021029a174405c8085041e0ce4067881c8043009ca4e810d004e00040928021072604d206ec2fb01b904d601195db008200742db80dc80430494013802114f2009c010801d0002043451f86b714d60f8409a95db148d04d600e83b5104d04960008027021a26f44fd82fd003a00844b88393076a10ca08fc021145d0436013802121aa0b42021c7e728ca010a073cd970bae047c3f38041003a536444c83fb0a025a348b440ddb01e10ca06cc2fb06022caa056c3931375009e01394010082009c01d800107c24ffc2db801d013610c446088d5015a176c20340ad803a026c8b34027804e00041f087e700822f4c2eb801d28ca53648e8941507f602b400d83611f4a010c00e801b0bae008c4b38a3322cd02b63f391d10f0253641fd8de50dae007444c86a30d2a14043438fa322d1009e5e98001003a009c00d80ad143626641c989bb16e902b600e801b0bae0f8473e840101b2459a013cbd321aa175c00083e106720074013945f013a01240ef8b75038a32ca024c0491331009e2eb801d0136009c5ba89fb2982316a013c1df13da04ec4e54001804e162400e8001029a046401387890bd60074000814d010a0ce405680c38ba202e41078081019e502c71589512d6102b6013801d000205342e887c10c79009e000965f003a00040a680b9004e02962f7851b036e046406e40278082000400e808502da053419c85fd11ee438c2e880b9041e17bc08c8081019e502c3ca8951083a0492000c0a50002174401d8027026a090c01084230be6083c19c80410f8216249ff8491057a16dc08485391ad2279c66885d10d76007428a8601226e23f434b883b01ce53fcb18914308a608b440d83c31bcd02960208027293a3344013949d021a01045e9802102b6576c4f380a50b6e1454020815b103e124400e8a650c0223f447d883b1026214c0568c99071e069cb6f40a5903e576c2f9820f1c36029424885cf0846030c318928309ae44a412c95570d5a1a948f680651a8635a4336410d804e008416d40ad8ba2145400e94df0d761c5c34b84d7017e02b2010c01d0042006a018c01d21aa006a013c1210ba2083c02087c10f8e0074248802728021e249ff803b0b6e0c7c00c90010f561ed43d985790aee3ff47f78ff71f223fcc3a5836b0cb248146b540278242010400e8bd302da279c86a85fd11ee438c086803128ca517c0138b748063010439985190fce00c2086c041020604320b1ccd1021b0074086414f80362992090c12100022f4c00e9106824317bc020800111ee438c4f3812112260492090c0410242517c092d6af16b9))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0348051019a027402388f711f2437c42c981d16090146010806700a202740348047003a5f4c037c8f912062164461935d23ca2ba2028c01d00a25f4c03340518042008c2e880690be2027420685d9008e007447b890321be230c3e691e50d7601440378519283e097c12980bf08a245ea056d3bf08a2039a028c09d0bb2103400e88f721be1f3435d80690042008c2f88211015a54a4a0f80ff01ae01445e940d7835e1744248825f021211942e287a90a7223ca028c09d0bb2103400e88f721be1f3435d8021004601a42f881af08be507c06880471206230c8f286bf0d821f2c47c88df11ca224403389490ee2331460581690ad6505c14282f1034a1d6c16680510c3102b604e88f721be01a402380211206230c8f2806fb03a3342033c021004602742ec8069008e007403380cd1c62462c4c240678042008c04e840d0bb201a400e83b70042027420685d900d2011c00e90d913cd0086033802100d201bc04e85d9008e084400e85f101ae1fd407180ad058a28a470d8519057e2334189810281c7019c0108107013a17640348047015a038c6cb8103803a50c451f40e3813229ba056c067015a282a06bc06700421d2404e40678b2e01a4037801d003600840838d97015a0274023938700ce2a9c04c8cea804301bc0348e3112e201bc0348e31013a007400d806f270e0082037c06f01ae038c00e82f5013a1764056840d0932282a071ca6501af01bc056801d00d2011c06b80e3020e007400d8d9700d217c404e80470422195c28c86ab15d202640818cc481c70074034804701ae007404e8069008e2ba41628cbc80df02b4071809d081a17640348047003a043453283e1118e25c40f7882d0d765dd4a2e8955071a21640878a0b00de57fc537410f94e650f452d410d803a05344b84103857e2134ac980e784be094a071c103013a0074042801b1b2e01a42f885d9008e084408683e1118e27ec28c80e70d5621340c682bf01c613da086c01d010a279a081c09d003a02142ec8069008e279c4c28103134e17fa081c20907c2103447b88f91206216446197410862052421740e7803a021400d8d97130a27cc04cc01d0131035e1f08382815b047c03440a5815a33ea04ec00117b90266bf095fe80d301a459c80d7013a01a400e80a5010a08a404c8a91168e176400e918a8133035c04e8069003a02940428229168e00a420685d901322d7206bc069014a024e00e8092813b010c034cb9b003a0294042822900d2039c086809d003a040c027814d01ae042c6424103803a013c0a68085021629d204ec0a500d2039c086801d010a08a4081801d009e05342ed80d7013a321206bc01d01ad040e00e808502050436086801d010a08a4087935d0ba6322a087c01d04f1043600e80850ba629e2081c01d14de087c52840e780d2029400e80850452000453e80d7191d01a603480a501ce040c00e814d009e176c04e8afe8207039c03481028217604c10983db03964af2081c5d31605039e03480d980022c1a04cc3e1013101a62ed840b003a03640528069010a08a407381030216053400095290bd21a7445c8dc70e6e2fd2085c01d014a013c0a68085045254a48e680991909040e00e808500d2039c027814d14ea54a42f48a3f0d3a2bb2073c01d009e00a466585db003a02740a64069803a00a42ed80850452039c081806902160434645801d2f21043600e840b0bb605341f0839328ba2ac4b40410b8216174c641410b8bb600741c987d10bf901a600e85db010a29e409f8068820700a42e98cd081d300a40cf40e7803a02140738f45003a021407483e114a103a600e827681cf00747a285d314c50366052801d010a08a400080d901ca323c00e85db00020ac439b40e5803a02140008a7c81b300a40008cd4814b029458c40d784f24d7206ac5db003a073a052c0a51735030e86a8022814b0074b8d89ac813b17f42f487ce81330074870404380022de2020c00119f500ae20787bb0bb6082c00e852f1c425124b9a92cb0ee6034c0d440218ba627ea00fc0d301ae00746e088f9081e1eec2ed820b07c2459c08280030216043c95d89231002241c143844b0492201c19d802a80070f840ef4001804200040018e73008d000e0109465003a026402080950006010c5cd801f163200744258bca803f2e6c00f83ff003a02640028041012a000c6cb809d13325a844ee401f8082007404c80950006007a021c04300410276a9780208133000404c80471ce6008204cc01d00420a2c04c94650041026e2008bf514a230a4bd44099804200040208b9b0136010c04c409b8002275204ccb47003a212c63c402182060082040c6e90842542a024c01d13aa24dc5694021800200740238049010a08a45a3801d00920214114800119160074010800117360124042822900d221b42ed814d07fe010417b8099239e10c445c90e3046a034456985d10172146c36e86b10101026600e886d00022b4c00e814d0f8217bc28d89c280d30074029c08514a1012600080470092023c5a38041000201240478b9b004200742ed8069239e53044ea40498002011c58c800117360084023801d0092026449b884b17964354029409993f600045cd8021009201a46cb83ff0a1e176c00e85ff11ee438ca2382331a0a2772034c02100022e6c00e89d5126e212c56990d518f1) (q (ReplayFast.packedGroup 6 0x17f447c8859005257fc5e7409b8422106414483ef1b320f7406080af066252ec1208012811f0004034808f00d200840158bd300a2176cb218042813301a4000808f808e0264677406980060362028cd97008e000c00e85fd11f221649ae97412bfe09eca188a3a808b0f84001801d020a0e4c500402b80020074bf6802a8083000c000801d15d627a460694310042000488e90988063365c023800126ba09144b9402b813229c2014c003154d009e1f783052a1a00969c982d6803f0074010932b0035005e1c88b9e8007000c020801d011e009400b80290062473c010801f004603c40518105072217645a380ad18c9007e00b80290006023c0128031239e010400e801f0bb2100c10e9166803f00c40208017004a000c04780230142000400e8b49191a2fdc113826a802f007c0128003011e2d1c00181e1004e005c052802100460114012808f003a337c107981301362f4a013c017008a0094001808f0002008c1078021003a31c41f8830d302621140de4017814a008400080030046011466f8025011e0074013801716922c7c2ec840307c61cba00bc003011e00940108023008a337c052802700d231fc05280210006008c02286ed03c2005c160801d00560142034c001003a2fdc11381ea804f000c012808f168e011405f80a50006008c010801d004e0fc40344027804a009c00140bf804200040018025011e007463983f1061a5d344228c66815b103c010801d0bfa471c1948e5a808b00940018023011e008400e804521aa02b45a382e117e902b6000801d13ae2d2464682270602471a022c0a501460094001808f191631c45a385150ec6011464240a5804a000c04789d481470094001808f013b000464740258042000c01180a3004a000c0118021013a149c06b409d803a010400180a523ca230446a97d3013a2662052c0210002000c011802519be02740208393003a2cbc06e899a814753e4012c041000602b48f288c111aa00740008023084a0e4c01280a50bea1fec051809d18662dd2056c01d0002000c0118041084a0e4c01280a50bea1fec05680a38146388c0c29010815b000404e8b78804b007400180ad014a02740008021004a5e345bc40258002009467a40a5803a000c05280ad8bb2010415891e4814b0104001800113fa000405240a9935e0c045ed409d803a000c2ed804107260f84158945280d301a4028cbd3041e1b6c028406980420c3437681e1002e0b04000801d0056211427e40418042447458c8bc1013a000c0208bd3008b176400e81310bd2000c01184910ba20074022825f08ce04247084041803a3d12018c0c300050096001856503c20b6a001c003145d007e88e8020800701a400f80310082008400e801b004a011c00180718a22100c00e8e170eea2d42001c0030042007400d802505120fdc5a3820f0151000e02080470042007400d80250bae12545a8802100e2100c0018b168153060c1ce92c702ee080a020c021003a006c01280bf16b900c600f8021003a006c0128042803f00c4034820b008e175c010801d00360a241fb82c1000201043dd950101aa237c05486ed061202b406680df260a13bcb4385ff003e1aec32f877101a2034c47b82e721c60f24af58567110e1a340d486c5124631940c183ab235e241c1ad84fd089212fa06fc0ad008e010400e95010a16328200fc01d008e54043dd820b0bae0a0401082c1260a13bcb4385ff0cbe1dc447b90e3194257ac0d58567003e1a3444340cd815a007400d8021008e000472b8072815b007400d802100e202a60238041003a54045da80ad0082007400d8107041e008406680a92a36095a054c0210832007400d8289007617d498296870d76034405482ea819b010405680210832007420780470bae006c14482c10006165c066850b0056335a066c021003a4c14b4381710d760344bcf40ad808e010400e95010036008400080ad1966145471c8072815b0104023840f003a175c010801b0512041c01d85f5083202b490985ff2452457c47b80d10d76585c054c27304ea05e2020c021003a006c0238001008201c406681ad22a23592038c3f7041e02a2020c047003a01c406681ad1aca145402040cd800232d2038c0cd0042007400d83f7041e000406f8c8f030643e41ce807081bf000420080470bae000c67d40a981f61b6c18482890832375c0548275049e1a8c15b40cd8042000466a80bf803a395c00d40ad860a55a2034c021135a007404280ad00d205342e880b9041e447428d80f52332285cc0d8d37161d01a603480bf015a00744d6814d010a0084066851b14f2035e0e18262819b00740428403029a122453a40ad803a26b40428231015a286a05fc01d01d226b2056c01d135a013c034814d0ba2021404a802914ca4c848e68021003a441c47b80df238d01a6000801d135a021453e406786122042028c5e929d2040406b4047803a006c0428d9680432e6c0338021004601a40238211003a17c402880cd017e146407185cd30260afc5e9941f2fda034405686ab01cd038e0288021017e01a401180cd0be2019c083809d081a1764023801d0bfa5cd4b9f88f90d761dbc42c88df283e06bc9ae80d101fe038c6cb80e7803a2adc288806d05e24702071c01d12922b7c2b28afb02d2505c3fa91470746582205fc01d017e469c04e40bf8042) (ReplayFast.packedGroup 6 0x35ec5c3409d841e084458d8a31171a26bc5548b93176d026e01d82d50132084c1088413013645140ea858d0041026e1e9803b04260f1492280698f3a57ba01dc2d50132084c1e98211082600ec1d1837f07020174b24403b8132084c10881d50042164c1078195009a35e2010c21100d200ec095802081330f1420993f3000902562ae8d0107ae0f1400a8697056e16c2049d00b1d9e07a47b5408fa5c60012042c6430c921d1a039c03d08b901c61a98c810e021c4c85f406f8f92197c03787790c2e18446ba86c280df197c49f88b3124a245493586c2800300045a54069800228aa033c001178d0166401803d1a81014e0b3852f0bbe082c10c80590435014651691b6809f179c878937f21d101263e187c50c4d011e2768576808b172c9d940438176378a020c5c9291900ee0008b728063000460f402b89824ca2014cedd20b2045c79a402780023222012d291047a0efca504023800227e2010c0011761007e3a7853e803b1664002401b8002333a002c00117ad000e28d80f50bd20a5c2488b5302810006010911d003e007400d8005012a00843b68085008e008c0008309000600945ae80711331009600e801b000a27ac010400380360254023801d010a0014010876d2a02000c64c893713b9000e184806707b603aa000c01f003a006c002809500421db40018085008e175c012800116a22d7420480ce8003007400d8005012a00843b68085004a008c00f804700025404659807301f22772012c021003a006c0028289012a1db41f980010bea1fec6ec8ddd0405008e00f800300462a4400e801b000a00841848095008e000ca8080250d5644340758ade804b007400d8095008e5404002802106120214001833300ce2b7a011c0031522007c00e801b000a0254010876d000617d402380012a021feca788ade803f01a400e801b012a021400280210eda00044fe8b79126e335200dc01b0046007c3a68020803f006c0118021004a007cbc6801d009e3212012c0210046007400d814d003e0214013804f038600745a18a4f10da31b2011c01b004638c40128023003a006c0a6801f18e20384b7d4023803e2d1c00f8c8b004a008c00e840f003612240a64023803a008c0128f45003e3212011c01f003a014c00dc0230bb2006c00f8003003a076c01540238036007c0018001003a275c56a83f917ed006e012801f004600a40108d970036007452889bf1e8a0ec43558b4718ca3a1404d4023804e00c400d8029003e007401d802b0082008c0218937036a073458f4043803e31c2020ca4d036a28d200dc0290042007400d8d8b003a006c01dc029003e000c0108c710092448c5a340318006000400f8021003a275c56a8c73126e44745a44029803e008400e8027006200942ec8c8b13aa14541028bf51c7200a2018c027003e02740158c8b01f231c2015c01f13a900a688e8b46804f007c0018ad2804b027400fc021003a007c012802700561eec2ec802904120fa42fe88f711f221649ae8031061600ec20483272e6a22bc35d828326aa024a01dc01d010a284c0f7978d14b100c62ec801d0bfa23e442c935d010a00c2014c02b004e009400e801f00060084014803b07620104bc68a908083000c3be403b800638c45424029803a007c042802b0bb200a2015c027003a007c010806900564d7442c88f90bfa175469880428057007c013801d010a00840008a1d03de5e3453b4027804a007c01581070076010400e80032e9a3d140138adc8083041c01d801d010a000c505403b8bb60084160801d07d206642fe816b02c223dc47c822b054100ae00e801f010a000c00080d907d206640b28a7c804b007400f80250bb200ac2fe801d00420b0408388f711f2216476a974102d60584115935d010a286c0f7933d14e900ae00f802b007638c40018a908077008400f802b061600942ec801d07465804098402b804a176400e801f010a00a6022806f0bf9009e207801d03920532012c01d003e05340108069004a009c072402580d20fa400e801f010a0084000802b004a05940cc8043267a33d2013d35d10b223e42fe810b003a05340008b012e39009600e8085000229c453b821f267a287200fc01d003e009401385d9005217f447c885926ba176400e85fd11ee437c4b88a5d286248ec6cb8a3e8063299452e838d1c1d00a60138031003e000c00e8adf0762036a013c01f004a01a40108001003a29f465a849f2e9a06749008b78804b0084000801d0036011c01d8289220e23dc86f80250052104c0134029803a011c88388f721be009491d82711931009600e8047220e23dc86f90e3003600ec010800100520c141f78cb5288e0092014c01d008e441c48188c30002007466a8de11969007e020801f0052014400e85d90bfa23e442c935d074600844b89431221628fa028c01f005200841f48001003a29f4bf6816517a60664b218b78803f007c020c01d0082176404780510bfa23e442c935d145d01460478041008a000c574404180020074034808f00a202646cb8bd3008250f449b8b788133000400e982280a3000400e897313d20144bf6844e811f165c0184051800200744b9886d133500c6000801d011e00c42ec85fd11ee23e486f885900520144aff817e80df000c0378a068063000400e89fd00d2026401581870061023e00e808f0bb2))) (q (ReplayFast.packedGroup 6 0x76408580ec82e31874085809282df38c400287f7062e010428f97950b32187408581d91f823f4c37e8fd482db147c937938082d7178c002416999ea332c3f08cf082cf164c9d14067862e019c4d640cba3b65c346be4067800a1fe403340978a3a0012033c0050a3a059c1898067012e5acc18b80cb0a0e3a3c036816882cf001418b859900f905962238b68812f4dc4002406780ce4dc40b3816906260c5c0658165012e303a0b4c599145d059e9b88af282cb078403e806d1d150126367804882c736b40384139977e269417c8b90826b0cac09a40e582720392027c18b009d03fe07f863282131f0408440c1a6520302082c7e1053502566d180948097012c082404383f2010a0b0c0410571056e2c08750829f190c8c24049809252b200bc393002d05364408a268063172c4a9802f11e90006000803082970c6c02083208293164c303860326450506047858d0186076208ac993135d044604e8b7480e301c4640811119021be43829072805300a408a8e8c80f702342798744808f002c007807a803f13c4023854d003d04fe03c8ce1027e3fe48178713207104fe09f87050e0e3fd209fd0171fee40b43869202827713c40a140e981d2451cbf8411bacc2201415340ff83c203fa08ac11b022a3cda059c0b3283a3ba423a907a826b0e7cb96413185320ebc76240358d5600d2096c3210a860c8a074c0e9025a3e0423f8f82825b11f423d8f8a82573e4c33880a2824b068c0d08bae804f35241c2838100ca055c0eb401b80360e4c0134121a3ee0174493411f8096241408241199f2e078c7b241178b26115a071c0e3051a3272088d06d0de641ba087c7dd0f7104362e484911a59042e5ec975517950426081825e820b198c924410393f6279c3f089fc8203163400240ff84c2077456540cd9916059406640e781ce3c4437b8f1481cf1bbc3818f1681bb147c03e40db8b8e41aa067c0db0ae61bcc37c90c2817f14748d591d4816741f484384711dd9010e2ad8baa8083001428f85e301ce033c00e8315060e163402180bf01f20104046812d0222039430687b50f420e14053d1db23d5023606e8e751a563bd2020c315000a029c00e93950b26039c6f68311008203fc5174041811a11a4073878f0c460c1c6a48315000a147c05f80f90086029c00e93950b2606542c680cf06220e148ed81d700f60cc41c083cf2b9218245e08041145e36b452f80931ec23d8c7b384a3127902361838d49062a001402180e71bda164c2c680a7272a0074188846b10f2016c51780ff01660e143d0808c81ff06543da80fb8402405205fc04301ce00146f6858d0a3e0c54183861b236a02cc3da91d3127249ba059c58d0a3e02cc6a4846b10f20e1407787a11a7d02ce28f85e3235613e4306812d0f6609ba021c0e7000a37b42c9858d0a3e178c067801d062a0c1c059861b236a1924021853d08ae46ac00391db0c1a09f43da94108167164c2c6845508b65e5400391db0f6a1e841c28d4912960832053c00501ce0fcc1958593073e53ac053845b263e00f47eb40a781ce0cac1cf94eb000a164c2c683f30a3e178c9ca801d062a029c15782ab22423f5c6d686af247e28b423590c8814f0c54002851f01ce0cac1cf94eb01f2164c1f985e3272a033c053801d060e0c4402180bf0fba18243d087ab2122097c1ac95ef290202cc51696e72d4e171409e84ed04dd02fe5178ded073e164c2c6851f23a6039405f826f011b19d493e8879145a080404640bf945e0e7c19589cd24de46ac03c80ef1a9211ac33c8ce1070a527c8ed8a9f017e2f1207cc5e30f661a2406a946e81db3e740768ece81e74ce403440f18af63632076c1e31ed503ae7cd81e31ed102ce00e8a2d060e02cc094917301d60e12039d32506be192403940eb9a922532074ce9d1d4211e475140e7800a007451780cf06220bb49ca858d176a2f041c88aa707ca2c646158bd281cb04b4931864124dd038e14681a116c5033e00280cf003a38d41fd96612f9a03cc2f882ed272a163428f8e7f128247ac306813d0fba02441368aa681c3297c06fcf691ece11fc74c40bb88f6405a020c0bb22fe010409e85bb09e1037673a80dd08f611b478140dd9df211d484940dba18e431438290b881b3165400240d78b8e001206ac5ad2545034e2e48daf274e16d49d240cf86222f02066cc8b02d22be2061c3f110e10306b55824a817f150410b816722e642447b840af8fee37ea056c5e1081e559411940a58b924efa051cf931d5e07a47a940a1984a33ec34c8ce4813b40a45b2409b956a3a6c57840998346069c5a7403b9b0e078c6ce40358a461d1a010c0210132084c1e28211082600ec2ce80ed136e157421c8035145e01a41d181d480d335e468481e31b2500ee01083c5082610e4010821300760ccc6a9973a8077008400a86970132084c10783a90076001cb86825d0322184c4bb899d12c226840b28d4d1e3900ee010809907ae084c2dc85bf042a08442098013012a139427482e31d020dd42c280191b86364c2b48bd2804300ec1d4810101320c2c16a83050076104c16c809b0042084c1e283d3042a01a400940218b7245143ed82110426075405080210fee0272050c3c5041e0f4c8df409d842202744b680a10146025c4c489a31af627da051c20f042229fc54d8d7b154502861088b0916fe) (q (ReplayFast.packedGroup 6 0x154c027405780ea015c44e954f12a501d62f39291047a01541df8074834b023c5e0419ba72a26b20ccc04102890636289850719c105e60bc905e815302a484e41799dc611c483141718c16039205cc0410c9d022e05c808b0083010409bc10117a504ce76384791d9904a675184731d3d0416094810508f611e47774129a0fa3bb423e908a820b3ba423f907e813740b407584750afa408a02ccfbf08f63eda020c1710082061c0bc8005025201642c9809b16d214bc08284bb0227111c58941058b262a4404dd71710ca2164553957f179d016600297f70083061c020800505da06340cc805902e2026cb8b8b8b0b96434487183e3026e22e4b5d87dd23a5016608280050b2601040cc80590c3a061c0c681a30aca05e408981e11f3a476c79991730125044e0c381e102f20014022969302f63e745e88182820b0014020819900b218740c3818d034615940f081790266434404d80a71f39026e02c819b031a061c02081710142026cb8b8b8b10ca438c42c88b926960414670405980b22f040028199022606340c3804105da5c5cb4b90e311725aec3ee85e31b5d067e3db87fc833700142f287e91b5e05c402081990c3a067c2b28179030e07840028ded03b200d40c681a305da066c7ce419f800a172c86881372585066eb8b886510b25a5c04d8c2b2afe0e44654419985da061c0c68005008201645e091cd2e2e30ac8718391072622e46328c8b17ea37b40828c8e83231f845bc418f88e23eea0c6c179163104a624880050bc61494bca87350e52378c09484fa8317062c23684751dfd062e783847b212d061e00e8a2e830b106448493eb237105fe0bf908c83073b3c80c84712049060676b901f08e240aa0bfcef108f642020bcc0050bce05e4294895682fb3b44813847708e240ec80d85932da105e602c911d029505d628f80048137026c55b869915e505c602c8bc0827b429443c8fc0824b407c81b846d2055042e9948e1d028903de6ff85832ef50396b6e80e5202e11b481140e588f211cc80940c1a11641f42379086816b45e43dc40a99e1a11c4854408b8a4a17242c98085a81646648c2814480f703dc33090492a7d00a688e80b51781005600e817102ea28bc0368ec5002a141c014401580f6007400a8a2f00da05d465e80850956214454f4029803a05c401482dd145d021601a8bce80f700741d7800502e200a409e8015145e0bb4024806d29363b2c022858d0a0e51040718eae80931ed425440358b260012014c0050b26007401483af000a0054517806d02ea05c401a804906020bec03d87f31dae109c428808186721edc3d387b10c0e00647698ecd0c5a13fc4889133049a3afc1a59135069e558c21a8a9e80f7007400a8a2f00920c0401a800500da05c4176810b024a338414480c10102111c100860b1dfd012601a801d002a28bc036817105da025c08580c12ac62ee201ac0050a3a0392014c01d145e01b40ba81711d8900560028517002a042c09282890b920bb4ae292c30b1a02a45e9401582e20bb4291813d002a13cc3f9858d1ae500562c981070b1a2f4c1768171006a267c291813d0fe602140248175002a00a4905807b0e36083200ac171027a1f0c3f982ed0d2e0054083899f02ea00741d787b70e8a023404582df2916526490b8f7307be05e45dd8a27175a38ec54e417985f62f3c0e98b7f1c76287a024c2ed020e00d44cf87f32add00d60b88523027a05d400e82ed00920ebc3f9858d006a0a7c0bb40498fe601220bbd005200e11d4762404985da148cbb786bb006a19ac0b8813d003a16343f78bd302f201b40be81771a1201220bbc1070b1a2f4c03681710a4604f40ba817702fe069c5d6417f8f6e3ac20bec06d0d7605d40b8810705ea34240248b8f034e07c442790e321be5c5c0d98b9d1a6a5a32024c2df009105e65139671144a1fb46928a310942283a042c8cd122e02120bac175178105de2c68037139105d600e8a2f08520c04002817100da0e445d987f31dad05360a68017802e05ce0a68bad071e2e82042c07b0e8a021436a4171820e05be00e807c82db448400240a98402041cb99830101522ecca808b16827b0bb43b041399dfa11b4782412fa136429c2388f0a813f499404f4125820e233c09c410b82160bfc1808b80821705cc5df40f99d5e15a476440e597760c045e640cf9bc6001204fc909070902762c8853c80f3403476881e71f3d0166020809d062e001428f858d0fee164c06a859927b25e549c080e519c2187451780cf027a463c0948059019a0ea4b6a807880b3033c002809d0a3e1fdc06a80410b1a4f64bca938101ca04f48c78129062e164c610861d19c203e402c8f1b013e2a9207cc07919c1033e0208317013a00143fb85930a3e1634bca93810c3a33848d589cd0a7a01e204ec0050fee0c5c0208e310216147cbca93810b1a187404e80f902da46ac14f80cf024a594a07cc00500820c5c28f87f7025e4f64bca93810b1a03940b7830b236a03e422a808d027b19d4279846b2e3e04f20b7c599145e1fc448f87a7032a05c2085c0050fee5e5408541258dfa1c3c38490be82170c5c0208e31000a1fdc09793d9270216342cc80e5145e042c1f6865d07525b5421e83c9162a04943d787d8824b001428f87f727021634072808d24fa04940b7410b945e18740ca81710746) (ReplayFast.packedGroup 6 0x136c2af40ed823e15f40f7931701da02720f7c11f0ae2349c6e6810c823f349c6e681ef12123b6c6938dcd226a4c5c29e8ed91d4a035c2ac854b02d613c478985c51d2a0944275886f023e3c4209ecdcd08fe40640f981f5121207c489a93170a7a035c2ac854b03ee3e340f1813c83ef05ac26d81ca827b11fc22f8dcd1cc6414c7ed90b5027a13c412886751e9e21bc859890523f507c66e681f083eb07cc23f857d03ea046c81741f5a62e03b20f9c47f1b9a027408d8e6303e615c408641f39b9a02740f8c11b1cc607be06c854b02190366067810d0072116c30f861b1cce14fa04eca2f01b202720f6c0f7028a477c26d81cb145e03648c8408580b60212094c1291d4107ae02091f8827305d403e412f825e04e423d84752129077e223804e83bb11dc2398ea083ab42ac23f8f0683a7035c06e932883a307540e881d283b7035c0a2854b039507560ea81d120d907560e890c30dfe42fa0e9c1d3218e1bec83b41d38e221bdc83941d183a2074c377870720f1074e0e890c50dea41c20e8c6f10e161c0c83741cfa322072a0e6c4291fed072e2e280b9878e02e20e3cf99038e3e5a0e4c4471699071e2368f9481e703cc517402fa65e3434017841b038e20820e2d007201211e480141719d6e3acc23c8eb88063133467f800b006105660ac817080c304b4030417189ca15fc486406180c205bc0308049020e00d43d996ab2d6901860ba80411b5a05c4080846b00b601840a14171838a1ecc0b841c5805248ca0e1c041251a0a7c0a140a599c2111c6754005814a001200bc017000905f60be800482e305c4002416782ce0012040c081000905060a08004806300c40024149829200120e0d2ab000906fe3278004837b463c00240db81b60012086c10d0009045e08b8004817f02fc00240af815e0012061c0c30009034e069800481ab035400241bb854e00120dbcd23000906d66a080048367088c00241b1a7b200120d7d2c3000906b625480048357083400241a98566001201bc037000906966f68004833b5e54002419ba6be00120c8d78300090636917800483174e040024189a2da00120bdc953000905ce8ea800482a7181400241458c06001209fc587000904c62c78004825b1fcc00241238bce001208ec5230009046e28b8004822b1fdc00241098c1a0012083c60b000903f6304800481ef181c00240f58b96001206ec5c900090346042805b01a1021600285250162021489080d1024e0372001c0050a4a02c42f185c9008203d40018dd481bb49f4917408b81160012068c0050b92502c09382b2810b001429285c90082178c06882b3024e26dc6ac808481a300142f1805b0c8a34a46ac40bd89a604fa05cc0050b32037400280bd0b3202e451740bd800a182c2d791d5000a163430583cf0f8202f40848bd326de10f43d38115003102f612f83cf0f82010421f8200817301b468540b78b8a153c07e40b1800a097c3ee9788815b4e7400240a9a3a60012048c6290009023e5ae819116e901260c6804913d902268698004810f1e14b12407ba28e001c9524075ada200a60208033005101ce2368eb480d7015c0838005003a28bc0808bd300d6068c03e81411d5d01ae002801d0202019c517810717a6168c02b808f00fa1fdc061814100e601ac3d28b511d762c6a039c073106e3af2039c59316d22d4458b86f702a62c6a035c8371d71015e0368186809f14bc25d40498a0a06344fd4045831602a2014c039028900960d180ac80471edc762401b808201fa00bc0672209005648480f6800300142a2801d000a00040228017000201140c4817b1a360fd49a08a2f0036008c01297eb2ae2150c047944100c600a400a96f51e8234ec7f2402980ae3b0c0368074804b006c00080450312346c1fa93410b96023c107806b004a0324a9f8db7011215e2011c0011a36012400d805707ea4d0401180250b1a54fa011c045069e0d1c1a8818902f64c3c1fa93410bce5fac83290db00e614746ad96f704dd006e00d80230a3a0122011c5e700020fd49a0804502f6023c0c48d1b003601ec18c97eb2aba0aa402b930f179628bc03a96f3235201b4ab18bce802f0104681811a800328bc0278001000a01b400b401b811e04b200bc10700ae179c047802901223b0c05c841b0532360c04390f1047a0f041108323007203440ce811d1072214c0f8838b024500060278a2f011e00040118041002e006c0d54017816201040478087075e005c7f740238002013c0478023016e02f49db81ac824750f42e597bd011e1fcc9f584a904de4c1c76181e91ebd02de01185cb009e021c03a95ed004a41a46ef823f0a6646c421a40758336008a000c001135901ae4cf90692fa9000603a806b05da013c05b82a7223a000203ac04f145e01d405b911d0246000600081a4824702c404785cb010e06a405cc3af002e3b1203aca2f011e008c02b807507ee360c098967302e501d60478074809f023c05c800521a601d4027800521a602e404781ad024614044b141ad86461dda091c1230a3a3fd2091d0d3011e5bfa027c00512a64d041df90d3017200940a8804f0bce172c96480d1033a057402b8a2f011e00a40368e8b1d8e07b442a883b024612945e540b9817200120d5cfef2cc20eba0d4c1ff047e4a440fa843480eb44744cf40258b96179c012404fa286)))) (q (q (ReplayFast.packedGroup 6 0x1ca03fc1e700fd01ae0c48067022a006c0b780172c9a013400e8101145e00d498f80870f4a48b40cf819b1eae2f4c035809d05461044055409d9eaa11d474b4087806a4c7c08a801b02de005c026801d020228bc01b8083807a158422d87b90106030c4c686b4810706548cb83ed2a3d01ee00396d1003606d40c6807b2e1a57dc1bb407f8ad2079474f406b819a144c13d4017822a007400b807f008201f200bc01d0282013408a8101006a035400b807f010e01040ca80db01ba042409181d926de0fbc065816d02761352026c11502ea005c03f809d07de0c7488e804c80cb3d8c7b284711d310136080806b003a07648ed809d078a0efc1e08141006a021c0ca813901ee0514517804d07021e940ad81cb00ca12cc08b404d813a0fbc0358087020200748ed825d002e05d408a807f063a050406581d917a600d40ca813900ba28bc1be930904e6252c0eb8147009a1ebcb688e650096297c7ad88ef1d223b4c7538e9f1d123aac74e874b0cbe1a2c23080832f5501360358101003a00d408a813900ba0134137409d80d60454080801d087a4dbc20a81d8810f0454080801d015e19740ec406b82ea007403e811500fe05d4043806b1359021e08a801d020228bc0958035032a05d45e9865d2c9a26b403682a31d5d0196095826f00bb02e499c809c806f00dc013404da3b607641be90ed0f7100de01b8f5703c607a423a8faa80873ae42398eb6806f009c7758f5703ca3ae42398eb4800304040004027825203a47c484751f15000600e8a2f006a0004026804300ba05ec013801d010e0e8c5e9925d026a1b4c3da8179073e01941008a5f006e055c094405d800204d4369803501620172043c0b1006a04d43698001010e017699481d302d606a402e813c810f00d400e8001009a010c92e817b012a00dc0434095945e5b540704037825a035406e803709aa476c0b3408780024974013804d006a010c09a801d01621b4c06d814302a606a406781b500ba02544a191db096e106c04391908287067406d413d807212e422d944b0c3e00fa09ac01d006a0004053804d0086009c92e81350f6a04b40d580db945e012406d8eca826b00d400080a701aa04d209dc167227204f209ac16b09e9010e98f804307b20fd409a40ef8b8a492c0ad87b881d304a40ee847f1f0d029e97391df0a7a2e0c0c6919101ba02c42784065834a0136080804d000200d400e8e7f08ae4e8c067404d800200d401c932908b6187c8c880b10202013426481230371013610881b8804f000492e8035033200e422d861f23224ca4020814301620174a25810c800300d40008041014e02342be85832e1e477c3698065121205ac0dd8b950c364644172814b003a46dc07480271e661ed4077804c804f01040dd8027079e04340a880fd027505460208a8d1b5a07445ec414b814e02342be8001008206ec0dc40a7800201040fd91e9005a06fc0fd80a70afa0392000d163006a02342be858323be24245ca9191000202c40864001811a15f4369814b2d6a00740248001006a28bc096874517a6019c0a885071795055e0368151935226948f8804f12ed052e01a808d0afa01940a581fd236e1ed4799815101d101be37b806e82a302a407a804c829702342be803523be46444848583172a02c4086814b002e0124b5a414b811a05440b881bd02ae15f4369818502961d4c096926f015105c6046857d02e10546046857d037a05440b8c01d17a10546032857d02a205c407441bd811a15f40dcc01d03b105c60ab8151001600442be80351212160c0b586d3056a06e49f592d1145e0efc93780ad0212424452f405982e2016423e847f1f6901ce0398eb281775ad423f80ba832311d423b8fbe83073b342398ec882f3060c0ea817908ea3c3a0c1d0b1215211dc786417988e6075209ed1db02460422060c13d018103b60ba804101da05e20afc1750082057a0bfc5691e0104f609e846d08f242220acc35b06ba0fcc99b413f82ea00a422d413da0fe11cc83d4131824e06f208fd27d0e8903be0ba80f5021103b6076846d08f63b82076cedf08ea4172001c0ef0005036e7b381e9200d024e02081ba8097012c767809301b5015e05c80f7028a4c5c01e855b098212cc91b81cb0c3e015c0aa81310a7d036e81284772071024e049804b0305024e916801d0f6e024c51740d78c86046c22a407981ee05142e281db2ffa187c22a4057807a055447a96e68097012c02b80791d9d027607b806503da07dc0f0815880f311f481c40579d9e027402b8078813b041c04e4079a086027427180d7009605d4222807b13da111c01a920f003a1edc3d289f5145e096c03c40d78f4a06ca04ececf009611ec817409b8f6602a203dc0dd02364efa025cdcd027a01ec025800582360014248816b01ba35642bb80d8809704f4025807b9ce238f43218e58809704f404d9019013a37340f7913509ca138c484853d00f6047c025409d9b9a136c0c8409b813603b409e909f241e3ee400e8a2f03ce1edc0bf409b82d603b409e8dcd027e035c06d880322b2026c04e40d79b9a14f406b91e0827f44d409e84ed09d604fc484853d00f6156498b804ba09a3d4485f905721823e3c02590eb04a104fe076813d08ca21e409f9317013a45647c781e31f9504f609e80ed81da3bea0f7c84302d6136c2a8411f82d6) (q (ReplayFast.packedGroup 6 0xfc01b84791f523f3c7e683690f9232ac2238ca2806f3efc7d38fc31f8e0da4037402f806e00bc7e3403f9f9211e47e840378f5601840178fbf1f8a3f0c7e0862f0e96519a017c4791f3500a60018f94804700a40118003038e00745178101006e00fc023802f17a600d40d18b69009e2a42017c047007e00bc3d28023003a28bc0018035026e010c02285570329011e0808047006a339c2238cdc808f007451780350346069c028804503922da2022c02f0012000c00e8a2f00521e943d98037008e02cc022812f03ce10a42b480ed00423c02023c02f003a00fc3d287af0046002401a804725ba56a400c83c90ad205640a6900480a3007451781a30046196c01a811316d100fe01787b3005200745178101006a06b45e981a316d2044c0178029003a28bc01180030f4a04045e987b3035a00d40d18b69034e00fc5a84043808615a483d81e51efd010e84181e51f0900fe2978681070a0a4401f854711c6234402192610159010e059812f03ce15a4242403f82ba02b201bc10117a600740118037001228bc0d3812327f2326201bc01d145e002401b81a316b900de0048101199500be014800301c900a60ba801d000600a403e826e805304040ba8bd3003a28bc01487a5003215a480281e700fa3b22014c1750046000c00e8f951f2e11c40624023806a00740808023007e000c014802f04de1e9400c81070302025c01b804b0086137c26e92070366001c0be87c90de233ea021c029012e00d400e8101004600fc001802f04de02e401c403f8422083c02840399a7a052201bc0b9020218fc9a486af0d220522011c023003a000c5178029005e09bc3d7810117a601940f48ed31d923b1c23080970f4a00643a583410c7224ec4068933120a007451781e912fa468475f91571d81008e0018029005e09bc801900508e2008a017c01d027100a600e803700fa00dc0808029265e048c0174029808200dc00e8a2f0006002401a802901821ecc97e8039033e05ec01f80ff047240142fb8d8508da401a01fcf7b1eee11b47bc4029808200dc01f8ff50006002400e803501ca3d9c3d992fd007204940cf817b005100fe01b80030012007401a80e502be1ecc97e8039024a067c0bd842901fe3d942368f6280731ecc06a8130806f000c04687b3008a02cc0048037007e00e405f403f803a28bc0048101006a036c024803f034a0b74081403f9cfe07640d691728073000c046866b001202cc3d980450f5e00dc3d2801d145e00e4010804901521b342d588328073000c912403781da10a45e04029885203fa010c4af0a0e5bd200bc0431d6900560c88fbd08fe3eea001c0170202007401a800300ae0054010811b145e38740954021817203dc0a291db08b6115c30f84b3007d005600180b901ee05140838017020200d400a841b047a242c0108029096603ba014c0b909be01e2010c03501ad0056001803501ae00740018175028a005400b80570202008473f812b145d008600180f7020e040400e803508b643b422b87b909661ad46e591f702420cda00ac0332141000e01a8003036e022c01a80030036116c30f81b70162005c080801d0042054c014800f00ee06d400a803500365b44876801d0202005c05881b708b6187c01496c7001e03d425c813d016e00dc5174029803603d447a853f099100860488002803700e401e817a8007005401a931f00120074001812d01aa006c3d787a5029e5b448ac922d033e05dc01c80dd029a042426a85b30eae232a00dc003025a007401a801b006600f40ce80948037000c096802080070074001810117a6005401487b30f42000400c801b0ad24084811804908fe3b24019804da5ae06a2014c01d00060084019803d0285008601a819d08ad007e51781a3011d006e7cb8f9b08e63e62001c0350082042c06e80a9008200d408580dd035e00a49d190ed263e058409f80750162005c00a8009003a04b40a98a2f000601c4610829d09925b9c1ae801a800746d400181a88037322c066963519a1005e00b8213079a0f4c10880350012040400e81a50036476c0eb96d108ae018c1c080010f4204741008dd8803700741568015006a47f400d8d2900d228ba00dc00700be06a422b401582020074484801507a60f3499c837f002d005600a8101006a14f400d800723ea5b449d187b91fba036200dc015020200d429e80dd228e11ac93e86230c3606346de91ff09e2097c6dd810e802f00d498f801d055a0f141e98357001205346dc4015820200d429e87a103390026080801d006a28bc08a80172c9a006c0358067009a4c7c29e807b033600243dc835d002a03c452f95cb000e4e8c0398d7701b1002629e80dd23ea43b4326927d001636ec0c6801f00420022026c067022a006c0b78017009a01cc02c407b80ce0454080801d006a4c7c041406780d606240338115003605bc00b804d003a040451780350f4a0a7c8a38d6700f60244516407b8036066c7ab807b009101ce00b964d003a04045178bd305460056080806b121206240338115003605bc00b804d003a28bc01a8411018600541c2837f23fa06541ea83311eae4f6c086804880d7045400d816f002e5934026801d020228bc01a806b011a1e940978bd300fe01cc15180c306cd01ce0398fb5031e3ada039c07308ea11ec7d9407f81663d5c03f809d03d2) (ReplayFast.packedGroup 5 0x4400e80030052004c0fb8155005e031c007846b09ca025c27187b50f6e36b4018400d81ee002401a801d0202000c014811b028a002c00981f709ca025c27181750f6a1edcb48853f001a187c312802b005e031c357803183a23c644fd402fa46a03240bd402b820200d407b8009003a000c014811b028a002c00981f70a7e189430f9691001a025c27181750f6a1edc0c981970d5e085c1fa81d1294626ac5e682950101004e10a820f042603cc51680128017025c26d811b02ea002c003969108d6072c30d86212d3e0ccc359402981ee05d40f58387099a188c00585c3004714fc0fb400982ea000c3db801d001205bc13782ad00ad00260ba801d00fa002400187a700321edc080801d17a603e4517811908ee03aa004c17500061edc080801d006a05bc137802307460022011c0f7028a39fc0ec845b08ae084430f84b3039d00260ba803500061edc0b7826f005605ec3da801d034a0e7c04b80fb145d000e004811b0012000c3d9819c8007000c011800100b200dc0c340238046016c00480550351008e00e80090006040401180d12a9d008e00480dd000645ea010c05b010a553c0b6400980060024080801d006a28bc011802f005200c407b80fd004200dc932805b013e49f491881c503ca3d8c0f2801906d61c9c01c8479206e01bc81840399ed240fc90e8041039900de08281e702663b2a018c03f005e00a4011801d145e00240808035008600c40228039006d00c6517817517a6069c0d1805b013e00c4272928716d2038c12381df150900de021802f0052008c00e8a2f025600dc022cdb903ce3422021c0430f4202a2021c045013600bc01481010046242400e8a2f000600d40218047012600bc001801d145e00a408281e700923b2a023c10503ce0e14071804f0a0a2f4c77b81a302c9010e0808023121200bc1c28045013600fc014801d145e000c01a804701c6013c02880410085014602d927d02c60e1a027c099195a06845b64047870e188c0b5821104765f3427888d725ad0116096817280872f4c0d18acf16d2141c719401f803e05a201fc0b9016100be011801d00ba483c0004029804600745178101006a00a4017928d228e0084021803f041e28b405140438172367c23d8d068043040401189090f4a0e148a3928d003a28bc004803501ea03dc51681c31f2600847ab403f805e1ecc0b581090073008c080928d003a28bc09584db012e00e2017c023003a28bc001802f00b204ac6c98037817203dc0a28107020200d426d81f7029205549ed80b4805f007409c802302020e1c32a805b24fa027c9328029121200bc7d684791f5d00be0d98035005e))) (q (ReplayFast.packedGroup 4 0xe8c15188ac802f297c00f96a92825005600a80168047003c00480030f6e00d432380e4801f002400187b5006a008c012816f0052003c0698e1c801f000c3db800f00570024072402980061edc0078023001200cc07240258046000c3db800f001200d4016802501ba00a400187b5031500a600e804c804b387407240238012003c00187b7011a00d4006932903320124b5b400f801e061c00480030f6a1edc080801d006a02c401280290a7a008c06c82ad00d100a602580d52d6a0704384804919c201040dd81b1014a33c46758b0316ea36fc029402583d6191402d80bd24fa02a4aa7812724dd008e36980a680270ab499c803a802314f46908d1f01b1003e00480030f6a1edc0808035001e40dc81f847908fe407c3228ed6801f002400187b50f6e40dc81f84732055003606e800b8012000c3da80a8801300d400e81010006002401480f70236025c005800d00220abc9a48dad011211ac516800f01e6008a008c035003a040400180090052012c0ba87b10f4e138c51784e512121ed43db801911de3b047668ed31da23a4c33380e70c561d2c34582cb1bd1003600187a70012138c0d9801d00ba1394943811b145e025c01a8101005205d41c58bd30c3a012c050977f022201b4012400b82ea00d4080814501ee0024005811b001a) (q (ReplayFast.packedGroup 3 0x2400187b50f6e00d400280010016060c23a847f2045002e01a8101001a14f2000c187006a000c3db87b50012001c0028001033a200a002c1eb0c8e1d1a000c00900061edc06f800900061e9c3db8101003a00d40058bd300020054007853d0022004c00240159a42078c6cf400f803200540f1817e801700d489c800a800f002400187b70202007401a800f002e001c9d1801b003f5ad405d813280370e1c0108dac800f040400187b5000e11ac0ce8dac802f003c0c3800900061ed43db8035004602349d1913900360424091800900061edc046803d004e00d498f87b502f21ec43d38101003a476c00a80170752) (ReplayFast.packedGroup 1 0x70202000400480030f6e1ed4002801f03d6016c08f400580061edc0158001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39489 : (runProg 6 (evenMask 217) (s39489,get4 s39489 0) p39489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h46 h62 h80 h84 h100 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have u36 := (R (R (R (R (R Z5380 u20 20) u62 62) u84 84) u100 100) u126 126)
  have good : Claims4 f s39489 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R (R Z7433 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u108 Z606 108),(R (R Z4905 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1556 29),Z5453,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),Z6426,(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩⟩,⟨⟨Z194,Z3503,Z7692,Z194⟩,⟨(R Z988 u81 81),Z5058,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u36 Z1839 36) u44 44),Z5637,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2628,Z6690,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z345 103),Z3763,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1221,Z5182,Z1221,Z1221⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨Z2850,Z6848,Z2850,Z2850⟩⟩,⟨⟨Z496,Z4757,Z496,Z496⟩,⟨Z1408,(R (R Z5316 u20 20) u84 84),Z1408,Z1408⟩,⟨Z2231,Z6194,Z2231,Z2231⟩,⟨(R u124 Z3026 124),Z7249,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R (R Z7453 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z714,(R (R Z4938 u20 20) u84 84),Z714,Z714⟩,⟨(R u93 Z1594 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6494,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3575,Z7758,Z268⟩,⟨Z1116,(R (R Z5081 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1934,(R (R Z5678 u62 62) u126 126),Z1934,Z1934⟩,⟨Z2763,Z6756,Z2763,Z2763⟩⟩,⟨⟨(R Z377 u16 16),Z3818,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1252 u84 84),Z5210,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2066 103),Z6000,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2871,(R (R Z6932 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z518,(R (R Z4786 u20 20) u84 84),Z518,Z518⟩,⟨Z1445,(R (R Z5341 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u45 Z2305 45),Z6272,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7304 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3413,(R (R Z7481 u16 16) u80 80),Z88⟩,⟨Z776,Z4965,Z776,Z776⟩,⟨(R Z1657 u80 80),Z5535,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3618,Z7834,Z292⟩,⟨Z1148,Z5109,Z1148,Z1148⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨Z2805,(R (R Z6780 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R Z403 u80 80),Z3854,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1323,Z5238,Z1323,Z1323⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨Z2889,(R (R Z7071 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z545,Z4814,Z545,Z545⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7372,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,Z7646,(R u65 Z127 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5005,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u36 Z1774 36),Z5587,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2587 49),Z6608,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3710,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1195,Z5137,Z1195,Z1195⟩,⟨(R u103 Z2008 103),(R (R Z5812 u62 62) u126 126),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2829 103),Z6820,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z465,(R (R Z4735 u20 20) u84 84),Z465,Z465⟩,⟨Z1359,Z5278,Z1359,Z1359⟩,⟨Z2182,Z6118,Z2182,Z2182⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7191 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z565,Z4850,Z565,Z565⟩,⟨(R u29 Z1501 29),Z5420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z6360,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3273,(R (R Z7410 u16 16) u80 80),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R Z7438 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4917,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5460,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2473 108),Z6436,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,Z7699,(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5064,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R (R Z5645 u62 62) u126 126),Z1871,Z1871⟩,⟨(R (R Z2677 u84 84) u100 100),Z6714,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨Z1231,(R (R Z5193 u20 20) u84 84),Z1231,Z1231⟩,⟨Z2044,(R (R Z5970 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2854,Z6857,Z2854,Z2854⟩⟩,⟨⟨Z502,(R (R Z4768 u20 20) u84 84),Z502,Z502⟩,⟨Z1412,(R (R Z5323 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6204,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3031 124),Z7259,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R (R Z7459 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z720 u80 80),(R (R Z4943 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1624,Z5512,Z1624,Z1624⟩,⟨Z2522,Z6504,Z2522,Z2522⟩⟩,⟨⟨Z277,Z3582,Z7775,Z277⟩,⟨Z1133,(R (R Z5087 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1943,(R (R Z5691 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2773,Z6761,Z2773,Z2773⟩⟩,⟨⟨Z382,Z3824,Z382,Z382⟩,⟨(R Z1278 u17 17),Z5216,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨Z2875,(R (R Z6938 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z524,(R (R Z4792 u20 20) u84 84),Z524,Z524⟩,⟨(R u124 Z1452 124),(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3089 124),Z7326,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3424,(R (R Z7486 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z903,Z4978,Z903,Z903⟩,⟨Z1729,Z5541,Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6566,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z3641,Z296,Z296⟩,⟨Z1158,Z5115,Z1158,Z1158⟩,⟨Z1968,Z5739,Z1968,Z1968⟩,⟨(R Z2812 u39 39),(R (R Z6784 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨(R (R Z2159 u44 44) u46 46),Z6078,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2893,Z7099,Z2893,Z2893⟩⟩,⟨⟨Z551,Z4822,Z551,Z551⟩,⟨(R u93 Z1489 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3216,Z7376,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z139,Z3464,Z7662,Z139⟩,⟨(R (R Z957 u17 17) u20 20),Z5025,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u103 Z1810 103),Z5599,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),Z6618,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3719,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1199,(R (R Z5146 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u103 Z2013 103),Z5842,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2833 103),Z6829,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z475,Z4740,Z475,Z475⟩,⟨Z1369,(R (R Z5296 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨(R u124 Z2987 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z579,Z4858,Z579,Z579⟩,⟨(R u29 Z1506 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6378,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3296 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,(R (R Z7443 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4923,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5480,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6458,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3536,Z7733,Z247⟩,⟨(R u93 Z1083 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5654,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),Z6731,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z3794,Z360,Z360⟩,⟨Z1241,(R (R Z5197 u20 20) u84 84),Z1241,Z1241⟩,⟨(R u36 Z2048 36),Z5982,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2858,Z6874,Z2858,Z2858⟩⟩,⟨⟨Z506,Z4773,Z506,Z506⟩,⟨Z1419,(R (R Z5329 u20 20) u84 84),Z1419,Z1419⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6224,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3035 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R (R Z7464 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z746 u16 16),(R (R Z4951 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1630 u16 16),Z5521,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2526 49),Z6534,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z284,Z3591,Z7807,Z284⟩,⟨Z1139,Z5091,Z1139,Z1139⟩,⟨(R Z1950 u46 46),Z5697,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2782 u126 126),Z6768,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z389,Z3830,Z389,Z389⟩,⟨(R u93 Z1292 93),Z5223,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2107 u33 33),Z6024,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2879,(R (R Z6945 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z536,Z4799,Z536,Z536⟩,⟨(R u29 Z1468 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R (R Z6301 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7352,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,Z7577,(R u1 Z103 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4989 u62 62) u126 126),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1756,Z5566,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨Z1172,Z5123,Z1172,Z1172⟩,⟨Z1972,(R (R Z5748 u62 62) u126 126),Z1972,Z1972⟩,⟨Z2818,(R (R Z6789 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R Z5256 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2170,Z6086,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z7158,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4827,Z557,Z557⟩,⟨(R u93 Z1493 93),(R (R Z5402 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3242,Z7387,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z172,Z3489,Z7677,Z172⟩,⟨(R Z962 u17 17),Z5041,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u36 Z1822 36),(R (R Z5606 u62 62) u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨Z1204,Z5161,Z1204,Z1204⟩,⟨(R u103 Z2021 103),(R (R Z5858 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2842,Z6834,Z2842,Z2842⟩⟩,⟨⟨Z480,(R (R Z4749 u62 62) u126 126),Z480,Z480⟩,⟨Z1380,Z5302,Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z6152,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3011,(R (R Z7201 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4885,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1529 93),Z5436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6392,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3300,(R (R Z7424 u16 16) u80 80),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3341,(R (R Z7448 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4933,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),Z5493,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6472,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z262,Z3546,Z7742,Z262⟩,⟨Z1107,(R (R Z5075 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5661 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R (R Z6749 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z369,Z3811,Z369,Z369⟩,⟨(R Z1248 u84 84),(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2059 103),Z5992,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2865,(R (R Z6886 u16 16) u80 80),Z2865,Z2865⟩⟩,⟨⟨Z510,(R (R Z4782 u62 62) u126 126),Z510,Z510⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5336 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6256,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3051,(R (R Z7299 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,(R (R Z7474 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4955,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1653 u80 80),Z5528,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),Z6546,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,Z3614,Z7814,Z288⟩,⟨Z1144,Z5101,Z1144,Z1144⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨(R Z2786 u126 126),Z6773,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z398,Z3847,Z398,Z398⟩,⟨Z1307,(R (R Z5233 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6038,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2885,Z6991,Z2885,Z2885⟩⟩,⟨⟨Z541,Z4806,Z541,Z541⟩,⟨(R u29 Z1472 29),(R (R Z5364 u20 20) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3100 124),Z7357,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,Z7635,(R u65 Z117 65)⟩,⟨Z928,Z4996,Z928,Z928⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z5575 u62 62) u126 126),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u49 Z2577 49),Z6588,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z306,Z3677,Z306,Z306⟩,⟨Z1184,Z5129,Z1184,Z1184⟩,⟨Z1976,(R (R Z5800 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2822,Z6801,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5262,Z1355,Z1355⟩,⟨(R u108 Z2176 108),Z6102,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2946,Z7187,Z2946,Z2946⟩⟩,⟨⟨Z561,Z4838,Z561,Z561⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R (R Z6346 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,(R (R Z7400 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3496,Z7684,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5052 u62 62) u126 126),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u36 Z1830 36),(R (R Z5623 u62 62) u126 126),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3759,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1211,Z5174,Z1211,Z1211⟩,⟨(R u103 Z2026 103),(R (R Z5868 u62 62) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2846,Z6842,Z2846,Z2846⟩⟩,⟨⟨Z489,Z4753,Z489,Z489⟩,⟨Z1396,(R (R Z5312 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u108 Z2222 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3021 u60 60),Z7239,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4896 u62 62) u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1552 u126 126),Z5443,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2456 u44 44) u46 46),Z6412,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3310,(R (R Z7429 u16 16) u80 80),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R (R Z7434 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u108 Z607 108),Z4907,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1557 29),Z5455,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2466 108),Z6428,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,Z7695,(R u1 Z195 1)⟩,⟨Z1042,Z5060,Z1042,Z1042⟩,⟨(R (R u36 Z1840 36) u44 44),Z5639,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6692,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3764,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1224 u20 20),(R (R Z5188 u62 62) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u36 Z2041 36),Z5960,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2851,Z6850,Z2851,Z2851⟩⟩,⟨⟨Z497,Z4761,Z497,Z497⟩,⟨Z1409,(R (R Z5318 u20 20) u84 84),Z1409,Z1409⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨(R u124 Z3028 124),Z7251,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,(R (R Z7455 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z715,(R (R Z4939 u20 20) u84 84),Z715,Z715⟩,⟨(R u93 Z1595 93),Z5505,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6496,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3578,Z7770,Z270⟩,⟨Z1119,(R (R Z5082 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1936,Z5679,Z1936,Z1936⟩,⟨Z2764,Z6758,Z2764,Z2764⟩⟩,⟨⟨(R Z378 u16 16),Z3820,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1253 u84 84),Z5211,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2070,Z6006,Z2070,Z2070⟩,⟨Z2872,(R (R Z6934 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z519,(R (R Z4787 u20 20) u84 84),Z519,Z519⟩,⟨(R u124 Z1446 124),(R (R Z5343 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2306 45),Z6278,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3085 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,(R (R Z7482 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z883,Z4970,Z883,Z883⟩,⟨(R Z1658 u80 80),Z5536,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z3619,Z7836,Z293⟩,⟨Z1152,Z5111,Z1152,Z1152⟩,⟨Z1965,Z5734,Z1965,Z1965⟩,⟨(R Z2808 u39 39),(R (R Z6781 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z404 u80 80),Z3855,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨Z2890,(R (R Z7074 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z546,Z4815,Z546,Z546⟩,⟨(R u93 Z1486 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7373,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,Z7652,(R u65 Z128 65)⟩,⟨(R Z934 u81 81),Z5008,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5594,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2588 49),Z6612,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3712,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1196,Z5141,Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z5813,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2830 103),Z6821,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z466,Z4736,Z466,Z466⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨(R u124 Z2975 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z567,Z4852,Z567,Z567⟩,⟨(R u29 Z1502 29),Z5424,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6362,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3274,(R (R Z7411 u16 16) u80 80),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R (R Z7439 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4919 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2478 108),Z6452,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,Z7706,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z5066,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),(R (R Z5648 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,Z3773,Z356,Z356⟩,⟨Z1235,(R (R Z5194 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2045,(R (R Z5972 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2855,Z6861,Z2855,Z2855⟩⟩,⟨⟨Z503,Z4769,Z503,Z503⟩,⟨Z1413,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z1413,Z1413⟩,⟨(R u108 Z2272 108),Z6216,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3032 124),Z7266,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨Z61,Z3375,(R (R Z7460 u16 16) u80 80),Z61⟩,⟨(R Z721 u80 80),(R (R Z4947 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1627 u16 16),Z5515,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2523 49),Z6512,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3585,Z7786,Z281⟩,⟨Z1134,Z5088,Z1134,Z1134⟩,⟨(R Z1945 u46 46),Z5692,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2776,Z6762,Z2776,Z2776⟩⟩,⟨⟨Z383,Z3825,Z383,Z383⟩,⟨(R u93 Z1281 93),Z5218,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u100 100),Z6016,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2876,(R (R Z6941 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z525,(R (R Z4795 u20 20) u84 84),Z525,Z525⟩,⟨(R u124 Z1455 124),(R (R Z5351 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7344,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,(R (R Z7488 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z4979,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1731,Z5555,Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z6568,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z297,Z3642,Z297,Z297⟩,⟨Z1167,Z5116,Z1167,Z1167⟩,⟨Z1969,(R (R Z5741 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2815,(R (R Z6785 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5247,Z1344,Z1344⟩,⟨(R u108 Z2164 108),Z6080,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2895 49),Z7106,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R (R Z4824 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3234,Z7383,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z7663,Z141⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5027 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5601,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2602 113),Z6620,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,Z3722,Z331,Z331⟩,⟨Z1200,Z5147,Z1200,Z1200⟩,⟨(R u103 Z2015 103),(R (R Z5848 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2835,Z6830,Z2835,Z2835⟩⟩,⟨⟨Z476,Z4742,Z476,Z476⟩,⟨Z1370,Z5297,Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z6140,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2988 124),(R (R Z7197 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4872,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1508 29),Z5430,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6382,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3297 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3335,(R (R Z7444 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4925,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z5488,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6462,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z255,Z3540,Z7735,Z255⟩,⟨(R Z1091 u81 81),Z5072,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1905 109),Z5656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,Z3795,Z363,Z363⟩,⟨Z1242,(R (R Z5199 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u36 Z2049 36),Z5984,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2859,Z6875,Z2859,Z2859⟩⟩,⟨⟨Z507,Z4775,Z507,Z507⟩,⟨Z1425,(R (R Z5331 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6234 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3038,(R (R Z7296 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R (R Z7465 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z747 u16 16),Z4952,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1631 u16 16),Z5523,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2527 49),Z6536,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3594,Z7808,Z285⟩,⟨Z1140,Z5096,Z1140,Z1140⟩,⟨Z1951,(R (R Z5703 u62 62) u126 126),Z1951,Z1951⟩,⟨Z2783,Z6769,Z2783,Z2783⟩⟩,⟨⟨Z391,Z3842,Z391,Z391⟩,⟨(R u93 Z1293 93),Z5224,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z6026,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2880,Z6951,Z2880,Z2880⟩⟩,⟨⟨Z537,Z4800,Z537,Z537⟩,⟨(R u29 Z1469 29),(R (R Z5359 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7353,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7607,(R u1 Z104 1)⟩,⟨(R Z908 u17 17),Z4990,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1757,Z5568,Z1757,Z1757⟩,⟨Z2574,Z6580,Z2574,Z2574⟩⟩,⟨⟨Z302,Z3668,Z302,Z302⟩,⟨Z1179,(R (R Z5125 u62 62) u126 126),Z1179,Z1179⟩,⟨Z1973,Z5749,Z1973,Z1973⟩,⟨(R u103 Z2819 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5257,Z1350,Z1350⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4834,Z558,Z558⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u126 126),(R (R Z6340 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3258,Z7388,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z178,Z3491,Z7678,Z178⟩,⟨Z979,Z5043,Z979,Z979⟩,⟨(R u36 Z1824 36),Z5607,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3737,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1205,(R (R Z5163 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u103 Z2022 103),Z5859,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,Z6838,Z2843,Z2843⟩⟩,⟨⟨Z483,Z4750,Z483,Z483⟩,⟨Z1383,(R (R Z5305 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u108 Z2218 108),Z6154,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3016,Z7203,Z3016,Z3016⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4887 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1531 93),Z5439,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6394,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3307 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3351,(R (R Z7449 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4935 u62 62) u126 126),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1591 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6476,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3547,Z7746,Z263⟩,⟨Z1108,(R (R Z5076 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1924,Z5673,Z1924,Z1924⟩,⟨Z2757,Z6751,Z2757,Z2757⟩⟩,⟨⟨Z372,Z3813,Z372,Z372⟩,⟨(R Z1249 u84 84),(R (R Z5207 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2060 103),Z5994,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2867,(R (R Z6902 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z511,Z4783,Z511,Z511⟩,⟨Z1440,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z1440,Z1440⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6260,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u124 Z3079 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R (R Z7475 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z4959,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1654,(R (R Z5530 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z6548,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3615,Z7816,Z289⟩,⟨Z1145,Z5104,Z1145,Z1145⟩,⟨Z1960,Z5721,Z1960,Z1960⟩,⟨Z2787,Z6777,Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),Z3849,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1310,Z5234,Z1310,Z1310⟩,⟨(R u109 Z2122 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2886,Z7015,Z2886,Z2886⟩⟩,⟨⟨Z542,Z4809,Z542,Z542⟩,⟨(R u29 Z1474 29),(R (R Z5366 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7362,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,Z7638,(R u65 Z118 65)⟩,⟨Z929,Z4998,Z929,Z929⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5582 u62 62) u126 126),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2578 49),Z6592,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z308,Z3679,Z308,Z308⟩,⟨Z1190,Z5131,Z1190,Z1190⟩,⟨(R u103 Z2004 103),Z5801,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2823 103),Z6813,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1356,Z5264,Z1356,Z1356⟩,⟨(R u108 Z2177 108),Z6106,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2966,(R (R Z7188 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z562,Z4842,Z562,Z562⟩,⟨(R u93 Z1498 93),(R (R Z5414 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R (R Z6347 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,(R (R Z7403 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3498,Z7688,(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z984 u81 81) u84 84),Z5053,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u36 Z1831 36),Z5624,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3760,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1215,(R (R Z5176 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u103 Z2027 103),(R (R Z5871 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2847,Z6843,Z2847,Z2847⟩⟩,⟨⟨Z491,Z4754,Z491,Z491⟩,⟨Z1402,(R (R Z5313 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u108 Z2223 108),Z6178,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3022 u60 60),Z7240,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4899 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6416,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R Z3314 u126 126),(R (R Z7430 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3321,(R (R Z7435 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u108 Z611 108),Z4909,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1564 29),Z5457,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2467 108),Z6432,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3506,Z7696,(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),Z5061,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u36 Z1842 36) u44 44),(R (R Z5641 u62 62) u126 126),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u124 Z2659 124),Z6696,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z347,Z3765,Z347,Z347⟩,⟨Z1229,Z5189,Z1229,Z1229⟩,⟨(R u36 Z2042 36),Z5964,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2852,Z6854,Z2852,Z2852⟩⟩,⟨⟨Z498,(R (R Z4766 u62 62) u126 126),Z498,Z498⟩,⟨Z1410,(R (R Z5320 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨(R u124 Z3029 124),Z7255,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R (R Z7456 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z718 u80 80),(R (R Z4940 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,(R (R Z5508 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z275,Z3579,Z7771,Z275⟩,⟨Z1124,(R (R Z5084 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1937,Z5687,Z1937,Z1937⟩,⟨Z2770,Z6759,Z2770,Z2770⟩⟩,⟨⟨(R Z379 u16 16),Z3821,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z2071,Z6008,Z2071,Z2071⟩,⟨Z2873,(R (R Z6935 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z521,(R (R Z4788 u20 20) u84 84),Z521,Z521⟩,⟨(R u124 Z1449 124),(R (R Z5345 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2307 45),Z6286,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7306 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,(R (R Z7484 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z900,Z4975,Z900,Z900⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6562,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,Z3620,Z7839,Z294⟩,⟨Z1154,(R (R Z5113 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1966,(R (R Z5736 u62 62) u126 126),Z1966,Z1966⟩,⟨(R Z2810 u39 39),(R (R Z6782 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z405 u80 80),Z3856,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1335,Z5243,Z1335,Z1335⟩,⟨(R (R Z2157 u44 44) u46 46),Z6066,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2891,(R (R Z7080 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z548,Z4819,Z548,Z548⟩,⟨(R u93 Z1487 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7374,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3462,Z7654,(R u65 Z129 65)⟩,⟨Z936,(R (R Z5010 u62 62) u126 126),Z936,Z936⟩,⟨(R u103 Z1808 103),(R (R Z5596 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),Z6614,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,Z3716,Z328,Z328⟩,⟨Z1197,Z5142,Z1197,Z1197⟩,⟨(R u103 Z2010 103),(R (R Z5816 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2831,Z6823,Z2831,Z2831⟩⟩,⟨⟨Z471,Z4738,Z471,Z471⟩,⟨Z1362,(R (R Z5283 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨(R u124 Z2976 124),(R (R Z7193 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z568,Z4855,Z568,Z568⟩,⟨(R u29 Z1503 29),Z5425,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z6366,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3284,(R (R Z7412 u16 16) u80 80),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R (R Z7440 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4920,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1568 29),Z5463,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2485 u80 80),Z6454,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,Z7707,(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z5067,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1880 45),Z5649,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2693 49),Z6720,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z357,Z3774,Z357,Z357⟩,⟨Z1236,(R (R Z5195 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2046,Z5974,Z2046,Z2046⟩,⟨Z2856,Z6862,Z2856,Z2856⟩⟩,⟨⟨Z504,Z4770,Z504,Z504⟩,⟨Z1414,(R (R Z5326 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6218,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3033 124),Z7267,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R (R Z7462 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z722,(R (R Z4948 u20 20) u84 84),Z722,Z722⟩,⟨Z1628,(R (R Z5519 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u49 Z2524 49),Z6516,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3587,Z7803,Z282⟩,⟨Z1135,Z5089,Z1135,Z1135⟩,⟨(R Z1946 u46 46),Z5694,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2779,Z6763,Z2779,Z2779⟩⟩,⟨⟨Z385,Z3826,Z385,Z385⟩,⟨(R u93 Z1286 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨Z2877,(R (R Z6943 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z531,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z531,Z531⟩,⟨(R u124 Z1458 124),(R (R Z5352 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3091 124),Z7345,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3430,Z7552,(R u1 Z101 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z4980,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),(R (R Z5557 u62 62) u126 126),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2556 113),Z6570,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3647,Z298,Z298⟩,⟨Z1169,Z5118,Z1169,Z1169⟩,⟨Z1970,Z5742,Z1970,Z1970⟩,⟨(R u103 Z2816 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z421 1),Z3868,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1345,Z5249,Z1345,Z1345⟩,⟨(R u108 Z2165 108),Z6082,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2907 49),Z7117,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z555,Z4825,Z555,Z555⟩,⟨(R u93 Z1491 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3235,Z7384,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3467,Z7673,(R u36 Z159 36)⟩,⟨(R (R Z959 u17 17) u20 20),Z5028,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u36 Z1819 36),Z5602,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2603 113),Z6622,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,Z3724,Z332,Z332⟩,⟨Z1201,Z5158,Z1201,Z1201⟩,⟨(R u103 Z2016 103),Z5849,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,Z6831,Z2840,Z2840⟩⟩,⟨⟨Z477,Z4745,Z477,Z477⟩,⟨Z1375,Z5299,Z1375,Z1375⟩,⟨(R Z2212 u44 44),Z6146,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2997 u126 126),(R (R Z7199 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4874 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1527 93),Z5431,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),Z6384,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3298,(R (R Z7422 u16 16) u80 80),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3337,(R (R Z7445 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4926,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5490,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6464,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z256,Z3542,Z7739,Z256⟩,⟨Z1095,(R (R Z5073 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5657,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6743,Z2731,Z2731⟩⟩,⟨⟨Z365,Z3797,Z365,Z365⟩,⟨Z1243,(R (R Z5201 u20 20) u84 84),Z1243,Z1243⟩,⟨Z2050,Z5986,Z2050,Z2050⟩,⟨Z2860,Z6877,Z2860,Z2860⟩⟩,⟨⟨Z508,Z4777,Z508,Z508⟩,⟨(R Z1436 u60 60),(R (R Z5334 u20 20) u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u108 Z2281 108),Z6238,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3043,(R (R Z7297 u16 16) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3390,(R (R Z7466 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z748 u16 16),Z4953,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1632 u16 16),Z5525,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2528 49),Z6538,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3595,Z7809,Z286⟩,⟨Z1142,Z5098,Z1142,Z1142⟩,⟨Z1954,(R (R Z5707 u62 62) u126 126),Z1954,Z1954⟩,⟨(R Z2784 u126 126),Z6770,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z392,Z3843,Z392,Z392⟩,⟨(R u93 Z1299 93),Z5226,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z6030,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2881,Z6971,Z2881,Z2881⟩⟩,⟨⟨Z538,Z4802,Z538,Z538⟩,⟨(R u29 Z1470 29),(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7354,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,Z7611,(R u65 Z115 65)⟩,⟨Z926,Z4991,Z926,Z926⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5570 u62 62) u126 126),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2575,Z6584,Z2575,Z2575⟩⟩,⟨⟨Z303,Z3672,Z303,Z303⟩,⟨Z1180,Z5126,Z1180,Z1180⟩,⟨Z1974,(R (R Z5752 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2820,(R (R Z6791 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5259,Z1353,Z1353⟩,⟨(R u108 Z2173 108),Z6094,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2939 113),Z7179,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z559,(R (R Z4836 u62 62) u126 126),Z559,Z559⟩,⟨(R u93 Z1495 93),(R (R Z5407 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R Z6342 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3259,Z7391,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3493,Z7679,(R Z188 u84 84)⟩,⟨Z980,(R (R Z5045 u62 62) u126 126),Z980,Z980⟩,⟨(R u36 Z1825 36),Z5618,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3756,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1209,Z5164,Z1209,Z1209⟩,⟨(R u103 Z2024 103),(R (R Z5862 u62 62) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2844,Z6839,Z2844,Z2844⟩⟩,⟨⟨Z486,Z4751,Z486,Z486⟩,⟨Z1394,(R (R Z5308 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u108 Z2219 108),Z6156,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z7233,Z3018,Z3018⟩⟩,⟨⟨Z593,Z4888,Z593,Z593⟩,⟨(R u93 Z1532 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6398,Z2435,Z2435⟩,⟨(R u124 Z3308 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3352,(R (R Z7451 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4936,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1592 93),Z5498,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6484,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z264,Z3559,Z7747,Z264⟩,⟨Z1111,(R (R Z5077 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1925,Z5674,Z1925,Z1925⟩,⟨(R Z2758 u62 62),Z6754,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z374 u16 16),Z3814,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1250 u84 84),Z5208,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2064 103),Z5996,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2868,Z6905,Z2868,Z2868⟩⟩,⟨⟨Z512,(R (R Z4784 u20 20) u84 84),Z512,Z512⟩,⟨Z1442,(R (R Z5339 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6262,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,(R (R Z7477 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z4962,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),Z5531,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3616,Z7817,Z290⟩,⟨Z1146,Z5106,Z1146,Z1146⟩,⟨Z1961,(R (R Z5723 u62 62) u126 126),Z1961,Z1961⟩,⟨Z2796,Z6778,Z2796,Z2796⟩⟩,⟨⟨(R Z401 u80 80),Z3852,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1321,Z5235,Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z6046,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2887,(R (R Z7053 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z543,(R (R Z4811 u62 62) u126 126),Z543,Z543⟩,⟨(R u29 Z1483 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7364,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,Z7643,(R u65 Z125 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5000 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z5583,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2579 49),Z6596,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z314,Z3699,Z314,Z314⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨(R u103 Z2006 103),(R (R Z5805 u62 62) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2827 103),Z6818,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z459,Z4733,Z459,Z459⟩,⟨Z1357,(R (R Z5266 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2179,(R (R Z6110 u16 16) u80 80),Z2179,Z2179⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7189 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z563,(R (R Z4847 u62 62) u126 126),Z563,Z563⟩,⟨(R u93 Z1499 93),(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R (R Z6348 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3264,(R (R Z7406 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3500,Z7689,(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5056 u62 62) u126 126),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u36 Z1834 36),Z5632,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z3761,Z343,Z343⟩,⟨Z1216,Z5177,Z1216,Z1216⟩,⟨(R u103 Z2028 103),Z5954,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2848,Z6846,Z2848,Z2848⟩⟩,⟨⟨Z492,Z4755,Z492,Z492⟩,⟨Z1406,(R (R Z5314 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u108 Z2224 108),Z6180,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3023 u60 60),Z7247,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4903 u62 62) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1554 29),Z5448,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6418,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3317,(R (R Z7431 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R (R Z7436 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),Z4910,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),Z5458,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2472 108),Z6434,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3519,Z7697,(R u65 Z221 65)⟩,⟨(R Z1065 u17 17),Z5062,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5642,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u124 Z2665 124),Z6700,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z353,Z3767,Z353,Z353⟩,⟨Z1230,(R (R Z5192 u62 62) u126 126),Z1230,Z1230⟩,⟨(R u36 Z2043 36),Z5968,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2853,Z6855,Z2853,Z2853⟩⟩,⟨⟨Z499,Z4767,Z499,Z499⟩,⟨Z1411,(R (R Z5321 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u108 Z2269 108),Z6202,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3030 124),Z7257,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R (R Z7457 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),(R (R Z4941 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1621,Z5509,Z1621,Z1621⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6502,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z276,Z3581,Z7774,Z276⟩,⟨Z1128,(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),Z1128,Z1128⟩,⟨Z1940,Z5689,Z1940,Z1940⟩,⟨Z2772,Z6760,Z2772,Z2772⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨(R u29 Z1255 29),Z5215,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2072,Z6012,Z2072,Z2072⟩,⟨Z2874,(R (R Z6936 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z522,(R (R Z4790 u20 20) u84 84),Z522,Z522⟩,⟨Z1451,(R (R Z5348 u20 20) u84 84),Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u46 46),Z6291,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7324,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3422,(R (R Z7485 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z901,(R (R Z4977 u62 62) u126 126),Z901,Z901⟩,⟨(R u36 Z1723 36),(R (R Z5540 u62 62) u126 126),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,Z3639,Z7845,Z295⟩,⟨Z1155,Z5114,Z1155,Z1155⟩,⟨Z1967,Z5737,Z1967,Z1967⟩,⟨(R Z2811 u39 39),(R (R Z6783 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z406,Z3857,Z406,Z406⟩,⟨Z1336,(R (R Z5245 u62 62) u126 126),Z1336,Z1336⟩,⟨(R (R Z2158 u44 44) u46 46),Z6070,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2892,(R (R Z7081 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z550,Z4820,Z550,Z550⟩,⟨(R u93 Z1488 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,Z7375,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,Z7661,(R u65 Z130 65)⟩,⟨Z954,Z5011,Z954,Z954⟩,⟨(R u103 Z1809 103),Z5597,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),Z6616,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z3718,Z329,Z329⟩,⟨Z1198,Z5144,Z1198,Z1198⟩,⟨(R u103 Z2012 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2832 103),Z6824,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z472,Z4739,Z472,Z472⟩,⟨Z1368,Z5284,Z1368,Z1368⟩,⟨Z2205,Z6136,Z2205,Z2205⟩,⟨(R u124 Z2986 124),(R (R Z7194 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z573,(R (R Z4857 u62 62) u126 126),Z573,Z573⟩,⟨(R u29 Z1505 29),Z5427,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6368,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3295 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3330,(R (R Z7442 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4921 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),Z6456,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,Z3534,Z7711,Z244⟩,⟨(R u93 Z1082 93),Z5069,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z5652 u62 62) u126 126),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2708 113),Z6723,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,Z3793,Z359,Z359⟩,⟨Z1237,(R (R Z5196 u20 20) u84 84),Z1237,Z1237⟩,⟨(R u36 Z2047 36),Z5980,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2857,Z6873,Z2857,Z2857⟩⟩,⟨⟨Z505,Z4772,Z505,Z505⟩,⟨Z1416,(R (R Z5328 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u108 Z2275 108),Z6220,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3034 124),Z7278,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R (R Z7463 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z724,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z724,Z724⟩,⟨(R Z1629 u16 16),Z5520,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2525 49),Z6524,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3589,Z7804,Z283⟩,⟨Z1137,Z5090,Z1137,Z1137⟩,⟨(R Z1948 u46 46),(R (R Z5696 u62 62) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2781 u126 126),(R (R Z6764 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z386,Z3829,Z386,Z386⟩,⟨(R u93 Z1287 93),Z5221,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z6022,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,(R (R Z6944 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z535,(R (R Z4798 u20 20) u84 84),Z535,Z535⟩,⟨(R Z1460 u84 84),(R (R Z5357 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7347,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,Z7573,(R u1 Z102 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z4985,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1755,Z5558,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6572,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z299,Z3649,Z299,Z299⟩,⟨Z1170,Z5121,Z1170,Z1170⟩,⟨Z1971,(R (R Z5745 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2817,(R (R Z6788 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,⟨Z1347,Z5254,Z1347,Z1347⟩,⟨(R u108 Z2166 108),Z6084,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2927 113),Z7147,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4826,Z556,Z556⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3237,Z7386,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3488,Z7674,(R Z162 u20 20)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5040 u62 62) u126 126),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u36 Z1821 36),Z5604,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2604 113),Z6626,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3733,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1203,Z5159,Z1203,Z1203⟩,⟨(R u103 Z2019 103),(R (R Z5852 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2841,Z6833,Z2841,Z2841⟩⟩,⟨⟨Z478,Z4747,Z478,Z478⟩,⟨Z1376,(R (R Z5301 u62 62) u126 126),Z1376,Z1376⟩,⟨(R Z2214 u44 44),Z6148,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2999,(R (R Z7200 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4875,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6386,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3299,(R (R Z7423 u16 16) u80 80),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3339,(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z671,Z4931,Z671,Z671⟩,⟨(R u93 Z1583 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z6470,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z261,Z3545,Z7740,Z261⟩,⟨Z1098,(R (R Z5074 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5659,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6748,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3800,Z366,Z366⟩,⟨Z1247,(R (R Z5204 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u103 Z2058 103),Z5990,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2864,Z6880,Z2864,Z2864⟩⟩,⟨⟨Z509,Z4780,Z509,Z509⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5335 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6254,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3044,(R (R Z7298 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,(R (R Z7467 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z750,Z4954,Z750,Z750⟩,⟨Z1650,Z5526,Z1650,Z1650⟩,⟨(R u49 Z2529 49),Z6540,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,Z3613,Z7811,Z287⟩,⟨Z1143,(R (R Z5100 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1956,Z5718,Z1956,Z1956⟩,⟨(R Z2785 u126 126),Z6771,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z395,Z3845,Z395,Z395⟩,⟨(R Z1304 u81 81),Z5231,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2116 109),Z6034,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2882,Z6984,Z2882,Z2882⟩⟩,⟨⟨Z539,Z4804,Z539,Z539⟩,⟨(R u29 Z1471 29),(R (R Z5362 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7356,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,Z7618,(R u65 Z116 65)⟩,⟨Z927,Z4995,Z927,Z927⟩,⟨(R (R Z1760 u97 97) u100 100),Z5571,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u49 Z2576 49),Z6586,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z305,Z3675,Z305,Z305⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z1975,Z5798,Z1975,Z1975⟩,⟨(R u103 Z2821 103),(R (R Z6792 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5261,Z1354,Z1354⟩,⟨(R u108 Z2175 108),Z6098,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2942,Z7180,Z2942,Z2942⟩⟩,⟨⟨Z560,Z4837,Z560,Z560⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,(R (R Z7399 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3495,Z7681,(R Z189 u100 100)⟩,⟨Z981,Z5046,Z981,Z981⟩,⟨(R u36 Z1828 36),Z5621,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z3758,Z340,Z340⟩,⟨Z1210,Z5172,Z1210,Z1210⟩,⟨(R u103 Z2025 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2845,Z6840,Z2845,Z2845⟩⟩,⟨⟨Z488,(R (R Z4752 u20 20) u84 84),Z488,Z488⟩,⟨Z1395,Z5309,Z1395,Z1395⟩,⟨(R u108 Z2220 108),Z6170,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3020 u60 60),Z7238,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z594,(R (R Z4892 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1534 93),Z5442,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2443,Z6410,Z2443,Z2443⟩,⟨(R u124 Z3309 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3353,(R (R Z7452 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z4937 u20 20) u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6492,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3572,Z7754,Z267⟩,⟨Z1114,(R (R Z5079 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1928,Z5676,Z1928,Z1928⟩,⟨(R Z2760 u62 62),Z6755,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z375 u16 16),Z3816,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1251,Z5209,Z1251,Z1251⟩,⟨(R u103 Z2065 103),Z5998,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2869,(R (R Z6917 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z513,(R (R Z4785 u20 20) u84 84),Z513,Z513⟩,⟨(R u124 Z1443 124),(R (R Z5340 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2304 45),Z6264,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3082 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3401,(R (R Z7478 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),(R (R Z4964 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1656 u80 80),Z5533,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3617,Z7833,Z291⟩,⟨Z1147,Z5108,Z1147,Z1147⟩,⟨Z1962,Z5724,Z1962,Z1962⟩,⟨Z2802,(R (R Z6779 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z402,Z3853,Z402,Z402⟩,⟨Z1322,Z5236,Z1322,Z1322⟩,⟨(R Z2133 u97 97),Z6048,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2888,(R (R Z7070 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z544,Z4812,Z544,Z544⟩,⟨(R u93 Z1484 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7371,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,Z7644,(R u65 Z126 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5003,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1765,(R (R Z5586 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z6606,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z317,Z3708,Z317,Z317⟩,⟨Z1194,(R (R Z5136 u62 62) u126 126),Z1194,Z1194⟩,⟨(R u103 Z2007 103),(R (R Z5809 u62 62) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2828,Z6819,Z2828,Z2828⟩⟩,⟨⟨Z460,Z4734,Z460,Z460⟩,⟨Z1358,Z5267,Z1358,Z1358⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨(R Z2970 u60 60),(R (R Z7190 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z564,Z4848,Z564,Z564⟩,⟨Z1500,Z5418,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6356,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3272,(R (R Z7409 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3501,Z7691,(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5057 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u36 Z1837 36),(R (R Z5636 u62 62) u126 126),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2626,Z6688,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z344 103),Z3762,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1217,(R (R Z5181 u62 62) u126 126),Z1217,Z1217⟩,⟨(R u103 Z2029 103),Z5956,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2849,Z6847,Z2849,Z2849⟩⟩,⟨⟨Z495,Z4756,Z495,Z495⟩,⟨Z1407,(R (R Z5315 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2230,Z6192,Z2230,Z2230⟩,⟨(R Z3024 u60 60),Z7248,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z605,Z4904,Z605,Z605⟩,⟨(R u29 Z1555 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6420,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3318,(R (R Z7432 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39489 ok39489)
