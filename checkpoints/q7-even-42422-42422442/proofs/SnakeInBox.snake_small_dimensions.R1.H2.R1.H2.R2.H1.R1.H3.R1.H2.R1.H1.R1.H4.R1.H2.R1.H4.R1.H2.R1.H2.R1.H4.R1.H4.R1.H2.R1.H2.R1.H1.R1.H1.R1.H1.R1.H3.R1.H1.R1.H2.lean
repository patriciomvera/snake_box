import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664461525) (lf 7969885243834116915238) (lf 57349)) (node (lf 48929945329673) (lf 7822338300747308433424) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855654) (lf 112163071557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 8560262102494514708488) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 79791760605869320014209030) (lf 3457291) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 99517413531813) (lf 7084306414808068325404) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564843) (lf 1044920335097200652) (lf 1564843) (lf 1564843)) (node (lf 119311307448473) (lf 7305658328797149446158) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 7527046280383705464964) (lf 3473729) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 128105521160329) (lf 116558836432926) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940561512800755716) (lf 1071946881670430756) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1153045214564942040) (lf 9445705825730765193238) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 29139004465157) (lf 3473789) (lf 29139004465157) (lf 29139004465157)) (node (lf 26941189365801) (lf 105564659515436) (lf 26941189365801) (lf 26941189365801)) (node (lf 5167996939) (lf 7231790284410349322248) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760168) (lf 135254426697816) (lf 1621353597059760168) (lf 1621353597059760168)))) (node (node (node (lf 4630585349) (lf 16577650871) (lf 1044943972181000240) (lf 4630585349)) (node (lf 119309428007049) (lf 6641584554839210524696) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968320663) (lf 117661166649416) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 9395634188) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 110512261177481) (lf 3391773) (lf 110512261177481) (lf 110512261177481)) (node (lf 10846928735012546469894) (lf 95667980976156) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8389107741) (lf 1044920335231418382) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 91269397528596) (lf 1810587) (lf 1810587))) (node (node (lf 96216999387271) (lf 3211601) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941055131685) (lf 7379481348182792060968) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504451858438) (lf 108862053597232) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1990887) (lf 101166210285606) (lf 1990887) (lf 1990887))) (node (node (lf 99516339626117) (lf 7084252365015470014480) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405331) (lf 138550008840236) (lf 3691405331) (lf 3691405331)) (node (lf 130305886822541) (lf 127552476479496) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 6789149506826970382372) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221798021) (lf 17249001711) (lf 9002902928456405270596) (lf 13221798021)) (node (lf 51129237020685) (lf 7084360455804573614104) (lf 51129237020685) (lf 51129237020685)) (node (lf 31339638497305) (lf 1753174) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164759) (lf 891789696731316236) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13624500363) (lf 3211559) (lf 13624500363) (lf 13624500363)) (node (lf 1035927981128999046) (lf 116558702215196) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4228309039) (lf 738675561106538518) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1044916484390125588) (lf 6241755165) (lf 6241755165))) (node (node (lf 3288473615) (lf 3490139) (lf 3288473615) (lf 3288473615)) (node (lf 130303739076749) (lf 100066832859176) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528713) (lf 1044942876092203076) (lf 4899528713) (lf 4899528713)) (node (lf 15638241477) (lf 15972810800) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832447049751) (lf 7527028265980833103888) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 630801) (lf 6789149491433807593480) (lf 630801) (lf 630801)) (node (lf 139104127590573) (lf 1153011673150652452) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 10134610055) (lf 141304157438144) (lf 9003074066341757288518) (lf 10134610055)) (node (lf 10551960982613777399830) (lf 116558433779736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992472) (lf 972862740790706184) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332377) (lf 7969669057857863204878) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112709673787531) (lf 3391797) (lf 112709673787531) (lf 112709673787531)) (node (lf 31338833158153) (lf 8264925058224903012382) (lf 31338833158153) (lf 31338833158153)) (node (lf 96718788228421268288241712) (lf 15570526312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 778327) (lf 108861718052886) (lf 778327) (lf 778327))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 91276186993368266130636814) (lf 123156577386536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 110514274869385) (lf 1153049058358591592) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 129755526299716) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782210711) (lf 95667175669776) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702859460773) (lf 109963377180726) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309182611) (lf 7231952413996934955016) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 9003074047650059616292) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1161938600137375748) (lf 1135041812513980628) (lf 9445777892120896274470) (lf 1161938600137375748)) (node (lf 10330573028832560988180) (lf 9298113855443775946768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107957927) (lf 9298113881832055013440) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 8707908112678497615880) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 110510650499207) (lf 3162383) (lf 110510650499207) (lf 110510650499207)) (node (lf 99517413499013) (lf 7895963154052764991516) (lf 99517413499013) (lf 99517413499013)) (node (lf 1400987) (lf 1107970729880502284) (lf 1400987) (lf 1400987)) (node (lf 977398781112287384) (lf 891790796242944014) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 1044936279962468488) (lf 1294366) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713432342661) (lf 91269867372582) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668568) (lf 91270471270436) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 86321931657363) (lf 5829855753602429288464) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189333009) (lf 7896107278036934131756) (lf 26941189333009) (lf 26941189333009)) (node (lf 128656552321162) (lf 6124994647185017716744) (lf 128656552321162) (lf 128656552321162)) (node (lf 1621353596925313064) (lf 134155988795496) (lf 1621353596925313064) (lf 1621353596925313064)))) (node (node (node (lf 2483200005) (lf 2072701) (lf 1062977062656868400) (lf 2483200005)) (node (lf 7969822186296669536392) (lf 7527028270378879615000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 116561923440716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 127552744914956) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 7379454313395251101828) (lf 3359007) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10847144912193109417990) (lf 9297978754052024352796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16980123837) (lf 698140415546802196) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 108861583835156) (lf 1728715) (lf 1728715))) (node (node (lf 6420178585566483398790) (lf 3424597) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538393350181) (lf 95668786282536) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200129735) (lf 134150821412912) (lf 126458200129735) (lf 126458200129735)) (node (lf 7315726437) (lf 127554489745446) (lf 7315726437) (lf 7315726437))) (node (node (lf 6641530511650192507012) (lf 6198817656675055681552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 105564793733166) (lf 16308936883) (lf 16308936883)) (node (lf 1062962225558880396) (lf 135249057988616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15772246187) (lf 8707610890496253411364) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1543577607) (lf 16040845503) (lf 9002983993249698086980) (lf 1543577607)) (node (lf 10478164998020038606860) (lf 7822239225953552613400) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 8560117989505461846028) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 24740957921293) (lf 3326247) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833174565) (lf 9298122869240100470812) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575599) (lf 891797948437413910) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 7969885233938512265236) (lf 16980386013) (lf 16980386013))) (node (node (lf 3288473609) (lf 3408225) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 105564391079976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973286981) (lf 1153029267149291588) (lf 5973286981) (lf 5973286981)) (node (lf 15906676901) (lf 107764488110136) (lf 15906676901) (lf 15906676901))) (node (node (lf 118207768879251) (lf 6420241635954756255760) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 8265042163909842763828) (lf 101716973740197) (lf 101716973740197)) (node (lf 5167980561) (lf 8560036922513145774088) (lf 5167980561) (lf 5167980561)) (node (lf 1135037413930598572) (lf 8707691955289546227748) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 13355901063) (lf 3260675) (lf 9003074076237361938520) (lf 13355901063)) (node (lf 855771350710796430) (lf 1245208) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516157) (lf 1107970729612066824) (lf 516157) (lf 516157)) (node (lf 103971162662587912732344344) (lf 101164599672846) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 86321394720901) (lf 3408183) (lf 86321394720901) (lf 86321394720901)) (node (lf 57728186064937) (lf 7379517371482252951582) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806492703664571351088) (lf 16509747227) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1843423) (lf 130851950936086) (lf 1843423) (lf 1843423))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906181) (lf 6051162634893771505672) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 140750642741316) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551489900690) (lf 7084369458605781860368) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759972) (lf 116560447045686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 8707691939896383438856) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 972868784883105830) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138823) (lf 1135041811574325428) (lf 972878680487821360) (lf 1138823)) (node (lf 101715094462613) (lf 138548129792016) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 123158187999296) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 9003074032256896827400) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 84122371432581) (lf 3277077) (lf 84122371432581) (lf 84122371432581)) (node (lf 1026919682631073957) (lf 7379472334386467536924) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362575917) (lf 10403037198) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 1098956382188994574) (lf 1007709) (lf 1007709))) (node (node (lf 25840603750411) (lf 3293509) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468587) (lf 7084324435803647606824) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 972868789379727398) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 108862657576996) (lf 876647) (lf 876647))) (node (node (lf 117108525670547) (lf 6641512492847125954576) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605713) (lf 112161729380396) (lf 35737416605713) (lf 35737416605713)) (node (lf 5167947789) (lf 9002686722688942260232) (lf 5167947789) (lf 5167947789)) (node (lf 128108541542568) (lf 134156257230956) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 10000343173) (lf 114852565098911132447113276) (lf 8560172056890246201400) (lf 10000343173)) (node (lf 253979) (lf 6715389545532692463640) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 123158993305676) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 135249326424076) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1138699) (lf 3490079) (lf 1138699) (lf 1138699)) (node (lf 100616656707719) (lf 105563585773596) (lf 100616656707719) (lf 100616656707719)) (node (lf 12684992669) (lf 85222083657748) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 134150351650836) (lf 1810525) (lf 1810525))) (node (node (lf 783713206245908614) (lf 3424599) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 59926403915789) (lf 7084360464600666636328) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200121478) (lf 972878684984377400) (lf 126458200121478) (lf 126458200121478)) (node (lf 7852630117) (lf 135251071254566) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822230220957683957892) (lf 7379409277394614468624) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1089971177462849682) (lf 116559910174766) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 614471) (lf 6789140484234552836104) (lf 614471) (lf 614471)) (node (lf 68726792233005) (lf 882795691481890852) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 2617368583) (lf 140753462083774) (lf 8560262136579375169606) (lf 2617368583)) (node (lf 990878240020267148) (lf 105563317338136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 698139315229851656) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 8707754992490189996044) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217674757) (lf 3457327) (lf 42334217674757) (lf 42334217674757)) (node (lf 26940786663433) (lf 6346436652957855711262) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 1098963531296833558) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9003056024455457079316) (lf 14832803997) (lf 14832803997))) (node (node (lf 79724123619464) (lf 3539297) (lf 79724123619464) (lf 79724123619464)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 1098987171132375110) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 129754720993336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 100615582834823) (lf 7379472327789397770256) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573477) (lf 1474612) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 882780298319101960) (lf 1728595) (lf 1728595)) (node (lf 1135037413527748780) (lf 8560172045895129923620) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 8191210140077751713934) (lf 7084261378811794538524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516139) (lf 10403020812) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 127552879132686) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112710479126669) (lf 3277113) (lf 112710479126669) (lf 112710479126669)) (node (lf 92919941079177) (lf 105563719991326) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 747687708499165220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826975) (lf 9002749780780306956310) (lf 1826975) (lf 1826975))) (node (node (lf 15944596496403) (lf 3342711) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384938639) (lf 7084360466799689891884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258756) (lf 78074452492296) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577847527) (lf 130855172161606) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 7822284257551779889168) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 8560172030501967134728) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 1098969576328527910) (lf 68727329415253) (lf 68727329415253))))) (node (node (node (node (lf 1089541) (lf 16577880247) (lf 891820483057057840) (lf 1089541)) (node (lf 119309428007063) (lf 85772107743256) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669463) (lf 112163608428616) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367))) (node (node (lf 110511187370117) (lf 3408153) (lf 110511187370117) (lf 110511187370117)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 4094074909) (lf 828747553117241358) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 8707908115977032499214) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81604190059559036492267526) (lf 3260743) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15772016811) (lf 94569274638376) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276696404100) (lf 1107976778201088038) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892581) (lf 134151425392676) (lf 1892581) (lf 1892581))) (node (node (lf 117108525703317) (lf 83572547584016) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681310224) (lf 117659287601196) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 112713566560397) (lf 101164197019656) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108407095464) (lf 140753461313646) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 11074117765) (lf 1153060609204256956) (lf 8560181064089500958776) (lf 11074117765)) (node (lf 1302683) (lf 94568200896536) (lf 1302683) (lf 1302683)) (node (lf 35737953558553) (lf 123159530176596) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415303) (lf 7305649320498383061004) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11476770955) (lf 3260709) (lf 11476770955) (lf 11476770955)) (node (lf 127005875364007) (lf 109961632350236) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 972862741596012564) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 747678905225494548) (lf 6241820749) (lf 6241820749))) (node (node (lf 26939175854093) (lf 3293529) (lf 26939175854093) (lf 26939175854093)) (node (lf 130303739125925) (lf 98967321215016) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 1098979474550980664) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 13288128560) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830836387863) (lf 6420223621556246741008) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864371) (lf 138550143057966) (lf 64325255864371) (lf 64325255864371)) (node (lf 909327) (lf 8707601867903835865096) (lf 909327) (lf 909327)) (node (lf 139104127639757) (lf 1062939679261065252) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 9597689991) (lf 17249050849) (lf 9445705852119044259910) (lf 9597689991)) (node (lf 34636696838159) (lf 9298059816646293913624) (lf 34636696838159) (lf 34636696838159)) (node (lf 101716973658265) (lf 85221278351368) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287348809) (lf 81373390077966) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112241161) (lf 92369580261406) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564831) (lf 12349300792) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 91269531746326) (lf 1826911) (lf 1826911))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 61026184060967) (lf 112161460944936) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028745) (lf 1071975468972752984) (lf 7047028745) (lf 7047028745)) (node (lf 7047274567) (lf 140749837434936) (lf 7047274567) (lf 7047274567))) (node (node (lf 118208171532435) (lf 7084333429808762830864) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 105565330604086) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 1062924286098276360) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 8707755005684329529380) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10773348927599370633253) (lf 86871887822876) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1548467) (lf 828747552983023628) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 135249460641806) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447402121) (lf 109961766567966) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 891802896575283236) (lf 1613893) (lf 1613893)) (node (lf 8657838169) (lf 1098960780235505686) (lf 8657838169) (lf 8657838169))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071952929991475342) (lf 100067101294636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1044953874296258696) (lf 8559928836122088685576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781927) (lf 127557845188696) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301641) (lf 7527172381168909221904) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772698647) (lf 8265042170506912530496) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 8560181037701221892104) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724936101521842143284) (lf 8781478932684030279718) (lf 13724936101521842143284) (lf 13724936101521842143284)))))) (node (node (node (node (node (lf 90119) (lf 139104664461493) (lf 8560181054193896308774) (lf 90119)) (node (lf 48932092846101) (lf 112159850332176) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 8265096213702441074752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 8707836055084459556872) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 79791760605869320014209028) (lf 3522827) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 95119098552453) (lf 7379454319987958022172) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564827) (lf 1062934733606715404) (lf 1564827) (lf 1564827)) (node (lf 123709622395033) (lf 8560036925811680657422) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 7527046286980976582794) (lf 3506497) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 828755251310133384) (lf 9298113863140357341214) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 11953940565910847266820) (lf 1098968479434702884) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123709958095064) (lf 8707908120375079010326) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 9298023798844391161900) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 7305577260705321746440) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 140751984918616) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1409392645) (lf 135805189939383) (lf 1062958370958917680) (lf 1409392645)) (node (lf 828746454143238280) (lf 6715371531134182948888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 101164465455116) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 110512261243017) (lf 3440925) (lf 110512261243017) (lf 110512261243017)) (node (lf 10847144912193109426215) (lf 7379508363183486566428) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953559221) (lf 1071941932995690510) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 9932505108) (lf 1827027) (lf 1827027))) (node (node (lf 96217938927759) (lf 3244369) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941055131661) (lf 7527055300772736909352) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023060679) (lf 118757658394672) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891))) (node (node (lf 117108525670533) (lf 7379400270195359711248) (lf 117108525670533) (lf 117108525670533)) (node (lf 11289920813158069854226) (lf 138550008840236) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130306960629901) (lf 129751499767816) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 7305658340891777351716) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 7231862348606289805445) (lf 17249001663) (lf 9445624786226239815748) (lf 7231862348606289805445)) (node (lf 10478020865789331144716) (lf 7379508360984463310872) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953443865) (lf 138552827412566) (lf 35737953443865) (lf 35737953443865)) (node (lf 122609976533143) (lf 1044912086343614476) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1035927981531652230) (lf 9298113862040845713436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4228309023) (lf 747682760361295894) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 7305793440084505690132) (lf 8389369885) (lf 8389369885))) (node (node (lf 26939175837705) (lf 3539291) (lf 26939175837705) (lf 26939175837705)) (node (lf 130304812884109) (lf 7896071247040891846696) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333745223) (lf 1071964473856475204) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 16375513136) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517546404981246148614) (lf 7895963147455695224848) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64324987297813) (lf 7527172400960118521908) (lf 64324987297813) (lf 64324987297813)) (node (lf 794697) (lf 7231871349203642138632) (lf 794697) (lf 794697)) (node (lf 130307497500845) (lf 7231952429390097743908) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 8707908156658962727000) (lf 11208351879)) (node (lf 10551960982613777399822) (lf 117657945423896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 833265998702641304) (lf 1044920334828765192) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48933972287513) (lf 90169483231246) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 95118293049483) (lf 3424565) (lf 95118293049483) (lf 95118293049483)) (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806492703664705601592) (lf 15838961772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6376054815) (lf 118757322850326) (lf 6376054815) (lf 6376054815))) (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 1376296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906183) (lf 1099009161364930670) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 130855037943876) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145159) (lf 95667175669776) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702859460757) (lf 109963377180726) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089988771796639890) (lf 7305739390291907379208) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662547) (lf 828753594659766310) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1106053) (lf 1135041812513980596) (lf 9003074048749571244070) (lf 1106053)) (node (lf 10330573028832560988168) (lf 117657408552976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 9003056017858387312648) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92919001325703) (lf 3490067) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229502117) (lf 92369446043676) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295240175770) (lf 1153006726154289164) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008925627905540248) (lf 1044913185855242254) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 25840603766799) (lf 3195205) (lf 25840603766799) (lf 25840603766799)) (node (lf 1044936279962452104) (lf 138549069316126) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 117111478853765) (lf 828753601303609382) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589652184) (lf 11006246948) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 99516071190675) (lf 6198790635077291409424) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622097) (lf 109962706092076) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 7305586267904576503816) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 135255500439656) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 4630683653) (lf 70926889558125) (lf 1153049056546455600) (lf 4630683653)) (node (lf 972878684850667656) (lf 7895963151853741735960) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 116561923440716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 129751768203276) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 7379454317793297612932) (lf 3408159) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 100617059377319) (lf 7822284264148849655836) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 10403086356) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 118757188632596) (lf 1728667) (lf 1728667))) (node (node (lf 711647915559436422) (lf 3490133) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941055082509) (lf 95668786282536) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661167575174) (lf 135250333057072) (lf 117661167575174) (lf 117661167575174)) (node (lf 7852597349) (lf 129753513033766) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822122132367603810436) (lf 6346391609265000529936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 109962840309806) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097464460) (lf 140746616209416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1071986469458493610) (lf 9002758795676143108132) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2617319431) (lf 140753999085790) (lf 9445705851019532632132) (lf 2617319431)) (node (lf 103914386137229) (lf 100065759117336) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974313) (lf 2064508) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 8707691942095406694412) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 42333143965709) (lf 3391789) (lf 42333143965709) (lf 42333143965709)) (node (lf 22542605918217) (lf 1277980) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 972862741730230294) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 8560181044298291658772) (lf 15101304989) (lf 15101304989))) (node (node (lf 79724190736521) (lf 3440993) (lf 79724190736521) (lf 79724190736521)) (node (lf 1062952877763674252) (lf 7527172394363048755240) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7047028805) (lf 972886381565771846) (lf 7047028805) (lf 7047028805)) (node (lf 16443547845) (lf 108863999754296) (lf 16443547845) (lf 16443547845))) (node (node (lf 87421443301511) (lf 6641602564839673528336) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740181) (lf 109963242962996) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510190609) (lf 8707610875103090622472) (lf 6510190609) (lf 6510190609)) (node (lf 1067481769849749676) (lf 8781478931584518651940) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13356032135) (lf 3293443) (lf 9003074085033454960744) (lf 13356032135)) (node (lf 999886538786652302) (lf 138548666662936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499763) (lf 698136016963354636) (lf 499763) (lf 499763)) (node (lf 12691760790363645214744) (lf 107761669537806) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 95117487743109) (lf 3424567) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727649128457) (lf 100066161770526) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728441) (lf 16510050422) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321375) (lf 135249997512726) (lf 15101321375) (lf 15101321375))) (node (node (lf 14161436819) (lf 3195253) (lf 14161436819) (lf 14161436819)) (node (lf 131403384971407) (lf 7379481350381815316524) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 630578717843881992) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 118760544075846) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 7379517363785671557136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 116560447045686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 8781478916191355863048) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1044926379994775590) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1204359) (lf 2023543) (lf 1044936275599491120) (lf 1204359)) (node (lf 119307280507029) (lf 138548129792016) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505339063) (lf 1572928) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 9445804897225986129928) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 92918464454789) (lf 3162391) (lf 92918464454789) (lf 92918464454789)) (node (lf 1026915284316102788) (lf 7527046286976412385308) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362575901) (lf 738675560569667598) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 1107963581577953294) (lf 778323) (lf 778323))) (node (node (lf 3154239499) (lf 3342661) (lf 3154239499) (lf 3154239499)) (node (lf 11611234443) (lf 7379472340983537303592) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276964864197) (lf 1044926383417786406) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 942183) (lf 118758262374436) (lf 942183) (lf 942183))) (node (node (lf 117110136283283) (lf 6715299469142098378768) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416572945) (lf 116559775957036) (lf 35737416572945) (lf 35737416572945)) (node (lf 7315496973) (lf 90169080578056) (lf 7315496973) (lf 7315496973)) (node (lf 1049465172316979368) (lf 135255768875116) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 11074084997) (lf 141304224719085) (lf 8707746009480191049784) (lf 11074084997)) (node (lf 221203) (lf 7379472332187444281368) (lf 221203) (lf 221203)) (node (lf 31339772813353) (lf 1671244) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415315) (lf 140746884644876) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 1006739467) (lf 3178789) (lf 1006739467) (lf 1006739467)) (node (lf 127005875314855) (lf 9298023790048298139676) (lf 127005875314855) (lf 127005875314855)) (node (lf 16980091053) (lf 828747553519894548) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 135249863294996) (lf 6510321749) (lf 6510321749))) (node (node (lf 783713206178758790) (lf 3178841) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 90673421238059478307651620) (lf 7527082322370501181480) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 1044936279022436408) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 140748629475366) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230220957885309060) (lf 7526983229984559317008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 117659421818926) (lf 1482805) (lf 1482805)) (node (lf 778311) (lf 7305649318299359805448) (lf 778311) (lf 778311)) (node (lf 13429788191944845590604) (lf 891802890870849572) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 2617434119) (lf 135255903944894) (lf 8707836089169320017990) (lf 2617434119)) (node (lf 990895282651873428) (lf 7822320290746845429784) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107875993) (lf 10402988040) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 8707908114877520871436) (lf 1777753) (lf 1777753))) (node (node (lf 42334217805837) (lf 3506479) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128487) (lf 7379454321087469649950) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564855) (lf 11007123492) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 9445777882225291624468) (lf 16980353229) (lf 16980353229))) (node (node (lf 9731948684) (lf 3195235) (lf 9731948684) (lf 9731948684)) (node (lf 26941189349415) (lf 7822338313941447966760) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 1107994370387132486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 130854232637496) (lf 1892455) (lf 1892455))) (node (node (lf 118207768879239) (lf 7527046280379342618640) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 891787497708060680) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8707745998485074772004) (lf 1957999) (lf 1957999)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351717) (lf 7379409283991684235292) (lf 1351717) (lf 1351717)) (node (lf 417835) (lf 738675560435449868) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 129751902421006) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 112711552868493) (lf 3359035) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402149) (lf 7822320294045380313118) (lf 128104447402149) (lf 128104447402149)) (node (lf 140750441922748) (lf 90170355744804) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 131404458745999) (lf 7527082324569524437036) (lf 131404458745999) (lf 131404458745999)) (node (lf 972888033719779464) (lf 6124958618387998687240) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911047) (lf 134153707094086) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745439023113) (lf 105562780467216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 8707745983091911983112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 1153012772662280230) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 872488965) (lf 135805995245751) (lf 1044942872669356080) (lf 872488965)) (node (lf 101715094446217) (lf 85772107743256) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 7896161336625625464904) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 8707529812508821061644) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 110512261111941) (lf 3424537) (lf 110512261111941) (lf 110512261111941)) (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107765) (lf 882790748645785614) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 9003074035555431710734) (lf 1827037) (lf 1827037))) (node (node (lf 87420906365067) (lf 3293511) (lf 87420906365067) (lf 87420906365067)) (node (lf 15771984011) (lf 94569274638376) (lf 15771984011) (lf 15771984011)) (node (lf 1026937276964839556) (lf 1153012774474874918) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925349) (lf 135250937036836) (lf 1925349) (lf 1925349))) (node (node (lf 99516071190661) (lf 5829873768000938803216) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132547092496) (lf 117659287601196) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130305886871693) (lf 107761266884616) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 135256305746036) (lf 1925227) (lf 1925227)))) (node (node (node (lf 13221601413) (lf 1153060609204125884) (lf 8781695115361749106744) (lf 13221601413)) (node (lf 1269907) (lf 9297933715856727310360) (lf 1269907) (lf 1269907)) (node (lf 31339772715033) (lf 1736788) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441649815) (lf 8560027917512914272268) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13624254603) (lf 3309861) (lf 13624254603) (lf 13624254603)) (node (lf 819750800968704134) (lf 9298059818845317169180) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 4362592311) (lf 1044920335634071572) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 7305658332095684329492) (lf 8389369941) (lf 8389369941))) (node (node (lf 1140973581) (lf 3359067) (lf 1140973581) (lf 1140973581)) (node (lf 130303739125901) (lf 7084369471799921393704) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 1153022670079524920) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 14496235568) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447000599) (lf 6715371526736136437776) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987412517) (lf 7084369478396991160372) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449665551) (lf 9002749773083725561864) (lf 7449665551) (lf 7449665551)) (node (lf 139104127639725) (lf 1071946878650023972) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 10134560903) (lf 17249050817) (lf 8707908146763358076998) (lf 10134560903)) (node (lf 52228882882575) (lf 112160387203096) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115288604825) (lf 828747552714588168) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348761) (lf 6051198666989325418510) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 81000834017453136398098436) (lf 3309873) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339370061861) (lf 94568603549726) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 13154607172) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 10066722838) (lf 6510338135) (lf 6510338135))) (node (node (lf 1543675923) (lf 3228009) (lf 1543675923) (lf 1543675923)) (node (lf 61026184060943) (lf 116559507521576) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 1071984265065775208) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782145171) (lf 7379481334988652527632) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 9298023804341949300790) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1071931485487235080) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 8560262117887677497380) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 79791760533807327459983364) (lf 3260681) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10773348923201055662084) (lf 9297870667660967264284) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1548459) (lf 882790748511567884) (lf 1548459) (lf 1548459)) (node (lf 119311441666201) (lf 140747018862606) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 112711552966797) (lf 3375425) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168319113) (lf 9298059819944828796958) (lf 101716168319113) (lf 101716168319113)) (node (lf 55531042086981) (lf 972867689868099620) (lf 55531042086981) (lf 55531042086981)) (node (lf 12987084341976450695256) (lf 7305739397988488773654) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176664260750) (lf 100067101294636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1044953874296242312) (lf 8707502788712033533960) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15503777959) (lf 129756868477016) (lf 15503777959) (lf 15503777959))) (node (node (lf 48929945346057) (lf 7896107262643771342864) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 8707754990291166740488) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 9445561719338782097446) (lf 139104664576213) (lf 139104664576213)))))) (node (node (node (node (node (lf 155655) (lf 139104664330421) (lf 8560262118987189125158) (lf 155655)) (node (lf 48932092846089) (lf 116557896908816) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104703966975552176150) (lf 116561118134336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771093) (lf 8781623031379431981064) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 84122371432583) (lf 3195149) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517145063557) (lf 7527028272577902870556) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466539) (lf 1071941932861472780) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638600) (lf 8781397854696597929998) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044936279962468516) (lf 117658348077086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117111747322053) (lf 1107975678689460260) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 9445777883324803252246) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 26941189365777) (lf 7527172396562072010796) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 8559955857719852957704) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 129757942218856) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 2483134469) (lf 1112522164304265398) (lf 1044953867785797680) (lf 2483134469)) (node (lf 972861642219094152) (lf 7084306412609045069848) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 1638472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 107761535320076) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 6198790635083801870468) (lf 3490077) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10847144907794660253702) (lf 7084369465202851627036) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953559213) (lf 1098963530759962638) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 101165002326036) (lf 1827019) (lf 1827019))) (node (node (lf 96217938911371) (lf 3293521) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926672416811) (lf 7895990182247599030312) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 127553751547952) (lf 118210990497927) (lf 118210990497927)) (node (lf 133056612319460) (lf 108862791794726) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 117110136348821) (lf 85771570872336) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 98967723868206) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464516) (lf 130851011411976) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943819) (lf 7969741127546529169444) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1105927) (lf 17248936127) (lf 8560262135479863541828) (lf 1105927)) (node (lf 10478164980977407000588) (lf 98966247473176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11511025036863824265240) (lf 138552827412566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 1062926485121531916) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1155085) (lf 3260711) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 117658213859356) (lf 1384489) (lf 1384489)) (node (lf 4228243487) (lf 85222217875478) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 8707745989688981749780) (lf 15101305045) (lf 15101305045))) (node (node (lf 1140957193) (lf 3318163) (lf 1140957193) (lf 1140957193)) (node (lf 846771849111306380) (lf 8265006128515753967656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933166964745) (lf 1098986071620747332) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 16509747248) (lf 16443613413) (lf 16443613413))) (node (node (lf 87421443301523) (lf 92368640737296) (lf 87421443301523) (lf 87421443301523)) (node (lf 93089501971846011145191444) (lf 7822320306140008218676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 598033) (lf 7305658325498614562824) (lf 598033) (lf 598033)) (node (lf 139104127393965) (lf 7305739405685070168100) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 13355835527) (lf 3195139) (lf 8781695132953935151192) (lf 13355835527)) (node (lf 105014031999119) (lf 123155503644696) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845495894168) (lf 1071941932593037320) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 53332287234073) (lf 91268994875406) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 112710479093899) (lf 3506485) (lf 112710479093899) (lf 112710479093899)) (node (lf 57727112224777) (lf 7379508364282998194206) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705601584) (lf 15973179502) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 778271) (lf 127553416003606) (lf 778271) (lf 778271))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 138549740404776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502125705) (lf 1108016360619688046) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 134153572876356) (lf 7986798631) (lf 7986798631))) (node (node (lf 6715326495144419672198) (lf 7084360451406527102992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 112162400469046) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 7969822176946659196936) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 882796790993518630) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138821) (lf 1135041812513849524) (lf 882806686598234160) (lf 1138821)) (node (lf 10330573028832560971784) (lf 123154966773776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669491) (lf 117660629778496) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 9445777875628221857800) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110511187370119) (lf 3522835) (lf 110511187370119) (lf 110511187370119)) (node (lf 125905692565637) (lf 92369446043676) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548349) (lf 698139315632504846) (lf 1548349) (lf 1548349)) (node (lf 1008925627771322520) (lf 1062927584633159694) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 2080514063) (lf 3227973) (lf 2080514063) (lf 2080514063)) (node (lf 1400875) (lf 138549069316126) (lf 1400875) (lf 1400875)) (node (lf 125907571875973) (lf 882796796832153638) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 101166076067876) (lf 843877) (lf 843877))) (node (node (lf 117108257235091) (lf 6346364587667236257808) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 7822338316140471222316) (lf 35737416605737) (lf 35737416605737)) (node (lf 5167996997) (lf 7969669054559328321544) (lf 5167996997) (lf 5167996997)) (node (lf 128108474212521) (lf 140753058660456) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 4630814725) (lf 114852675792889672658288700) (lf 1071986461069115440) (lf 4630814725)) (node (lf 972878684850651272) (lf 92369177608216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 130851279847436) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 7379454317793767399558) (lf 3440927) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 96218610196615) (lf 7896071240443822080028) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685058205) (lf 738675560972320788) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 127553281785876) (lf 1663131) (lf 1663131))) (node (node (lf 783705509597364358) (lf 3539285) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 59926672416805) (lf 9297942731852075089960) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457260597382) (lf 882806692436803640) (lf 126457260597382) (lf 126457260597382)) (node (lf 7047258181) (lf 130853024677926) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230220957885309074) (lf 6420178585559972954128) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 7822338317239982850094) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 6125057697579801018376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 9445480653445977653284) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4764803079) (lf 140753999085758) (lf 9445777908613570691140) (lf 4764803079)) (node (lf 121506572181645) (lf 100065759117336) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717107974297) (lf 698134917183275016) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 8707745985290935238668) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 42334217707533) (lf 3457325) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241189) (lf 138548935098396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581247) (lf 1044920335768289302) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 9002902902068126203924) (lf 14832804045) (lf 14832804045))) (node (node (lf 79724123619464) (lf 3490145) (lf 79724123619464) (lf 79724123619464)) (node (lf 8707709974640019669132) (lf 7896107275837910876200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899512329) (lf 1044943975603830854) (lf 4899512329) (lf 4899512329)) (node (lf 16443547813) (lf 118759604551736) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615985504407) (lf 6715389541134645952528) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025331) (lf 112162266251316) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510157841) (lf 9002758780282980319240) (lf 6510157841) (lf 6510157841)) (node (lf 1135037413930401964) (lf 9002839860469435924516) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 9445840978799563292776) (lf 7305658333200028598407)) (node (lf 999903581552459926) (lf 138548666662936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499755) (lf 698139315498287116) (lf 499755) (lf 499755)) (node (lf 12691792317210438467608) (lf 108861181181966) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 112709673787525) (lf 3178809) (lf 112709673787525) (lf 112709673787525)) (node (lf 57728185999369) (lf 7822284265248361283614) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115624304824) (lf 16509788278) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827031) (lf 140747555733526) (lf 1827031) (lf 1827031))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 8264925065921484406828) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 8707493781512778776584) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026205551489900678) (lf 7527091316375616405520) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 9298113876334496874550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 7305793433487435923464) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019665060905138) (lf 1062940778772693030) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1204363) (lf 13798700558169410289718) (lf 1062950674377408560) (lf 1204363)) (node (lf 101715094462601) (lf 6715317487938654404632) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 9445831918823750402056) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110510650499205) (lf 3211543) (lf 110510650499205) (lf 110510650499205)) (node (lf 1026919682362613892) (lf 7822194192156302082076) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8389140541) (lf 747682759824424974) (lf 8389140541) (lf 8389140541)) (node (lf 1007711) (lf 8781478919489890746382) (lf 1007711) (lf 1007711))) (node (node (lf 25840603750407) (lf 3162439) (lf 25840603750407) (lf 25840603750407)) (node (lf 15772000427) (lf 7527046293573482151976) (lf 15772000427) (lf 15772000427)) (node (lf 954875284611965060) (lf 1071947981182058534) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 942187) (lf 127554355527716) (lf 942187) (lf 942187))) (node (node (lf 86321931657349) (lf 7379382255796850196496) (lf 86321931657349) (lf 86321931657349)) (node (lf 91880723694654925561987088) (lf 116559775957036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 59928551661581) (lf 91268592222216) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 140753327095916) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13221568645) (lf 139104664527037) (lf 9002893914660080746552) (lf 13221568645)) (node (lf 221195) (lf 7527046284777389129752) (lf 221195) (lf 221195)) (node (lf 31339772813337) (lf 138552156323916) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 6789140486433576091660) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 80396297311661228071944203) (lf 3195173) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 127004935774343) (lf 7527172387765978988572) (lf 127004935774343) (lf 127004935774343)) (node (lf 16980091037) (lf 882790749048438804) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 140747421515796) (lf 8389402717) (lf 8389402717))) (node (node (lf 1187857) (lf 3211609) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 7822230227550390878248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 1062950675384467512) (lf 4899528773) (lf 4899528773)) (node (lf 7315693605) (lf 12348489776) (lf 7315693605) (lf 7315693605))) (node (node (lf 1237015) (lf 86871082516496) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 123156980039726) (lf 31339638579237) (lf 31339638579237)) (node (lf 909383) (lf 7969732104954111623176) (lf 909383) (lf 909383)) (node (lf 13429720636300764741676) (lf 972867685371478052) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4764917767) (lf 2105473) (lf 8781623065464292442182) (lf 4764917767)) (node (lf 990895282651873420) (lf 109961363914776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703145) (lf 738675560167014408) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348821) (lf 9445777877827245113356) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 80999653353768227677749252) (lf 3178801) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31338833174537) (lf 7822176178857304195102) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819226783) (lf 11141341222) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9003074038853966594068) (lf 14832738461) (lf 14832738461))) (node (node (lf 9731948680) (lf 3309923) (lf 9731948680) (lf 9731948680)) (node (lf 26941189349391) (lf 7896125290236420390952) (lf 26941189349391) (lf 26941189349391)) (node (lf 7047159881) (lf 1153030366660919366) (lf 7047159881) (lf 7047159881)) (node (lf 7449944167) (lf 134152767569976) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782161559) (lf 94567664025616) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 7527136373262611120182) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 972852292208689160) (lf 5704933395) (lf 5704933395)) (node (lf 16040943791) (lf 7969885242734605287460) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 40134926016521) (lf 3178761) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140078370853) (lf 7822131141761518780444) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558540946620442) (lf 747682759690207244) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441764505) (lf 130851414065166) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 95118293049477) (lf 3391803) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716168335497) (lf 7896107270340352737310) (lf 101716168335497) (lf 101716168335497)) (node (lf 140750441922744) (lf 828752501791981604) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338137) (lf 7969741119849947774998) (lf 6510338137) (lf 6510338137))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 855780147877691534) (lf 98967589650476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044945627757707400) (lf 639585917098639368) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911015) (lf 135253218738246) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301653) (lf 105562780467216) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772796967) (lf 1490998) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 9445615746041636225032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781667380) (lf 7305739406784581795878) (lf 13724936101522781667380) (lf 13724936101522781667380))))) (node (node (node (node (lf 1409359877) (lf 16577781975) (lf 1062957271447273520) (lf 1409359877)) (node (lf 119307280490633) (lf 86871619387416) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968418983) (lf 116561655005256) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232775721031) (lf 90169349013516) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 92919001391241) (lf 3490073) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239724199943) (lf 7822203199355556839452) (lf 30239724199943) (lf 30239724199943)) (node (lf 4094009373) (lf 891797947900542990) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 82473304375316) (lf 1810643) (lf 1810643))) (node (node (lf 96216999387275) (lf 3342663) (lf 96216999387275) (lf 96216999387275)) (node (lf 1053937981860438154) (lf 9297933724652820332584) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1630279) (lf 101165472088112) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 140748495257636) (lf 1990885) (lf 1990885))) (node (node (lf 117108257235077) (lf 6198808649475800924176) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 108860778528776) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 140753998184566) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11074183301) (lf 1153060608667254972) (lf 7969885260326791331908) (lf 11074183301)) (node (lf 1269899) (lf 6715398552731947221016) (lf 1269899) (lf 1269899)) (node (lf 35737953542185) (lf 138552693194836) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 8707601870102859120652) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11476787339) (lf 3326245) (lf 11476787339) (lf 11476787339)) (node (lf 1035927981531660455) (lf 112160655638556) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4362592303) (lf 1071941933398343700) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 828743699055116308) (lf 6241820701) (lf 6241820701))) (node (node (lf 26939175854089) (lf 3440987) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915460010125) (lf 7896026211044618059816) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286983) (lf 891820488761327684) (lf 5973286983) (lf 5973286983)) (node (lf 15906709733) (lf 15570108464) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238650327059) (lf 7084306408210998558736) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 630857) (lf 9445471630853560107016) (lf 630857) (lf 630857)) (node (lf 130307900154029) (lf 1098968476816900132) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 11208302727) (lf 17248821441) (lf 9003056051943247773766) (lf 11208302727)) (node (lf 10551816850382935736334) (lf 7896161310237346398232) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7084382990303170461848) (lf 882790748243132424) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 48934106505241) (lf 9002677718788222386190) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 86321394720907) (lf 3195187) (lf 86321394720907) (lf 86321394720907)) (node (lf 26940786647049) (lf 94568603549726) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862534705) (lf 13288824902) (lf 70922862534705) (lf 70922862534705)) (node (lf 794719) (lf 101165136543766) (lf 794719) (lf 794719))) (node (node (lf 3422724115) (lf 3260777) (lf 3422724115) (lf 3422724115)) (node (lf 25841409253391) (lf 116559507521576) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125765) (lf 1099005862830047336) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 118760409858116) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615985488007) (lf 7527055287578597376016) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 7896107283534492270646) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1098953083654111240) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 8707908128071660404772) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 79791760605864921497911300) (lf 3293449) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10773348927599102173188) (lf 6420223628153316507676) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1548443) (lf 891797947766325260) (lf 1548443) (lf 1548443)) (node (lf 123709622493385) (lf 738668407435853838) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 6346382602072256233604) (lf 3408193) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128105521160357) (lf 112160789856286) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940565911115726917) (lf 1044925283906158628) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 141302345490649) (lf 7969885235038023893014) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 46730922074117) (lf 3416479) (lf 46730922074117) (lf 46730922074117)) (node (lf 1071961176664227982) (lf 9297978762848117375020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1663051) (lf 81372987424776) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 130856380121176) (lf 1908841) (lf 1908841))) (node (node (lf 48932092846103) (lf 109960827043856) (lf 48932092846103) (lf 48932092846103)) (node (lf 65424633159703) (lf 109964048269376) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 8781541966586139164680) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 7305793449980110340134) (lf 139104664576181) (lf 139104664576181)))))) (node (node (node (node (node (lf 155659) (lf 134705544077493) (lf 8707908129171172032550) (lf 155659)) (node (lf 10330573011789929414664) (lf 116557896908816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 116561118134336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 9445705818034183798792) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 92918464454791) (lf 3244301) (lf 92918464454791) (lf 92918464454791)) (node (lf 125906229469349) (lf 7822176177757792567324) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466523) (lf 1098963530625744908) (lf 1466523) (lf 1466523)) (node (lf 1008925627905638552) (lf 828740400520232974) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1044928033423917192) (lf 123155906297886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125907840344261) (lf 1153011674963247140) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589668572) (lf 9445795897723312766998) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 7822320301741961707564) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772246155) (lf 82472499068936) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059530792) (lf 130857453863016) (lf 1621353597059530792) (lf 1621353597059530792)))) (node (node (node (lf 4630618117) (lf 1024123) (lf 1108004263508508720) (lf 4630618117)) (node (lf 972878684850667668) (lf 7379454317788934766616) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 108861046964236) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 7379382255801213173892) (lf 3522845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144912192706764806) (lf 100066027552796) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953559197) (lf 1107970730014720014) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 107762072190996) (lf 1826971) (lf 1826971))) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (node (lf 24741897609229) (lf 8264925063722461151272) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007083520135) (lf 130852286480432) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876069) (lf 118758396592166) (lf 1876069) (lf 1876069))) (node (node (lf 117110136283269) (lf 85771570872336) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 100067235512366) (lf 12148170899) (lf 12148170899)) (node (lf 990904631520952460) (lf 134149546344456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1006706695) (lf 16577847519) (lf 8781623064364780814404) (lf 1006706695)) (node (lf 10478164998020038606868) (lf 7084369463003828371480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11511056563710483300376) (lf 1835104) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798002144061571270) (lf 7231952416195958210572) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 24740957888523) (lf 3309863) (lf 24740957888523) (lf 24740957888523)) (node (lf 26940786663461) (lf 117658213859356) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575607) (lf 882790749182656534) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 9002893894868871446548) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288473613) (lf 3375457) (lf 3288473613) (lf 3288473613)) (node (lf 1062952877763674276) (lf 105564391079976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259986953) (lf 1107993270875504708) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 17180917808) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834835) (lf 92368640737296) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 7896107282434980642868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794641) (lf 7969741112153366380552) (lf 794641) (lf 794641)) (node (lf 1135037413930598604) (lf 8560118002699601379364) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 9445777919608686968920) (lf 11208417415)) (node (lf 122606218043535) (lf 123155503644696) (lf 122606218043535) (lf 122606218043535)) (node (lf 864792845361676440) (lf 1098963530357309448) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12691792317210438565960) (lf 9529851918) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 112711552835723) (lf 3359031) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339370061833) (lf 98966650126366) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806492703664705568816) (lf 16375832692) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101321431) (lf 129752439291926) (lf 15101321431) (lf 15101321431))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 96218744414351) (lf 138549740404776) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 76974940848136) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 135253084520516) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 98965710602256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 112162400469046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 8560117987306438590472) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 891803990382477350) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1204357) (lf 1103514964915290292) (lf 891813885987192880) (lf 1204357)) (node (lf 84122774184073) (lf 1179664) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 8781713103371979554824) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110512261111943) (lf 3195157) (lf 110512261111943) (lf 110512261111943)) (node (lf 810742502202318980) (lf 6715389547731715719196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4362575925) (lf 698140415144149006) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 1071934784022118414) (lf 761939) (lf 761939))) (node (node (lf 3154255887) (lf 3260741) (lf 3154255887) (lf 3154255887)) (node (lf 3154485291) (lf 6420241649148895789096) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 891803996086911014) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 107763145932836) (lf 942181) (lf 942181))) (node (node (lf 99516339626131) (lf 6420151563962208682000) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941055115281) (lf 112161729380396) (lf 26941055115281) (lf 26941055115281)) (node (lf 7315497029) (lf 8707538817509052563464) (lf 7315497029) (lf 7315497029)) (node (lf 128108541542600) (lf 130857722298476) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 9463472261) (lf 114852675792889672121417788) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 237595) (lf 92369177608216) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 134149814779916) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 7379454317793767399556) (lf 3473695) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 127005338443943) (lf 105563585773596) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980091061) (lf 747682760227078164) (lf 16980091061) (lf 16980091061)) (node (lf 999920077649821850) (lf 129752305074196) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 783713206245908618) (lf 3359063) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 59926672416781) (lf 6715425583125804515368) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789254) (lf 891813891691561016) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047258149) (lf 134151559610406) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230218758660702340) (lf 7084261372214724771856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308920467) (lf 112161863598126) (lf 16308920467) (lf 16308920467)) (node (lf 1062970472097415308) (lf 738665108900970504) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792478765) (lf 828752495148138532) (lf 68726792478765) (lf 68726792478765)))) (node (node (node (lf 1543626759) (lf 140753998954686) (lf 9003074065242245660740) (lf 1543626759)) (node (lf 846763051944411276) (lf 105563317338136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719529) (lf 698136016694919176) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061472918) (lf 9002893890470824935436) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 24740957888517) (lf 3359023) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339370061863) (lf 138548935098396) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292335) (lf 1071941933532561430) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 8707908119275567382548) (lf 16980353237) (lf 16980353237))) (node (node (lf 79724123619464) (lf 3514795) (lf 79724123619464) (lf 79724123619464)) (node (lf 1062952877763625100) (lf 109962437656616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333745221) (lf 1071965573368102982) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845))) (node (node (lf 118208171548823) (lf 7084324422609508073488) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256455483408) (lf 9445480638052814864392) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 9298226494919463764140) (lf 7305793448880598712356) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 999903581552459918) (lf 6198817663272125448220) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516147) (lf 698140415009931276) (lf 516147) (lf 516147)) (node (lf 12691792317210304249880) (lf 118756785979406) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 95118293082253) (lf 3211577) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168335525) (lf 105563719991326) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 17181139072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967038111) (lf 738672805482364950) (lf 14967038111) (lf 14967038111))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 131404458746023) (lf 95669054717996) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906121) (lf 9076428662987640897544) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 129755660517446) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551422750854) (lf 100065222246416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 117659958689846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 7969876220142187741192) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1071947978161651750) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 80273610948740) (lf 16577880279) (lf 1071957873766367280) (lf 80273610948740)) (node (lf 119307280507017) (lf 7379400274593406222360) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669479) (lf 138551351017536) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 9445840926023005159432) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 92919001325701) (lf 3277079) (lf 92919001325701) (lf 92919001325701)) (node (lf 1026919682631049348) (lf 94568469331996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4094074925) (lf 85221681004558) (lf 4094074925) (lf 4094074925)) (node (lf 679963) (lf 9445615749340171108366) (lf 679963) (lf 679963))) (node (node (lf 3154370575) (lf 3211591) (lf 3154370575) (lf 3154370575)) (node (lf 11745452171) (lf 8264916056523206393896) (lf 11745452171) (lf 11745452171)) (node (lf 1026932878649892996) (lf 1098969578946330662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1594336947366314084) (lf 129753378816036) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 99516339658901) (lf 7895891089861657165840) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215841098488869093392) (lf 9298113870836938735660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130305886871749) (lf 9127198728) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108541313192) (lf 135255903092846) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 10000375941) (lf 1153060609204256988) (lf 7969885253729721565240) (lf 10000375941)) (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 35737953558569) (lf 117661971955796) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110881943) (lf 7231862344203410636812) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 9597722763) (lf 3227941) (lf 9597722763) (lf 9597722763)) (node (lf 100617059360903) (lf 7822320292945868685340) (lf 100617059360903) (lf 100617059360903)) (node (lf 9298023808193998979228) (lf 891797948303196180) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321693) (lf 738671705970737172) (lf 6510321693) (lf 6510321693))) (node (node (lf 9346855575561) (lf 3277145) (lf 9346855575561) (lf 9346855575561)) (node (lf 95119232770189) (lf 8264952085320225423400) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964805) (lf 1071957876786708536) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 13153894448) (lf 7852564549) (lf 7852564549))) (node (node (lf 30238650343447) (lf 6346436645261274316816) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 1425454) (lf 31339638579221) (lf 31339638579221)) (node (lf 581647) (lf 8560027915313891016712) (lf 581647) (lf 581647)) (node (lf 110016824868412175078228012) (lf 1044925280483147812) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 4765048839) (lf 70926889394241) (lf 9002983994349209714758) (lf 4765048839)) (node (lf 8117414155484147122316) (lf 109961363914776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 747682759421771784) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 9003074034455920082956) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 81000833945388945089052676) (lf 3211569) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728185999399) (lf 7895963155152276619294) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564847) (lf 1269808) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 90170020102166) (lf 16980353181) (lf 16980353181))) (node (node (lf 9731932296) (lf 3178857) (lf 9731932296) (lf 9731932296)) (node (lf 26941189316623) (lf 112161460944936) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973286921) (lf 1044953871208480856) (lf 5973286921) (lf 5973286921)) (node (lf 7986815079) (lf 135252279214136) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615985488019) (lf 94567664025616) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859493557) (lf 105565330604086) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 1044909887320358920) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 8560181053094384680996) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 10773132750418941878276) (lf 86871887822876) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564861) (lf 85221546786828) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 134149948997646) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 112710479093893) (lf 3506491) (lf 112710479093893) (lf 112710479093893)) (node (lf 128105521160359) (lf 109961766567966) (lf 128105521160359) (lf 128105521160359)) (node (lf 140750441906360) (lf 882795697320525860) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510321753) (lf 972859988790083606) (lf 6510321753) (lf 6510321753))) (node (node (lf 15944596496389) (lf 3219847) (lf 15944596496389) (lf 15944596496389)) (node (lf 1071961176664260774) (lf 7084369473998944649260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262138234951729288) (lf 6789041405042750504968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 140750776959046) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346069) (lf 9298023783451228373008) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638441930791) (lf 138550679928886) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530437) (lf 7969885227341442498568) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724904574675183108148) (lf 8560118003799113007142) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 2483101701) (lf 16577781943) (lf 972886377069330480) (lf 2483101701)) (node (lf 119309428007061) (lf 86871619387416) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322663) (lf 117661166649416) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 91268860657676) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 110511187435657) (lf 3375389) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540203047) (lf 95667980976156) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107757) (lf 972862741193359374) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 90169885884436) (lf 1810635) (lf 1810635))) (node (node (lf 87420906365063) (lf 3178833) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417261) (lf 7084333443002902364200) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 107762541953072) (lf 5839069255) (lf 5839069255)) (node (lf 1925351) (lf 11140464678) (lf 1925351) (lf 1925351))) (node (node (lf 117110136316053) (lf 6346382602065745772560) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 1409068) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 118756383326216) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 747687701318516772) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 13221666949) (lf 1139544861982818492) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 138552693194836) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 882782497342357516) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13624270987) (lf 3162407) (lf 13624270987) (lf 13624270987)) (node (lf 1035923583082487942) (lf 116558702215196) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362592287) (lf 10403102742) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 882786895388868628) (lf 8389369933) (lf 8389369933))) (node (node (lf 1140973577) (lf 3473755) (lf 1140973577) (lf 1140973577)) (node (lf 130304812884133) (lf 100066832859176) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028807) (lf 972885282054144068) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 15838576688) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830836371475) (lf 7379454313390888255504) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864357) (lf 8265006135112823734324) (lf 64325255864357) (lf 64325255864357)) (node (lf 794701) (lf 747672308155727880) (lf 794701) (lf 794701)) (node (lf 139104127590605) (lf 1107975676205858852) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 13355786375) (lf 141304224555201) (lf 9445777909713082318918) (lf 13355786375)) (node (lf 10551960965571011592206) (lf 116558433779736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992488) (lf 891797947497889800) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287332425) (lf 6789077437138304417806) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 95117487743115) (lf 3375413) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727649128485) (lf 9297933719155262193694) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 14496784472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 107762206408726) (lf 6510338079) (lf 6510338079))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61026049777679) (lf 117659019165736) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 1108013062084804712) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 127556503011396) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532423) (lf 7895990169053459496976) (lf 118208171532423) (lf 118208171532423)) (node (lf 103915996881045) (lf 8265042165009354391606) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1152996279987863560) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 9445777891021384646692) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 79791760605869319544422404) (lf 3326217) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10773348927599370608644) (lf 6641584557038233780252) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1564851) (lf 972862741059141644) (lf 1564851) (lf 1564851)) (node (lf 123709622493337) (lf 747675606690611214) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7526974222789667537028) (lf 3440961) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104447385737) (lf 112160789856286) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953868503918762827780) (lf 1062939682415673380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 141302345474265) (lf 8781623039076013375510) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 105564659515436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630859) (lf 666607514862911496) (lf 630859) (lf 630859)) (node (lf 1621353597059760200) (lf 134154915053656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 31337759285257) (lf 109960827043856) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 112163071557696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510599237781) (lf 9445624753240890982408) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706483601589) (lf 8560172046994641551398) (lf 134706483601589) (lf 134706483601589)))))))
set_option maxRecDepth 524288 in
private def p38550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8047a641ed83fe081475541e983da004c0f45219887a483290bd21724323c541708f4ea4330b941768f0ca42f36846cc82e31b2548566be8da70786364a909c039051d484625f86df22fd483e2208433087a291a906ca4508862f02905d20b1d563d340fa8ee2a417482c75281fd1d39482e10181f71db948260b081a8a1431fcc56048118d8a19f4381480d90221c7440647d1802a039485047cd8fa21c6c3e648cd92d22332903c6e90e0548163ac8784a4071d3c14b52018bfa1aba8ffc0b701f947f63f0880a84df11f423b86eb04dd47ee26884d5058547e62678422a3ef05840f3496191f225828fac1a507d547ce05b8100a16f08e485b86aea3e31de4161470b8d8a1b1c28d47098e161a6c38448eb92e623aa8f7c4190c91095611b8254a3db1bac38151eb847a08dc07f51e98bb21fb24b5c97712d5479e05b812aa3cb0c4c00b51e387f60a9a8f0c4c909d9477e02b852092db259c4b651dd874a122a8edc47d09120d128ecc2a723af04c443a51d582d218d42f151d38ada1e3a8e8c2f50eea473e02e82be9adf051c0a48d6ea39b17dc8d851cb80fa22d645a91c992ee21da8e3c95b11b325bc46c51c58f06470e15291c18262255a492c945124946fe4ba88d4a37b051c71751bb80fa46e648a897510e946de0098015025546d626b91b386220dd2494c973125146c62b591af806a14628d6c7690f2146ae4ba8914a35346a48d58f29058e3c528d5c2df05a63c228d4cf0b1e7a0b3478f51a78d421ab42d351a5800603624cbc05b014d264e1ba87d89313265c4c981c11311468e15687d8a3431da43c7519f8eea1c928cec72d0a9614028cdc887116d46663f186aea32f0ef4397802904f94656396854f0f09464e22288bf12ea23b28c8c147028238628c7c805107546360b081aa820f1bc426c88508207040c0068106a137134484d517fa2fe1bea8c5c6cd0a0a169a8c4c6ed1042213a8c3c231098606dc13051858462131408b8262a2ab12f48aa518390021fec3925181893e1ec4417517f89ca45f64a6894f120509b611c826ca2f720f43cf81b2a2f31ba442e9177899a21428bac62b10de22b28b9c22f0df617bc12344f78da620f20d9c83b107a1f843a28724835b06b400781b289eb00cc3a683db05f60a52057c4f708ee13d2056c0af001602b28b8c03f0a29219e43b88658012219c432516f8f4a16228b6c06922d9226e4b9889aa2db1914888516b89ae214a8b4c7410a25459e20a82f7058145963aa8786a2c71cbc13d516189a62132303c5fb0c0e1aba8afc73f0f2145761d6848aa2b71b342d55159874a10928abc03f035d455624a84e4a2a700540f3515192ea255a8a7c16103d523c64b388f0a29b010400b514b8bae1aba898d1310cd545262af9134a28f1d1c2ce851aa287450c3c2488f92ee223a8a2cca30d5d450e89e8958a2831d3c020851692232514488513f926a44f64bb88b4a2771f8441251398766118289bc431144144d63b6852c917b00f41f281ae90db21b445e40c3847a030a899d0e50a0544c64ae893792ce24da87ac0bf025522a687a88a8a25f1dcc3bd8376a25b438c64b512b8506005a894c01503dd446e88d88a8a24f1d243e5512585861dd43bc8852a2471dec29651218ef20b0288fc16703c944760b081e4914b1b2c452511b930e251a88cc1a30322005a0cec18d033a005a88bc31106f5094e3688252a22b1b343075113885e13ba888c7770a61443e3bd8530a1e708dc879510d8ef60b0a885c4a709e544262eb8614a20f2434443c96f110d441625484f2a1e308dc878489192ce22424b2c96f12c9440e3f08808a2031b1c2d350ff8d9212bc41e50fd92ee242a87dc77b058143e6280896512de2432497c987125d43de4508948919725f446550f5930e25e2437c86f1261438611b90e0a1e71b54878c4a704a943be13e90ed9222251445d50eb921625dc49a507b8daa41ea874c8e312e6228a870c6d721c1439e280878521cb242c4bb8958a1c708e411e812aa1c312d412a50df8f3e1f2286ec8e312e625fa86dc31106ed43663b5878e8f331cfc40587210f1d1e5e3cb87190f31435e4388982a1ab069c2888616a1a7129427650d188b613b2867c45721014336242837ea19703dc12a50c986220d2a863c5850d5d431625987c5107d4276413909ca1870164054800d02554306030812aa17f42a427150bd91fa22864be88a0a1770a042558344a173049c13750b782d209b2470c97d11c142d62e9862aa16705bc3f78610a1630e9485650af892a124c55d50ad862212ac24550ab845e1b0c12350a992f623f2853c4ad032e13a2852c1171361428e255834aa143095412884ad035d427e229822aa13b1b0c416509b8472073413650998e7e1e3a84bc74b0a312416459813192ea22fa097c12f002204c2439c873120923464b488d0a12b2f8c2188bca919f261c467509382c2005a848c0bd0695423e11c826ea11b175c308497b92fa25ea845c0590255422647d9087930e22a2458c94f11614216062834aa1071154840c4a309d941fe188907d89560d1a83dc23701f62296258825490e321c44524253846e066412950798e461c7c11c826d039e073441244e9846e094a273c4e908d2139a83bc22f0d6e124c123507584621b7c25f8260a0e7028c11650718b061692837c5bf1865) (ReplayFast.packedGroup 6 0x24f6413918092771b3486a4247845e091a12ec23104b9098e118826292731b548654831904e20c2124c22f0491090e1178242848b08bc12242618462098212fc23104bd24ae26a90b8905b209c416482f904e20ba483c54f2609057e483815e816b241c05a48a7920e229a440c94f1101248e4a7894c91f3253c495489d929e227243fc8f910fd21ae4a2886a9237251449c48f7928a246a434c96910d1238e4b988e2910725f4441488b930e222a473c98711cd23d64b78922874725dc1d1488592ee2212431c97510c51c5e4aa87168d33250c34c48dd927a1a62446c93f0d31222e49d869888eb23dc23a488391ea11d21d1c8dd0745057e446815e9103222c0af40b5910602d2434c88101690026434800890c7218c004486b90d6002292bc8330e8a495a99ec7230f914af611b92bca6771dcc29453398d9647b2913c671244d48ae110922aa4eb015c93a52938a8a4a4a8c2c6e52309465e1719196a1a7132486948a5846e22920b6c23b02d9093e11b824e84a308dc1284257846e095a135c23904d509c611c827084d308e4134509d89424272890c06722414b6e3bb92daa2cf019c8b3518989a64622886c06b2219431636990c4a66f12142408424a66b07a409182baa667175c3235331838a005a997c11b002d4c562a79314869f1d6c98982a686930d2423d834ea65b1584296532ba4a643ac337531d80be14c24a0c69908ea4c744a053298686122a982c02b26094c9e00a80fca6370b4c98d53258ee614b2991c7572626491a215c5650c7210aa8a8c79f0f8d22fe3ac88bf22a2481294bc747252d42c626790b0a63b253c47b436f85ea01748e8877506d20dbc98e5321876606ba98fc05d05ea4a2a97cc2e90f05245616b92f8917f22fc48a82a70a420fcc30c81eaa63b0b04204c4090915470e169916506b2470a98dc35923894c6601a856b24794c5e00a812ca62b00ac8ca90e5260948b616b922ca62747043c25311814a0034096512188424482987d1fb04d14c3620b8464a617105c984c77905791f4636a87d0a4431ddc910492792fa249a983c3b303094c16396924aa60742f426f53018ef2105c89d52ff80d2443a97ec1690bc54806035910e8c13182490052fb8e561e1297cc75b254d04de09b807ca5ef019c21091f0a5071d1494152f5803a080403f52f38c421482498c699126225cc49e52f1882a43ea977c75b258d4bb605d86aea5d7019429852e98e5a1d543c152e7828601f2972c72b24094a2e3bc928a905720ac625496190fe25843c152e392c221fa970d1c900fd4b3610d92cca5bf475c03c487d90fa0e5c4a288daa5bb1db4299852ca46b01a491a45f98bf21aba96dc0690c8a14ba4b3c05312cd4b663668610a5af1db496ac05f0a59258e4bb8962911325d444452a3865e1ccc2ca92a2a37f46fc1cb52d382660d441cb52a584324a92968c01502654b3e10e92cd806202aa939c74124e54b2e3748706a4e7180c93948f3930e23cc23a528d8eda4a32964c5ed00560612963c2d124e14afe31092bea51f1cf494752c58e461f6295fc2d50ece4afc4b8c3f924e924ce48a8975126619aa464c76d0ace14b240ac81512e22322961c20f0155185e01880a48c27184c34e8616a5831cfc8d652bfa4c2148295ec6d104a14aee3c892b98e361f6295bc76b0f214ad635486a50c8d4ace2428374a5630a941cc91bfa37e22fa957c47b06e94ab64e3809f145d4a463b782f90ada4a42955c02b0bda056c28181c31212224e4ba8892a5531c34953c3f9054d4a5e01d9296a54b18f41eac41903d10f2e1ea83cb0915242e48585ed12ee24d433752a38f3a1ed2950c3dd03594a7e0ad81c2a46b1db42b19234a53b0d44096529b87fa491493a9261a4c2246a94cc73d0076157c94bc5a10a2d4a562cf85990d5d4a363a0928ca52701343b1441f8fca122a20ec41d083e122a4b8c8f912e1254e4bb89530e2d4a463a08794a3c71d948f1528f8f3e1f2a041c4d709150206040800101054a362af878ea517105c16052898042140a943c79f0fb1453e108914ea50b1da43ec5255a4aa1f1a941c7e110662022940c8a1115549fe18c848aa3934724485527d8042494a93dc76507fa0a9a93cc76d24ef158c2965273807e49ca93ac767054d459e3b79166a4e715a428c51d983f20fe48ec8080a4e30d5c152526f86a204ca936c03723191d8e3b1861f0a4149ae26c92698de209b2916c3f90782464c916526780161d2c3008518a4cb180c0d55263904a1dc48bc5261928a231a92fc6a50b49497631b86350d5d496e8d58956a4b30d6415252578f9249563918808a4a71cdc2f585028c9f15848d7464d8c9a1a8c327512380d6448a928c675249f175c325524d8fc21d2c392524b8bda140a924c74b0c0246c2923c3fd245949163b186250a41490e902804d12be490603f923f928a21f291ec21700b602aa215c77700be14ba214c42908fe10aa91dc02f029647ca91cc73f0f2948de26690cea46b18ec2975233801e002c0f252318016079a917c2d5054a475c03f522d8eb6014c153496782b607d41fc82a70386231444bc967112d48ae180856f015948a6032852c87e30a140d383ed87e211e41f652278d8a48963738702a1f701ac87d5223839e1bbc32552218c7214a290fc7410f1d487634d921b89a6213a0f6c1ed1d4a)) (q (ReplayFast.packedGroup 6 0x51d62ac8786a8e70ef413b54438e9e510aa38c6f90b9d51be4638533247e01f2a36c2dd0e720f0c03c946b916a09f2a16c03d28594c8639d9320a8d31d0c8d6546789ba111aa32c74f00824f3aa31c03d0e9a0f9414a5461807614529bcc55d26f1517e3218530a8bb1cbc9fe545b8e9e010428d5459898e433a8b7c0bb22dd515e9ed8080a8ab01f49edd23f27b5514e3ac8547003e51463979440a89f1e9c18e544d804201faa25c7230e36203aa24c72f0eaa450c9fe41378036011c09b544785de4bc2a22c63b0aba470aa21c0410a3151064b0807ca7774eec13e543f8b161402a1ec205010150ee3019170a8731cec92554378e76140413d858b063e47caa1ac04127a14d3e01f934ea8670cac1cb53d185e64f42a18c741281549663b09258a85f0cac06c542d85fa1d0ca15c3d9052950a60359148a8470efca1154278b16509639d8500a8471ce413e53438e764d0aa10c5830f55507e1d28426a83b1db491453bba7760612a0dc891118950663a085690f29505e3b0804b027e0d7ca0ac07d23ae0a92a09c7430f2950463b685630f29503e3b78794a81b019c9e8540b8abe145aa04c77b057d0cf61e9833ca80f017405554058a7e1e0a4cbc217132d500e2c88b4aa80301640a580b727654ffe02c814b042e029a9fec025065609ea9fdc3f916814fe601583bd04f948f62b7803305fe48f2953c053254d4fde3a68294a7bf00b429c93df04f94fd601693c1a78225629f9c3a5099e109a8e3c397238e1e1a9f8c69b0c954fbe25590c8a7db03cc2d453eb833e42329f4c1c902d94f9e02d821501554f9617f803300ba4f429f1c74305254f862649082a7bf44f44ac9204a7bb1dec99653db92be1e1a9ecc6a30e054f5e016873b24960ef487753d385be153c9e9433d867a0a3a9eac6210a7a14829e9c73b04f643b428153d18ede1d0c9e7c2c1057e0a548588292a79b1d3c14a49b193f626540dc89b0a79712041a553c98e9e0a4a499d2f30c4224ca9e3c05b042a02929e2c033051d4f0e3979142a78344f413e53bf80be159c05453bd80be23229ddc89111714ee601a856d01512cf6217842907f22cf29dbc197095a1b5427453b5805a1cbc3c1895921fa44f4280827b0b160c7c91d5321805a140c13e85e526413bbe3ad8eee8b5f1d6c16c82a48b5316a434f85aea6f704c49d99275002a4dea9c8c02b27214ece3b3805702624a741524a0b9416283432a8a06a7630dc43ba82c2a75f058499791f6a75b0dc490c533fa67e2f722ffc95921fa17048ce45f98bfe17e2979c05525e5398e1748a2a8ccf199c73153ab88a213b29d4c33b0f464b1a9d3c58b0f8d4e9626384eea7470e941f353a18ef20afa9cfc3190e494e7687287868ccf16dc333539b8c16146a9ccc71f0f8d4d061eb84eb08cd4b1e05c831c8ccf199c7885107a1ca1dfa333c66700ba443a7edc2cf12853f5e26684f28ccf398c2db86669d6f1ccc0598027065e036488385008f1329a432d8c408ccf3c249639341258e199c2998fdb0aca3f5a333c789258e14cc7eb805f0ac246a43298f150cce3ada3c4cfaf258e14cc78587891e294e5e3b4938ea683159c7884fd7a6823f5a7edcfb51fb64e561698788a55b07c49564fd79f661e247eb53938b1e46729c8c5ed09fd4e3e39e8790a71b134c24553658ec6187c9b2538b8d9220da9c4c8a120ed4e1e23d8254a70b1cac3bf53238e521dfa205c40b03d524560298914a3830f74306490b9216241a7dfc863121213fa7ddc7730a613ec6362860e8ccf013c3ad87891f6a3ec4396919526460d3c4ab895d1f7e0fcc09889370eee0a9489d835f1f7a3eec2f588411f821be433781bb0ccd3bbe8e0931a9d6f1e247da8eb71f611e263c4931a9d6f1d6c028872d232a4c541a7895707e604c498d8eef229e3ada3c4c1310f114e0e26c93818de2423a9bfc6c70b494df63cf924ca6f70fcc0f552e5832605b25eec02725c92bd639b850295d32ba457a81b717b92ba60dd81b915d14de63018518944f289c5a681b915a54dde23b842ca6eb00d49b9c7410a2d4dc63528706a6df1dac3ca536d894e13a29b5c4cb04d14da692d8786a6cf0ba47855365923224dc3365351a6a23c429b1c0bb01fd4d861d3816ca6bf0be402e80a8a45f1dd41608017075605b27d7d22f1f8e3e841698faea58f4b1c731535d8daa09429adc6cd26b3183c35485a6a6af1a9438152c7a69a4b1a9aac8f512191e264ab87878f121c343c353538dd609aa9a8cf130c423b5a9a7c60b212d4d3602f852aa697017c8c053498b0a030a9a3ccf90d5d4d1643588c6a687164428053419fae3e8c1698fb2a67f439498751c1a3824c3a99ac0bb0b3245ba899d30f0e5a00ac899531b80a20d5c3ad82a4a61f1cb43c153058ee614ba97cd26124e94bbe39e878ea5cb16448ce52c78b6e3c421f1c3e30c194afe3a38516a557037400b52a989a24a6e375908ea4871b2c128522fa45e3edc1678fa6a45f0b5c1748f9ea4331dd415f51d987e607a2004c8910011470e3bd852ea3031db4297517383ee4aaa86ac6b722e5432e0339334a173012c91749878a8e490a4bec2d523b125de3ad931a92eb1ca497c49738eb6470a4b8c239261d25be02b92be92d3150c9724955808e4bba4a7c04b258d253602992a8928b015c94d494380ae25c249fc4db2431) (q (ReplayFast.packedGroup 6 0xd466d86a10d5a00d42d6832f2c11320e35686a119063132b0bc5330f0d582eb058c70ac2b013411e823902660dc463a961385a21d9caf45611809a1ca417585470eb25102b07cd411a1a0bacb07560b8b261ab435085ab02860cbc037847d09120d2cb05560f80961d6caf4560d8a661564a448d4cac17055c4e956098b2a2e42b03c5410aae352ab02c5012c07472403e5601847a08e4af1c37102653ade2ca8eb6990700d401985ad1906578c5c755ffa27a235aafec415246557ee11d823903e207fc0f98cf5198257e620a81e4abef1b7cace55f598aa0b14aef82eb057e1dbc67e529f809207cc94f55f386b604e41cb55d18266451251ac17b146933fe3b782be990733fcae88c8299ff0cac1978cfeabe357c41ad83571a2957c635686a70d421aac64a8359228957be11e8239026557b66868357193557ae2448483132557a611e82390266438c1a881352829579e24995e5897e138aaf1c5930b1e31eaaf0d5dd0ada577eaef82c705ba315aaefccf105a23152aeed5dd05be0b4c67855dd99fa0b1c68955db8e221e02aecc5610abe0c1aaebc72d2881450e16f914322c5575689e89590f01574e11d823d002d57461968c72ab9f00cc00b55cd847a08e404094ad026a04ac63555cb8372097a8c7c6cf095e463aae4c77b00d65192ae3c3db0521571615682af0a61570e0698248ab830aac2298308ab7f12ec1ff84e32b7b23ac47f55bb8f4a1abaadcc6d1017e1abaadbc6b729e156d687080372aed077e0ec81df002d56361f2958cab670c5c1bd55b18ffa200c39255af89a21bbc0f0826cab5b1c8438c880eab5715ec2b9876d0a6156a635b959aab4f1bbc0e7826aab4b1bbc0e7826cab4713440ee8268ab431adcacd90f70df5567e35486a50c955676131911ba2361beaacdc49d01920922accc7a10b11565e0438154ab2b12d441d55938ba6195c2fa55558dae5552abbc6d72aed56460cb83ecaa2711ec23b82ad2a25563e6dc8fdd05b23ea2ac6c74d052d55f636b957c86fb1bb4427437986fa12041bc558b83324af2ab0c4ad2ac1559e4109566ab13133c1559587a66e0ddaac2c1d30455560e3a18296ab03135c428557f8d96429aabec1972aed55ee07890e0aaf31b2437488590e0d55de25a84e8aaeb03c412855738dce19e4381555d8d925572ab8d49702a955be42a80aeaadb177c0b650d189924342ab5c4a9107955a6254885f09e513c6251845709e1553603182ba92ff55344bf556783aa109aab2c4cd10b613c2ab1c6ed22ed54462669510aac3065c127550582de5412aafc4c9219d557642f883caab71f9c2f15559882a019c88e54e589465392aabc85d259543ce8798364a9b31d2414848e9910623a41ff50f39162234a47cc6c529b1239607890f291bf194c3844697878e237c47288f311f21a5c2fa46bf8f621afc4185555896a20f249ec6bf1279554e3f990dcaaa31b9c383554f8dd2214aaa6c9290be9552e15b91f88e2f21ac38b55498122055a9d5c4c72755551e24d87f31059551622784ecaa870a041d383e6aa831b1c381553981d654e2a9fc31109ae0deaa9ec28107cd54ee3b7878eaa73037c00b553785020c0aa9ac3a507d554ce35285aaaa6316142d585a72a5f1d1c28c552d8562108aa95d0a9105d54a635485aaaa4f03cc0ab40e38d96038aa92c6e910b21c12071c8a509d200dc0718189002d437624d90dd1059548e47588acaa431d2c28b551f8eea0af2a8ec6cb09d1546e031837a9d2304bc74854cf8962533aa8cc7710365545e2ed816caa2b0b2c7f5551382420dd2496c8a71259533e36594ceaa23216c279550f89421b0c3d6882eaa1b20cc1a3550b85020fa2a84c4a529c9541e2eb8648aa0b1fbc1f555038dce19e43825501a6ae16aaa7fc19f07d553f60318016a98f1c74a6354fb80b204caa7cc0f3069553de375909aa9eb12a4a7254e389aa538aa79c4a529d553c60bc8246a1bb43741e354ef87de53b62428346a9d7133442e84f2a58b498c3b892c4a9d3069427454e78f622b327ebc4a31fad539626484f2a6db1b2c9b654d98dce5362a71c123253553863628704a9bf116c05754dd90ba536e266910aa9b319c438254d78ede0af2a6ac77725a9534e3a68290a9a3162435754cf81de0952a66c8a11131532e1a283150f8d53263a2880b298f1c8c3e35081898e112484054c5807a0a3aa61c85d015d53061558374a97f1d0c14850f18d9643c2a5ec291051e1c6400582bea9771b2c12a54b980d214aa779c4c708a213c26c4cef32972015c02a8d88a9733bcc6e280531b153bce024804b009a3bcaa5bc04b0a8a1d9c03f91b90a414ff639d93fca96b083c8fb54b38e8652c60198292a95f4d2c2b381d501554d2e2b3934aa95b011c09e8078a95707fc9fc88b5010152a6016942321da494a126c037036208dc12686aea94f1f6438d878ea127018484954a582920202a51c767054952869fe81432395527e91f8080a93b058c1d8549b852e03ec0d65499a89e122aa4bc0632761525630288bca5a3018496881eea927007c0a191cb28b952460a28080a91f1d6ca46c72f0f05522e374884ea913019499254878ed2504aa42d2e124a5520e0ab89c0a90300e40ab4af58be22bd29d6c063275951fe3ad8784a8fb129c276547b837a2192a3cc721258951de00e85512495) (ReplayFast.packedGroup 6 0x43f49c892771a21593e0408b730402330c91a8d10ac97006cb258d0d19e24ff4b26d0ed2685592e00d804b00fa21dc43a913d0262496468093fd1a8559266868cf10b220cac5c25647a292306628e880f19ae122411d847d047a32046318d130036050c168804b2c8e356c60c8d41229a0d1467e8307065626dc0a8960d29421c34af44c1980960b440a1801b0b22153403e887710ea43f409885010e1a253c1528c191941591e02582d10286006c11d823d06b2496446188c711b248fc1cb807d0656153467e914d1a81591611d8237007a0f6410f81a8ac870b9c6995641abfa3332b1fc76b10a558f668a8d0f2c7716ec64a5637a2560d12b1ac3772bdd58ce00d802118f5575e3b795d6ac63336c29d8cdcabc711f424184ec93c327844f9838313a9575e17b8790a337466c06c55cd803e006c639558d8e7a4682a2ec2dd27f94a4e01e958ca37701348dd9292a8930b143c853058ed21d2411e823b002e0a0c3c84c4f85e61e42407cc8328921e7c407853319ae122411d847d090e1aac11e94530e8e45341a295cd189a3154195802505be517429f8555116e317c63088870ee652249828c4f0c7258242c587250a261f3c3fd87ecab9b15644075449901e08ec11e9449229a514e2ac854b18b951264078cd7047a08e42ac8c4d18ca315419582df28ba051c45b88d92be60e5c627835102ae04a2980c133029933466ac92e91a7d319e0988954969f46ec634480f99ae314c1758c67190605244078c7f28a6575c639872f003e573491f895f0f061d4c3ab930119a1203e66b8c532892578c35686a1047a08eca24914d0b4e320c3a48c5319ae05241758017101e1e7c3e5831f05062d3cb18887911b2335c4e2839702a230661a895ee969f1df42bd8b4e901f1ab4350823d047651248a685a718ce1df44078d3f0af6164460c480f99ae314c0a49449047a08ec00b803d0d5a1a848a685a704e60bac64182372c6a32d46a196370eaa1e0c3958d452c7621dc87e9633146e203c0ab89c4901f1d2414282830f961c8c38f880f0d02296e33a852e946f28b452d8a190506034c51b563383e207ccb19563b803652445b981f12bf358a4663544999ae314c0a48c672c7a512466995f92c7558f600d82eb047a08e43ac804d292616d42db8d01192657a4099837119e15126175877d0d5a1a9c35086ab268e524ca24804b008e01246a78d0f193a33249d693b12c1f105418555e380360bac3be86ad04761a8411e8239229a169c2ba963d1a7a16d42db8d431936578cb07563d847608dc11e8bdd0b224cfc4898b4b156a1d6443f8017050a524401e8bc302f232dab1dc2eb2926512402580471ab23444b008c9eac73031c4315637803625644af90fd247e52445b981f12c6758a4b19563585d658d44ac90fd17b958d6974930f0ea61d5c9808d64ac6708ec11e8cc1229a2f7466356318036524409b807d03e2012c02496291986580464755f985d60caca2e9493116e22ec023804911b248fc1cb949106a207c4b1495ef191d5736ae6807d03e20124afc55d785d6514c11d823d0e92453400b8c7b003200f463695d72b9a2dcc0f895f9ac5231baaebc877247e43f44af8af525d24c3c6438c850eae1d6c3cf8c8918ea1f848cf5453847608f463e94530eb201348a68c7b0042575aa29cc7318fa4f6e0269452a62b01f40268cdca60318e429852a185be5172904c6392601441e284801698cf335c11d823d18ce441c6268c5d229a315416f945d227a256411e823b229a315416f8786a20f336c66b82eb047608dc11e914d220e31cc397801f0f0e25644af913d247e09f4ae683b303e207ec1008c6f18da00fc904510785d6441ca2e913d2c65441e0a1823d0476453417593db003608ec11c949100fa07c410281fb009633d466095f919e133461758c891a0a524ca24804b008e359468c9601194d319e6338cd698d301342904c6798ce0bac9ed8c6705d658c49ce82eb00421cb427c89070a06494c2f28cd9220e050ca48807d03e231a402582371a2e4a846574c69a20e52440fd81f1047608f463482ef19a2010c00b4cd1846e08e46685107846e31b464383dd035a07c4108807f009231ba634c2370472050ca48807d03e207ec0268c6919a355640d683dd19a131a665b92f11951319eb18872d189a316c0139315058a0b7c1698c5518ae31a4483925318a2518c6334c69a51631a43ab9106a62b4c543a987550eae1d6c6328c6918ae105c94582c3292e0bbc1a88c4f18aa04e419591c6a62b009c396823b046e1e1498a895918a243f489e850324a64ff42f28c6718aa0f7401e81b0ac630ba4b18963392b21e1ab18c2e9047608f487e913d120e1e1c4af923f2c5e313462893fd18aa00f400b562f80420814a4895ccac5b1e7c8cf562b859a33ca8e0c23b046e1a8435581ab238206a2b14c23b047218ec0f356278e5a1cbc68f804119e55896419848908fa495c406962385120d12b0fc04d05c2587ab10c2d52c3f081403f561d8912120c11e82390ed21dbc1bb8132ac3717b45a956198476120c243823903ce07bc10c8424a81f1d042b4940e9907320c66b560b828e16444e94c839906338a5b9c04903e601e251ac47d046e121c5498b8d162a060c51a8b7308b20f9a51aca3515255826059813901b1320e23e84890696574cb058c531906)))) (q (q (ReplayFast.packedGroup 6 0x32da548c23b047a005c23e848904e60d1466b82dd003605245008237007e142428889d115222e1c0a88b15196e05ec0c18081116a09da58ac2dd003608f411c804d0b6a528403e870d10ee44f413b81332bd2060c6578cbd05564ec2542c23b047a2c545899107234d28a666b880f14022ad464186ad091211f435386a10d5628a41a293470e7a16d469d4a299786006c66b81491906203c5008ab50e7a1ab411d86a1047a45342d38c1914520b141798d0f009601f443b8875110a04c4b04925918c128a611e823b229a08dc65c8b1516962a142b98017007a0a2465b8b3302f2060c514868116a532e61688c2f1a1d306602686ad0d4208f411d914d0b4e2f0c00d8cd70292203c5008ab519063064173807d0b6a21dc442960919723186179823b047a3184895928e99731ab435085a71906335c4078a01156a1cf44e081512c3a1e4260cc01b1832315c2da85b7272e318635684890d4e120c35086ab047a08e41bb95d098af1cf4617c76f0f21306602682c505e60bf468585b70ece57a464c4bc38036335c641880f14022ad439e86ad04761a8411e831f06562f0c43b887521fa46ac62b8c61229a169c9478c19058a0bf4697804d185d306611e823b229a574c01e8c190b6a34bc69e8cb72b8e2bd46a84c199a86306469b8af52b8e358a630c6ad0d4e1a84355934719ea013463082f722ce4a2c66092451a09318602695df1971315e5e18875026221dc66b832b063e006c641880f14022ad439e82e718ae31842da8c2f1a773404699d28f190e469a65cccf10b6e1d9caf48c92990f1da411d823d002e14243c74c2f8b6a43f418f801b0d5a08ec11b86a70d421aac11e914d0b4e4a3c6a185010e1a1cdc6b185b72526451465e95e91a2a0bcc6174c61a1fa0cac18f86ad047608dc350823d19f245342d38d3d251e14046a7873724b23544687929305e632dc617ca85018e30ba62bccd705ce05244078a01156a1ab411d86a1047a01340258d0f19f2453417985a729052f0e66b832b0292203c5008ab51786013402580491a1e33e466495d322ce00f46978cb705ce07fc0404bc399ae0cac00d8149101e280455a807d00f60b441738bc31a1e33e46979167285a33240f98cb69787335c17382d1065608ec11e85b50b6e2f0c8a68cf11a0257d41b88c929787335c195831f101e280455a8c830d5a1a842d3928f1a862f0c60ccd011a6e50b465e4bc3803608dc55e80c702f605c47df4ab58d5a08ec11b86a1047a08e46408c631a9a006c0a48541009a30645e1832b19fa45342d385751a822ad40638017007a32ec617887700fa01ec16882e703e207cc68996411a6530be87e886502ea13fa5e1cc8118c635340a48c19009a150400d86ad047608dc350823d185e33f48a685a70aea350455a8b85002e00f41448cbb178605e40c1807b18a3472427f4c2f983201342a0801b047a08e416e85b500fa52846ad88770e1a2214b048ca12bd204cc1b88d12983301342a0801b047608f411c85911a82453467e82dd065601f443c88d90b6e4b4c6504a01901e28046704baf8a9a5934a2e4a3785ee4e5a500cc830e7a280435386ab229228dc17b92f128224a2c32595ab230128de96e8a3696d7155c2a68d3e946f335c6288149226a158c35686a12292169c500847d0d4e120c51b84ef0e022dac5d78d2d1a7634c42c886f9185d2ebe1738baf0102081466f4baf90f2236443b913d05ce08dc5d784dd1a921644a2e8b5705e6341a5d7caaf17fe034c1cd4b6b8d421a9c3808c7918fe322c26e86f9181d28de62891350ac61ab435091490b4e08f411d80170032335c64186ab146e31e463d8c7f05ce58bc43b90fd24a6321c41996252992069c3074a3799ae314489a85630d5a1a848a485a7047a08ec50080170032320c11b8c191a5a2ebc17394a510ee44f462b82f3007a28dc87d8b6b221d315e244847d068a33dc3e69423106635125c7c32b171d314635686a12292169c6268c5d183316446194baf9a5a081469f4bad997208146594b6b83aa08a2500cc1925ba2eb45008c4d18321db4641873d0d5a08ec35086ab047a2dac3cf8baf229a005c2d38c5d007a58dc3e5859118a2158c1418c610c1e586a5d7cc8318322dac3cf873d0d5a122423e86a1068a4a342d387ca96d7280462b8c4d1832335c244823b08fa120c11e837718ca0d645d7914d0abe0d1462a832b16d52ebe62686ad0d42169c62e8591175d2eb65008c57189a3064641873d19ae1ab4244823b09061a84355823d058a0b3caef8c5b229a50b4a0885a718ba31443078c610b2217b49cb837718ca0d645d64a019906306439e8cd70d5a08ec35086ab047a052493b82c505a20b9caef8c751a164534a1694110b4e34343078caf1a2216442f68157140149de66b81491832320c39e86ad091208ec23e86a1047a49dc63a804b2ca2591c2d3963300fa21d409892592c9e3212b28d2770a9a591c63d527798324b7493b5433a86633da96fc04b25be4962b1bcc830e7a122411d847d047a1e7c3e596370f2549de66b81491832320c39e86ad091208ec23e86a1047a591c2d392772c9f1e7c3e58345002e0a0c9cb5277803608ec11e964b002e00f493b804b00fa21dc43a90fd026249646a18cbd0b224e4493c8d58a4ef592c11e823b002e00f400d876d1a1a32bc2c8964f10ee) (q (ReplayFast.packedGroup 6 0x33841698cd496a708ec11b926496972d2c68482eb1a252d2e16882d91a492c4e4c689c6952708e44d486ad09121a9c24186a10d560dec4dc8117192e4514af885b500d63272548d2a1139757fc1cb4975a5c625d24d1c4dd191506ce42081b2933f0d648df9258801300240c2496f8a8a25ba4cec1fb0c4252da4c6c00319ae31c409c81431922016462940db805a1cec54893fc81ab036c06a85390a9e352a06dcd3d1a82150c69f40d59a9a14dc6ab40038d5a1a8400180d513a6169c66b8489047611f411b8487047a31c40a3899d05f20bd41788345002e00c4049809b012e0f9c4d18a930a96036c65a899f131a05e44e54a939a8233f4195960a952343b42804a83a7864a824e0c53f0a9634f24ceccd71506320c35686a10006274c2d389c1272e31c40a38489047611f411e801700660d14548899d17ba244c43692a119a52676019823701b62d2c4ce8b129523152c06d8b4b16312a0e64186ad0d42000c4e985a713824e5c66b8c71091208ec23e823d1a82164400b8033068a2e3c67e4a2989b6119a4e0c00301aa274c11d823713822a0c16282f505e228a46398c81190a31ec63c802d0e5e152c974895921fa44f4281827d232e17941d98c6d006206c2514ccd70006035454182f115262a4451489d095231ab466b800301aa1a844e985a713822a0c23e848905e20d145498a912ba52a4e11d823d0ef6005c04d852c9507000c11d823d2b9e335c00180d513822a4c35686a113a6169c244847d068a574c00c803116a61deca0483511506051c5c2960b012a14b25c2cd4119ee2d2ca1995ff25412a0e6408c7b0a962a0a5a9c6ad0d42169c5484b4b9a820b7c67b4a91952228d42c8960b012a2e1429a854b1a9928d651a8d3c95272a4c591c0332ba52a4e4e980db1526152c640832b19f92a4e4e980db04761a9c355823d152627443bd8017003200c4541832b19fa34043aa933f05d233d4978928b0a6214b42b2864a950708dc6398c81190a31b439d82df0eaa44cc97485ed12b231fc89e856504fa060c5414a938a3a2a44514c32b0b6a340206dc0db18f5270606a876f00060be49c78c8292231cf43ca48db99a60b6c66c40d59222203c48888db0006035466e887d8ac2522206accd70006035423e8489068a21f435686a10b4e31c466d8ce10a9627024e8c6ad0d4e1a843558c7d06564d1a43ec87d1223122406a800319ae320c241837514522744af88a8515262ad495088bb1222274c5ee95ec956b32841ab8d12952733c41ab8c92950b1e7c94249d199ae28a40a3848309120dd446d847d01aa0d14001823b047a274c5428533002e2744aee8a93065633dc2a58cfc952727240498b0e93a31ab435386a10d56274489a8a92950b335c5148147090612241ba88db08fa03541a280030d5a08ec11b86a70d421aac11e85a7002e2a14aee8ab50ace2a4e5498d0e956b577435686a70d421aac89a964915270b1c9a34a85933a268c0498b209453120c244837501aa000c66b8c7518d631cc163814106ae08ec11e801713a31ab435080350b4e27444ee89b90b7a026c4ed49d1812a024c59085bd1645236e4e888db140316dc63548db89122744356847d01aa0d140018cd70d42236c4e985a713f21644ae98a0106562e1404a960a940316dc64948db847608f429a88db13f316dc64d49d188fa122406a83450006335c35686a118e2203c43e89d30b4e270429f85351a812706aee8147046e574c4ce89a30126500c66d49a393f2268c06989d0933b026c04a899d1382034c4db49d3847608f446dc035002d21f6641847d091203541a280030e7a587494791d3234d203e24484832c69036e1958cf681ab08f411d95cf0007274c54980db19ae203c5008ab5190616f400180d50b2231f45428a9081ab34f402685b50b6e350c64d879f0ed21f641b896131a19000e06d89d3152616f466b81490b16203c5008ab519061ab4244823b08fa1a9c35086ab047a45341a2928f152221f49a38d4f05ba0cac51488d711b6221489e923f04ee01f4a52800301aa005c0bc803f196d21f635686a70d421aac11e8239009a16d42db8d01228a0b74195813300fa0d4443e4a91952231f2549c23b047a57348a6963293a7036c2c58cd7101e280455a8c83091208ec23e823d189a317c2c88c5d229a0d149478a9281b7320c66b880f14022ad4356823b0d4208f406d89d318aa45342d38b15260a4a3a4e9c0db13a52cce22c8302962b2a4c62f49d39402317c4e98a938b6a31924e9c47d091209cc1a28cd71906203c5008ab50e7a34ca06dcc8319ae203c5008ab50e7a1ab411d86a70d421aac11e814913a614cc2a0854d2c0e31f469e9273229a32dc9a382dd0656036c51491a11a9d28a611e82392be60e5c9378c9c81b7006c46b88db110a44f491f80d901b609dc001817900f1274e66b81491906203c5008ab50e7a274c63e8a29058a0b446178c74952316d46424a2999ae08ec11e8a2918e64534b1985b5190a2a162db961518d528a60268c830e7a122423e8273003e0d1403e887721fa509463d85b5190a321c94749d399ae203c5008ab519061ab4244847d0d42006c5148273175e0d144e985a71a7a4a3c51ac5b51a85274e5e18cd714520b7423e848904e60d145428149140208dc5488a9313a6574c5c28151007e142c5c68a35162a) (ReplayFast.packedGroup 6 0x27f403e83090af221d443c964511b232bc1cb815b2c710ad60018045131a231c91f807d003631c209bcc61026e006c15a85411a2633344a28d5e856b151ca2a4137990231bc63a8c890a8e251208cc1bd02320ad409b8d4c94031dd494341b383661a9c24184870d561fb4419884e826f32746908c6118fa338c2ac813710ea04c498d8d0f10f223643a48003001626346398c5519390ad608c81bd000601144c68c61056a151c5898a01003601f443a923f2356257c2db8baf008a019c6479245194e1d64671874918c21e7c8cf8ca5280931ce3cf87750fb20d441568293063e0e5a589cb1300362802589c48309120dd4037800300da1d642a38045131a318467186ad0d4e1a84355823900fa21d409891ab0a4218642db8c97192a496493a914507e61e7c0f48b132822329a589c07d10ea04c48dd91e3193e086464c4ad18e5a140215ac003008a26346308d251902328400d854100fa21d409882b5199a019c68988898ece253a15acca11902000c4c68119037a01bc0da82b500d9218e1a89286856b338c00585410b76356c3ba879f008a1d2415a831f23460a4a15acce30f3e02cc00d8c6108fa1a8403e887710ea22148d580d9248a162c6af81b30f8d04660de8003008a26346308489090608e48ed95cd194601f443b8875227a46ac58982b506a20dd403382ad0232349467e8c8119423334a50832b016621943868ad1037e148208cc98d0006011463095cd00fa21d444491ab0eb2148463b8c9318e633040598119037e218a63bc98d18c24f6a589cd4d1a4227448b18cf8856b000c589806f060e0ad44c68c61197634ac9ed8c769a574a1c6714cbb800601bc18382b500ce26340228c612b9a338c0de8ca300fa21d48d58877227a349467e8c81194233349fe94a10b7649146a087391ab6357c9be8d5c994715042ac8d4c98ef324c2dd8d00962731844c6806f029a27120dec00300de31840358065037a0c1c5894c679a2634549748d0c837b01bc001806b2a360c24241806509120dd40348045131a054463b8c67037a156465041bd98c215646408ccd1a262ad400d80b30aae06f46ab88752c8a2dcc65d4c6780ca01a4035804518c2319c6408ccd1942344c55a93c298cf3184035806900ca08e492695f1135a276c29289df18ce32546478ca318d606e400d92de98cf34ac2dc887518ce3452926cce30f3e1d243b9872500ca01a4035804518c2493464a8c8f18d61d6c00d807d10ea48fc098895f248e1e0c6538ca58e561f84652524d80d63184695887502624c6c66a4d2b826e31c263bc00300ca01ac0348c6119c6342464b8d2518ee33143ad801b0ab2505c09b8d2710ee21d491f879f0ee643f4098895f17ba491c68f8d2b249a4bec694551b800601944c6806f18c20544549848300060194244806b06ea338c9d3c79f0ee61f62589c151162531866718b4b858a333ca8d8b4b2bba2974001806b058a333ca8d95dd14ba000c5a5806318c20bac65085b71a993186667951b16960b14aee8a5d0006018c3a4800b05260c7ca24829507b60f640338045131a11f435084870d5631846908c97196231dc66280b30b7600740f98d2700f61e7c8cf88770fda2104442883b274e0362aeed5dd1a4a0b9467955dd85d60b7467e551b91b6314aa24d44905da0bac68e5449ac863492667cccf0ed65122667d4490ed2333a52ec03914b9512639e9448a5171224241930b2a364a2aae8c03f16a5573e01b814ea86707541134b23841e029252ec74906820a4a46dd43319aa017452e8cd71646236aa19ca5d19b20b3c66b536fa1c62e160a5800294bb2e1452e82c526de0264ae9536fa6de0244ae9536fa86602a25c2ca5d058a023402e8b850e7a4e5c9b78ccf89061a9c4294a5d858a2974ae3805900ba017c02d8cc3198a323c66482d3199a4e5c2dd8cceab8f000c01795d294bb2974a2ec00b286700bc0014b8788fa1a843e687cb0e8a20ea52ecb87058a5174ae9805900ba017ca1995c714ba47062b7879694bb06d435386ab0c92470452e82c70ccd571e9cb948380be0164a41545d970e274c3a381b5058a1a9c355805900ba017ca2e9433272e4dbc328866729060b1cb1e548398aa325aa19d5dd286551762b695e128673494b158d08970f0b143a48b8705252e365c68c96a8231dc43ec54098ada1e5a5c3c3410006016402f82c5170e4e5c62e4b87970e000aa01cc970b6e348252ec6ab0d42183c35381b50c9234446878d0d195e18842f681f714b9096e8e492f484b3096412d8940a7771ce41e193baa787006c09b80b3037a21d29d8c2fd28214c16168835703f20fe4a5691d705414bc6482827aa5a708ec11e806b002d4a162af91a0a4ef1cec016926fa39609ea932c6ad046e1a8411e810301fa00ec2d251d38eda1e428dfc2cb00f906f64448131054204640de8862a3031a0c33c8528a2670b2c2ac875b28a127761ab89dca25704d4097510780ca57ba7dfc5412c1934ee00581329a674d542804ccb80c604ca65cc0650265321e36184a1105d320e2da8d2098f74614632d08909c5318669285471a41317e24186a710a12b4e590811715a531765d78c558b7231362db8d4e983301aca044901919a24025e1c5b919092ebe35686a70d421aac8a285b519392e3e32e81b919952e3665082d319292e1e02e8b8599ae))) (q (ReplayFast.packedGroup 6 0x300a5c3cc6119c60ef4568947328460c7c6a2925728ce35225a9cd3f19f634c4589c73b29552b4639d93f8946f1aac0058ce30d4e0bdc8b38a372516192c8874a358016000c01b8caa92ab002c93c49458402251469f413780164b7408cc06f19c6046409b8533252e514c670494583e207ccafc486d8072005a09bc13719c11d5e87e943f02090ad609e807c826f04dc08c8c61056a2514005803b006e00e44aa8a3519ae2b44b008b130e5a2d4c974930f1a0232f43ab94ab1aca34dc20b91f106a22e1c486891311b221fc4368399010209f426d81f122712e1e9748af5120e358c9048cd096a7002c11c895912be43f489e923f0a0601f4040804903e22d4c65495fd2c522eb25a9cb532bf52c4e11c8cf7196a1cbc6a187550f0625644af913d247e465c0408b731a5a07c4afe8cc695a3002c01d8a35007200dc6308ce3162633dc65a8c9b0e5e011c03e8877247e44f44af827d0f060f0c3ab87551a8a351c5688d429627002c51a8039006e01bc6308ce3046e2e1c8ce858b02aa040c18f8c6710ee48fc89e895f22c64ba49878cad0eae2bd45894c6780fa011c6484b878472244c87e887f12b201f4040930f008e01240f88757191e329c210923296a705fc13e4b139a0234146818ad18f3e1f843a2919e946b08e409a8149027e479c64b4955928a002c4aa8135029204fc89649558232251401b800b056a04dc630895500fa0204025804903e232bc6619629040234424aac119128a00e401b803b056a04dc630923f12be255451a804b226528d691f895f10ee43f46308ce31a1a319c657879f0ee62bd49878d170eae1d1468c87e10e49255667b8cf10e5a51fa4a2c2b5026e04646308ce3047608f496989450b16168451a8ad1170e01f443b887521fa04c45a9919d1a1a255400b806516252e1e11d823d008a005a568c119056a251451a813725a631845c38ad0946b338c11b823d026a052407e8a3521da2d4a5c3cce30b42162c6308877247e43f44af919d291e34324a2c13725a60ad408c8c61046e08f408291eb063e04d44a29163117648fc568c07d009633524a2d1eb026a338c11e8237020a0d049698c6119e633c4025875b00fa21d491f813112be25542d7930f15a10ad609b811900de31846718237047a0064010801f003a25149698149056a1684082831f068233c49ca91c715a32c4c1a89106856b33dc65a874914ba0d0414b83d9061104de08c806f19c604dc3cf82b515a20064010801f003a2e1c639c5a119b52e1e11b823d020a0d0467b8cad0e8e4a5c28d86030af12b465688c6102922e1c43b9314970f05246308ce30d5a08dc35386a10d5608f487e913d18e6336c8ce858b020a0c7c1a09163170e4d1a639c14900de318467186ad046e1a9c35086ab047a1d1c2d092970a3604142bc8601063e0d048b193471a0601343ac872b00fa4b8ca024ad199c61e7c630800b007600dc01c8c8118e6162c0768c7721fa2b4469e8cf702924f6a640c039006e002c630831f01d631dc89e916319a531de63b823b047221dc48b807d00fe04f40f88cdd0eb2148430c90e303ce32340f98c8e98ef08f411c804d0096011c6878c9d06e204a2639c039006e00ec63082370472040c09a8c7310ee01f4040804d009601240f88d3d196e33e46878cc90e5a52acafe8d2e98e73184671913d18e632d467b872f04fa1f2c1e187451a8931ce87e8ce3170e32dc57a8d5118ab1d143e54b8798c2013403e923f12be31c215acc6119c608dc11e8d21009a0ad44a2807d10ee43f489e8a3516a6041401d80372c4e347c658850315ea17946949257170d2d4e2c585a1233a347a51acc6119c60c7c1a0916319e5251611b823d12890ad66718237047a04d415a8019004203fc2d08d1e856b04d46308ce3046e08f415a80ff01fa162c2d0831f0682347c8ce8cf3122621b48b142b58076347c3ac8c610bfe4c3a09bc137029228d209bc11918c208ec11b8239026e31545a98d4f0eaa0ad4974872d12b2257c87e923f0a0601f404085e5008a01240f88cc903ca105469781ff24da32da15acc6119c608ec11e8d3d0076005c15a804528a12d4e6308ce3046e08f4026807d10ee48fc89e895f0b6a31cc6388d4316a616848b1831f020931c63ac8c7098e71d64630803b1a8631c6396940498ab338c11d823d0032008400f8b53056a16eca7e8b12856b1ab411b86a70d421aac11e9347056a34f25a9c237047a350c15a8d00962708dc11e8c9b056a324a4a2c019128904de09b8a359906349a4a2c021003e347c67982b58b420d040824137826e0464672804b18c2338c11b823d24b225dc4cf88c70e5a0c7c91f807d003204142d08a34826f343c2da8d148233046409b81bd80061224241806306ee01bc11c8157025d04de671879f000604640308063037a31847df82b5026e35346898ccd128a50446af4137837a04647df800300c20114005898d18c204dc463923f11ee01f40409633003600740f88c7d18de31b45a9875925e631fa09bcc61037a04647df82b519c61e7c001806100c6504409b8d0f1992491c6a94137800604640308063008a263409b42b580060184031804506a204845898d4d1a1e0ad42d74b13800601144c68b131902344c00d876728292c4e0018045131a01bc11b82b50b5e342463a8cc32926006c67889c5134a) (q (ReplayFast.packedGroup 6 0x8e429f814113bb2b4c04390a513b5268e02c9402826f04dc670494f826e08ec11e81bd0ad651744a78d4d002e01642db8ca0929f268c4a789dc93db08dc11e89ec93bb31846718237047a27744f6c34101f92776001898d13b9268e63089a30006263404489dd811e27124d1c53318c2338c24482370d4e120c355823d129e03f407f831f0b161ef4ae9805d00b2016c223837528221944333872f128a264e4fc8d3c928b00b44a2494f8112574a478caf5078643ba09bc119026e15bc629413799c61cf4a9d8ce30e7a468409b4763931a122423e89c913720bfc1a24137826e06f422380870f2d111e244848306ee111a0dec11918a506ce016873b04f504de08c80032ba600bc58a411999c604dc08c81b30ede14cc97741b399c6046409b85332b1a04dc0d9960719c604dc0d981bd0912120c1bb853319ae04640378c612c624a5c9398003131a0114223815100c223c4463923f0ec6006c00e8c6c91e349642a08d0e8ec7150465b8b731991111e11c812f18b906f62a08d4e836704dc2998ce302321db49774137826e06cc66e4137826e08f411d8017037a04646719299026e4b4c66b8c61091208dc241823d008a01a4032814906ea1d8caf8844714ba0d0417e81050b1623c4010807d10ee21d487e81310a021c341528c950b723452478ccc71a1a350c696876112f91d8e3b69286888f05242238237047a34046a1801f24ee01f418f8877020a43f4a134447846e08f4223831f020a162c3b19259118e48fc03e85b90042326a3b1ccf11a1a007cb019424888f267c67892771a1906f666b813719c6046439e8c61000626340de876325a60194a05844723b64a3cb258bc318d51d8e6308cd70366000c4c681bd008a338c08c873d18fa006c03e887502621d8c0318d0f24b2353c3cf8769129d1d8e4c98c5c888f318409b8cd7000626340de804519c6046439e806f0912120c969806900ca502c1ba81512c6601f443b89a3088e31d46378c6b260a31e2223c4870906108c11c84471a1a330c64a8591016626cca3d89ec888f23c42238cc70ec6323a4d1c003131a318467182fd272e2a4a478cd2d19321d8e2c889dc888f120c243842f07f24c142118c9b0b2227b20ded1a70232111c9468003008a26340d98cd7023231846718c7d2b1a006c03e8875026206f2223d1a70b16000c022898d0366335c08c8c6119c6157c2b48c7d1a96006c03e887510f204c447a81bd1326018c0308d0f199251c46aa884124f6354a0dec0451a9e4964687806318b906ce66b81370232318411d8237009a06cc00d801d037a2634b1995cd18da49cca168c7f18f20814040887510f646ac4788763191228d40d883b30b6a321442089a3088d28d608c81bd0366006c00e8c6d2c6649cc63f804d18c22634ae6942d18f20814040887523561d8c644887b126e04c40018cd70bca19ac33786210df231bc645806100ce210451a41bd8366007c0de8cd2929f1f1c51b8724837b338c09b81b3004208dc11e834118e604120d9c1b30a3a335c09b8c61037a317411d823d29f90e561798a5c837b0134244848304720ddc568812f026a01f443a8131129d06ce0d98cd719c6046439e8c610f3e1da40de87c70f920c7c1a0839519c616843b4879f009a31843ec835116a60dc40a4927713f12d4e67185a118c20524026807d24ee21d4686813129450e56026814900fa21d409885b70fb2324c1a88371294633c20dec1190ed2338c3cf81b3009a04dc39e8c610912120c0de8395026a01f443a81310fb20d44a518b53233e0dd25a9c37119a90e5611b823d01fe1f1407e41bd8ed228da0d9cce302321cf40de879f0ed21c940d9800319c604640de899300c2018c39e87690f3e0134630898d00fa21e446c8875235604c466b848908fa1f2418f83450fb20d441ca94a31986491468c8841272e346c17e84dd1a15264e3b4879f0912120c4c993970ed21e7c8d18002837b06f4568c6ad0d4e1a8435585b50b6e451251ac51d2c7a57c4a51494f99ca496466a49458a0243b413d4137826e335a407cad103fe490445d4137826e203c66e85b519c9203e08c880f0ede002c0018ce30e7a1e7c4a7919e901f251409b800b0006338c08c873d16a6002c6878d15101e58ea4a2c1370016000c67181190e7a31844a28a3516a71e7c3b48725129f253c51bc79f036711f435081b2946b0a6400c800b101e2ebc025813d00fa21d40989259189925160058003007658c209bc00b0006046409b927900961db401c8037007600640058ce30e7a31845b58945146a32b40a4807d24ee21dc43a831f21fa04c4a1292590b164a3c65e4a3580762dac0258039003231846718a3710ee21d487e813124b2052451a94770a0233ec6ac858b24ee0c7c9474a358072338c39d8a351a0128de0a4807c946b1cf423e86a10f3e1c940d9894f8f8e03e43e4494596d6012c6308ce3196a33dc69f894502924bd496f946d10ea350c6a281310f3e1c943f08d470eca253caf48c9a826f052409b495585ee4e3a09bc1190016000c01c813719aa255401d801918c228d451b8b530402020443b887b21fa44f44788b871a5a50e467a4b878016000c01d8037007211f424383e70d561a84307801919c62e1c67b85ed15ea4e44681858b175a20cca644bad88fa1a9c24186a109de1c0468384dd0df2) (ReplayFast.packedGroup 6 0x467638c92b8a3230a6c21b8fe2a2eb141c69f5145890a11ec1f45139824a005a899c28701460c2a896c18b002d443e13690b703d5441e1d487eca1e70fa41f5803d0525227644e8902a1c70e9c00b50bfa15a0ea439250a58d9a1414685860c9f7f461426290f29d6f3adc44f4eefa1ae20ba75bd08704c53a2e36a82569d0729741f74d1b8fde0fba40fc81f1a3539fe69f800b006a14c42bc4d7986ee356c1bd4d658b06161418e4d63807615ea6afd39f0915357601c93e29ab7018c1604d5984aa13a401b91f29aaf4644710813b1ccd35560a28e209aa70ea42454d51838209726a7c71d0e3220926a6c34d07dd352e63291869a9309b484780610259351e84484de9a8b00ec28d4d43802a07aa6a0c90504f91f9e3f387249a7f15ec98e85709a7b017415d4d378a0a1692698c0bd063934be08686e504c534b65689411020d34ae14483489a53141434086129a4f0f242454d258de213644294d23834a095a690c7d70e49347e1c591549a3720643924c678da2319a68cc3152841345e25d90be9a2b21cc2714d138dc6098a688c7d52841343e268848a992312b46484d0d83821b8c1304d0b8d521692684c2870615341e18b8ad29a0b1b0cacd4d038a0e1d42680c44309cd0d36242834c92a71fc44a94cfd895a13a267dc2dd294133e601b949a99ef00a4a3644078a72101a4c6c767131933ce16892de99e3012c9824ce5846e56e266ac04b2c41334e2a2961e99a30b7ca494ccd805a4f4a664c73b27bd331e3ac9404998b0bcca064cc38a964cfa660c54b1ddd242e2a7890a92fb012c4be47d1801a1f42575c6db15d5111e39c8446997b1d049424cbb89a6559a65bc1212b2d32d637195ca96e700745b94cb182723ada657c49929e132b6255950a995301549ea4ca785ca4f6a652c02526852206015924a8817059c205423380a249c20afc23302bd08d61198880816b08d405a4869846a21a2651c1f5245931be24e8c6e944f12845134ca1805a509264fc0572945327635d9546993712a4ab24c998aa249f257ac02b15e9325e3b9945e992b0844aac4c9380b652d235fc49f0d7d324636894e8991f1b24a924c8d807e4de219ec0390679322e034944499130b4c98d4c8589964a6a49cc237127124ae11c892a84a7129c129459d8e9216724d6c74b1359320e02093c8990312a4aae4c7f8dae565263ec2ff296531e62b6937498ef01ac8e14c758082480a639c4d70fae0abc86d4c6f8d82570a636c6c12606570a635c6c109c642f4ae14c6789d2095405b911898bb128436188a112f6091ca82909c989b1aec0bd84a1048d300e257819f100a0faa5e1c2ab23f12ebe374921a93db1b044f640e38962038a5d6c0f12b152e3e36d86b70df52e1e8ba8260970b12045b5c477068d2d4e2568252964302cc0118008962b1b8c0dc826095d7195485a4ad3899e5302568c6f109b2213a55ac57f0d721a62549c48508f20a041a34a3786ee0dec05b94fc946b12aca7683e8944f1b0c12449fb8daa09524fcc7c509ed27b6065824893bf0a0418549db89b209a2239c4730976276c26f49dd89760e0c18784df08ea276e1fa83608b3b00e41a082968b2f165c2ce86ae93a31d14b16440780421cb44c387590e5a4814010895912ae43f48d585030cae31a2202c40708de10124e1d1fb04d916be02585ae93831d2419f8292936343f489e9320935b00fc9cd49a38ada4b5a4c9c02d0e76140a4c7c05b02c2083c0f5498da5e64984953498b9316263417582d91cfd263674582d11d05262e6b98d7505a635e2478c1b903762baa436c23b047a21b23b1c74524a9111e1e1827c869f0fe41a7411980c207ba06ac0610265023e08c8c53011e035409bc0591709035609b95c700be03546a585b7193d035606a95c700be14cc671853d0aaa32746a6958d0b72353a06ac08f28ba04dc630823b047a005c24486a709061aac11c805f0112017402d8087010a0dd43248b21144e111a047d45d2ba60354299945d026e318467186a70d56017c02e808f011a016402d86490ec626348f589ed0b42264c3334763890612241ba82391372262c4d489c30372111e4c78cc481ab04dc35386ab01aa000c4c6805f00b6192422387631a4a34846628d2311e218844fd476398c204dc06a8003131a120c02e848900b20dd43b1844700be1a9c355805b0c9208e455a88f1131e26fc04589b0931f330c1ab8c8e91e314fc2aa8d4a8ec7017c35386ab00b6192411c89db1372277c4d6808b171e263a223c0d50006017c35386ab026e016c324848300ba122402c8375131a3184671958d290657c422382ff1371111e001805f00b2120c02e848906ea2634af8876313b6277c28f89d081ab517409b8ce30d4e1aac4f6929711e2574c02f805d00b2016c3248667132603543b48446932708f411b80fd063e47ac2c58c61128a264a478d45d11e2574a4a2c73b128923c6a2e91eb19c608f411b80fd0f7a017c02e80592bd6111a0dec73b005a23c209bc1bd026e017cae3494f814e02a41108304826f0464629813719ba16dc9b78c90826f517409b894f18c2338c244847d0906121c11c805d00b20dd44d189f91a1e327498d83570282230c4ee88d913820e5c3a3924923624a5c18f89d10c060a4c14b82fb07d527e602c8c9118c2253c09b89a309060174244805906ea))))) (q (q (q (ReplayFast.packedGroup 6 0x599e01980a48253005400981288fcf1f9c3575665860a0c0c051878eacc71bb4ac0566188b20a1404b8302aa470e7c2619522aca71b540ca9652ac43071cb10565f88a202ba8d1c6ef23453a2e2588e8aacbb51c4052565b8fde20dab2cc2d91fe5595e377924eacab388c9098f0ca1d30e7c874565381ee0942b28c495105d593e1a983fea33f1a948cf564d915a23ac9bc564b861e125c4415379873e10d49bc55bd893620c21ddc00d002a06ba199c8cb11060eec1994717915622bc44188d1073a1c5c1b049f9896627e2977c7e51a4110061cf84bb2bfa56f42004d2fa5de34bab24c4311a8d591e0e08edaac8b12cc245564382d21aba874c49921d2580a3ddc7bb107958ae00a801302593f06266962a8f771eec7e056418d9a1abc2cc8614ac531eb41a45251893205e44718cae982320849284bf3982258a45f9563f855658f626790daac7717843f655bf873e10c4adf56398fe61aec0bf90dcaa8b131caa249ed892627b2b1bd60321ae3272b1ac43f217a32ba874c18321d158ce14180f9069158c60d6817b1d4958be265962b894a13cab14c431179d58962a2876721714c76269931c889f131c22784eea91f1344a47534580ae4d1464f4ad3ac4a2b4ab13c10906e958962428bc2a983530445150ab894242aab10c3ab1785513e1b5944eac3f113c057561d85320d8a83cc10715a241e4a0856138e92584ab0dc3ab091558563a18294ac2700cc14a560d8e7e1e44390880aac175594354918aa15722844bd90ab07824272b03c76f1ab5580e24c86bd0306091ab00c6c30306554aafec4bb09c534362618d0cabf707141d855f980824f32471c8a311c60f12a91c1c10dc6100ca918260abeb004418e50e9a1d20f1aaf9c00f00260292af8c03927ed1fe635285a68feb04fc6cb470f8ff21c3c3fa55ef88ae326aaf6c491066534863ea8d20866b124419a55eb801606aa879c4af21e620faaf4c03f07cd577e0188302abbb0dec1bb806323cd573625788050d9e20faae5c511034e44522d6c6cd0b5a1aa430a55c7aa5a00cc1f353758a663282533d37514cd570e271889d041556e63908790a3c3128c8f0559b8a4615e2acbc31701ca4d22acac4bb09bd564e3a1873f07d95636391871f1049559e33985d72acb141488a555d8e8a1f22aacd581109a1bb43bcc7791049552e0338378aa8f1bb44295533aa460ffaa96c3e7296a0a4aa92c05923cd546e1578378aa33175c33986cd0a0a1832a8ac71f0f9107760ee81d7002d542e01b803907d954161bd83750eea0b028a5c6cd229553c66d08d95059a364aa27c0bd289d53b636984f70f723f02a74c5df0d5d533624884e4a38720148e154c9915a530644d8208a96b0f9c3a683eaa96712b40d083ed0072093a9cac4d12729343e1d28d0ea1e70fa43a490f2a957359424552df806206aa38bc29908490a7e0cd92de853b0a7c14e8716a94701840f254a180b20292a4dd0a909c94df61d2937ca927163c65045a58d9a1692a47c6ef03c209c2433c86700fd520e1718fea9cfb35d474382e11cf937066e08dad05c63722a05d40b1b323c8416c8f4ea8e71da4b1f539b874a200cad8881f273542f685e84e29f6f174c5c3c6e3170d3e7ea66820c9baf1af4a394daf9b5e3edca8a8dd69b5f36bc16c82e51f3d51ee35e849328e705ec123547180b201741ba546d83a2552a7e0cad12a32041a6efcddf1fe60b2c7e0545389560f24a294daf9b5e0b346df546782f6564aa24c4ab05124f6a631c4ab10061f0441c4c5b894242aa62cd44918c631641748c5aa8bf373c6ef82d31c1951761d284229a37128468d53f9818a4fe2a29c339091551461638d92a88b09b4030908ea87f0294a138031049d0d7e78f8e6706be3d02a1cc3591f2d509e01780a4a84b46b4b1f8790a82f12141a25347a68e373aa0ac5e30d5d5036a0682e105aa3c22a06cd950592364aa05d40b05ae0b546d0540b9e520bb46ca54058ed6209438e8790a8070f3c245531180b24c429fcc871144d4f7e02d81eaa7b700bc1a24a35851628d29ead51f261221329e9c37b06ea1dd49e4c05d05814f0e2998784a7370acc212539583ba54b285fc4d7217d4e461ce83eea703135485650b58cae42d29bec1e1084d4de60db8402a6eb308c3318c389a471b44691536fa612443415d80670c994d1e6de82cd1c194d0e25d843909c5346e855909d02de346a892c6f109b2449299fc3a702c20f9a998c49510594c764108852a63714cc3bf446d88da137a98ac19f07d90d36255834d07cd4c3e1408348a60b1134a1952f58fae45aa85fc7d70faa42fa4f6d1eb13d94bbe94089eca5bf0a141f652dd89ae1f5c1bb92b98ef2349294cc7bb0f821c92945c8051a514a1610c826ca4fb12fc697527991fa1392938d0d7144d49b634d9532a4c31ac48535255862a122a926c1cb26613a2e07d8e8aa48f0e2c923524b845a089c02d80a8a48f04bc73352458d8620ba920c4c504c548b611d83a72159480e36184a12406091a90dc653045544e60939138a41321845684d13821613146895203a1ae42728fcd08f016e35228fac6f1213547ce40483eaa3e3063c0d08016a3d742f42724d378d9a34da8f1d08909c9476e1f68c830c25470e25691f4a37742241314ae1897a12fc57051a383be09b28cfc5851a91449689280632701) (ReplayFast.packedGroup 6 0xe6ab9ac74b2119284620a89c2940728443d88a02ae671db43ca49c593aa27141c689f2a38b1d6c8e25731a9e20b9416c8f08ab9f00c4ae7435d897e123c1cf84df06ba23eab97c17b2982375ab96c4cf1a4d5cae47e8903114225ec49190d5a1aa4272b94c6eb099609b2b93c0210e66140ab38c32d05ba59c2af8c3db2be15c9649986210e2619ac3fb896b12695c7e25590ad24aa1f62961c05b00624b0a476c3f9088a23b4b8f813112995c7e47788ed12d604c4b8f51a58e261fda8c9d19324e901e68d28078ae4703c42d457218b0616aa973c01b05a24b9a8dfc01f237d4a8e02582d100f9477e3b391dea1f3165401390f925455c7e3fb8713254d3c867868f210596366213fc02d04fd47ae8f5907698531aa434f860c97272e4c3d88c2894cb297c532865f14a95c7617382e11f715c6e366860ca65717ac99555eb802657aab8cc0f306915c5e74f8eab1d463ab416e87970ade35f2b8ac1b70986446a846c6c50ce24232b89cc5b25020982b88ccaf25022c52a7fc3a5089a53fa9d5c4a527555c3e26a86f127065c3613681c522715c2e21884e0ae13135c42657078eda14a2a10c7b928415c163df8801107d25fe64e87f312fd5c0e0318cfea517067c9454cd3803e334a660c2d319811f4611b87d09707124c5c14d5189863542b10c4532c410a7e22c829e9a230c6468844478052111ab1dc73f2bad56de24c95b6875f0ebcb1d4c9780d2325a4eec489011e1eb423e834a91a7234c4ee48bf80ae22fa12cc23104b14dee030937aa86f00b4a1b4b3d836a2cf29d7c061275d5bde28592e5002d3ed624996f69f4b3e947da4a358e7e28d2b7ed6fd020937be6f7854b1c015c0651c865b17355bfe24f882cadfb00540d556fb893a09225c1c49d17055be6008800b02095bde85e8248a7d3062c9f456c58e825b12b7ac6030b495bce4508c4cade31d2c28d56ef82162b7ab76d0d712795bae25f8b14add3019c8fb508598ba289c2429084adcf0ea43ff87eca483042c92056e5874a07bab71c0690a5d5b06008800b01f95aa636f889f210e05041314d458b4235126b8d1210c8d1fd63fa96a9029235c23d5c31b0f55401681e8def2d8238026e3d0051c020b4c6e349b393661852b70c6a90d3e1842b6fc49d048d5b76257883eadb711fc23b83e8adb3065c11656d7802a003c08056d5875247a2b69c16503555b462ba85070e495b3e05e848a95771ad435b8abaad9b12141d28d78970712845c156cb801e0e9c0c9952c9a4712b469152e58bb64b92b64cd971e7a0b6478f56a787525a9a687c2391a1d31ae24e8c6aad8f47c427452b186b24ac2b62c03b0a315b0e2498248a07b40f4822853b20a15b0629c8df6a07b151c2a9903ca7d3177c9f456bf8e7e1d0c1f4500585a20bac80252b18ec24ac2b5ec7410a31302635a86b318115aee84494ccad73124c2488a9894c7010453156b7960219545824c6d893a0e34636568d895e56c441f4d55ad1a35527dacfb51fd20b2c6ea56b5895a438c8f883ea9f4b3e946e382c71b693e9616e82d11f495aceb4795e4935706d488d499b933626aa4d9d14107d9266e4cd8c6f13655ac61428042ad5f03b400b52e5874e4b92b56c74929614fa61d393e8ad5707a40b656a982821fd2b53c7ff23d147ce8f9865b0cca3082b52c3ed07d612ac1494ac38d6a1adc3598ac2ad473cec7938f791cde33047ae56a198022e046378ab0ad3f02840aa569d89261254567512d806e44b2b4dc44b06155a662698852ad2f0e1c6d754ef895653bab4ac7470a2535163a38d44ad2711fc23b83eead2300c41f7568f8926124424a8a9a9c3311dc1f34d679c3204ec09f8d66a71b017c01980a89c3338640a28d708feb1fd4733511b8dbe446c1304d27903e214a1e9c3d31a4d3f1e1d2938c9f4f353c8814fa1844a0f641154dc180a60d3a6d8cfa71f4236c416682e51b813e867d382ed05ae37026d8cdb105b23e827d3cfa71f8e0b241708dc09f8f3fdc1658de69f4f3f1c7d382d51b6d3536517866516a1298e255803b007e35324dcc9b914c61954530568d828e05246b3568b890a11ec1f74d559aaa365aaced59d181926de1d389b6ad1319843328c1c936f062c0b64381936e0e025b4d087230d2c7e25682371623438c2454b0f80be05524ecc35b06ae3cb24e7c6f314150e064ec89cf07022c424eccb69163e0e3c4ec49b7961e26dab43c7210e322022a4dc49529364cc2b42ca1f0cc22c02b41c281166527ee07889faad030b4c64f567f895a08dc3918d311aa559f65288661180d2b7e26295f6937b12f48aa94cd15bd0e061c083851379567632a8c06a96b1b7c25f959c9377110c21c89baa3e7298c32c8a568fc30fac3f089c9a96a47ca4dcc65b0cc230da4dbc9b713920e344dc4b0f87220e2c1c98b0eacf71b6c8bf4d438022350a4dbc383070e26da4e7c3890702273ab3cd60325023432b14c013001606c21aec4c504620d72a6ccc8329b2484c2d452458d9e460c41d48e38306238cb0143ff894222844bd8a27248a0314b14435da10e239c479825d06ba0ffab3bd213298a093ab3ac7451a415936261964cace71d34405480f8042203ab38c07f116a09eab37c06103cd04a63a48296823304a408c54a38252528aa4cc01507565262b36c0f5032a093ab35c41908c159a6006800b0255)) (q (ReplayFast.packedGroup 6 0x46608c82670c0e161409651cd8ad61d1c95f91cd0b2d5816010854d00965812c05c0b7006e424aa1ec55128796026847980788ee0952c02cc832d5a16a22d6c3ed190616b2c01c6c90dd612d427494bb2b6a4a6c13680b7212545ee3b8917ab003119c79a4b6b86222dac86d405180a249624e8c9d10f3e1fec3e742b5808e0ad2bffc1f32fd15ff6032852aa95b32248eb94acaff71e7c3b98724aff339e409f8da8afef1acc37d4b2198b62c8451350b789b242dabfac5d30db618a2999c6e726652a1e36387068ebb1d741678a86afe73f1c41257898f42524e05d8588a7831504a5253138a9a524a4b0c75b00961cbc170801f26260a9c4b0807f086a4f04a3f49618e5e2582989c75b0e5e0b8498956958a5a1c7c2c4463f8a5a14ac38f86430c7e165c28b9695001a1624303532d80be4cb28d2c72b234a4bea9e8c03d27a1515e0a49456a8ef00ccbc4425b84b651dabf8d7f11b3a14dc6cd57f18aa215147ad57ef8c06455a9ffc02f27fd5fb6ad7868892ff1aec4bf57eb806a14529d0d3a1084e0aeabf4c01f009201fab12c161041e00c44d854d5886257f25e9d4d50c912dd65e98b750f622f3257dc2052c492bce018805b02c207ac91381ae95cb1cf43e44a7395f629cc572963715e55f9e02e82f9259d5d1e3b782f92791472665291c92e8d4d96026854526c946fe02591beafcb592c47e57e385ea5d4abf0c759291949be2a0926eafbf052465351438e6600b41969142afbb163c5c857db865a267abecc13915215aa60b290b708ee13a293cc4bf09261adc12488a12d5249e2bd2c43f2f495f5e2eb86710c1909160bd8244afab1334aa343e7890a11ec1f353cd8082320c9f793cc95230b7c1958a90ad5f0384b5752ab81d24aaaae7d5cf002e03740d457d3945e2ce421f8b48944329fc51057d18e9258b2be7c86d000531460108c5100f948c60079230ad935b24be78da105a23ca2be7c2eb05a63652be6c38d16c55f2e1c984e6af9318947b557c7872253321d1c3a311e55f164098aeaaf8721cc9a15389a7122522be0c48f087e138abdfc4952421048e3778122af7b1ba442557bba31e1a1a407c2e1101d541e3769506ae3b1bb4323435f82120d7aa41c6251e713ee62638fb8a2ef11248ac49d98992436a1afc9d906bd405642d91769fef216c8c74fc9893a375a7dcc449283d37a66f48fb91f920b9c6dc4de99fee37a416e90149fef5c7416d8dd89fc74d1c16582e520113ebe7d78fe305b60b7c1638ff69fc73f8c1649482af73133442650f98e6643e2bdbc0f30b4d5ed635d85d302fe25fabd9c4d104d9372616e82c705be3722498c93121693f8e7f182cd202525161968944aefb1cb401682df21cd048e091977caf6316442c78e2aa8fb116ca3e57af90b627e2bd6c16f018a0912bd5c49d065e0922bd4c4cd220b216c88257a782464e0abd2d6eb21125792bd1c65b22fd5e86249972e9f3f375c0bd8f9eaf3f215c998579da2fa138ab88c4d30de209b45688419015d24b626297108beb580c49685f4a1bb43744c2846f1a293efe18781171f7d5e6e0788d22af335da4755579788aa02babcac6d501e2095abc9c4b504ad4e9622493a4af1f128cbc7557589b256927dec6d52ae93eae29d8da09b773ef47d582d11b755e4604f822caf1f0e9422483eaa68712549a1578d87de087c1f4540d85ea0b02790d40d1e415e2e0da9074af130bfc14a4e858b6a16dc74250278c463b8a811d027203d3ece37686489c83408c7d983311c8146ce26491b2ae731cd4b9c5787865a06ca482c32d120940fe34d84e8a07b40f42a2855b0aa240fabc2c6ed0d5d5e0e29b85431be15e062a78df8aeff3d747b5853b1b3d5df626a908eaeef05ec75556edaeee316aa9ec3a5095654f2494d6ed18dd17ce45189290be55dee25184f2aef3164c7b05777a1ae321abbac7ef02de480abb9c0c524e349c46434d63805e358ab38c7352ce1409e81386251ded10262078408966b08cc38887b4950f0fec1ac82a28e2b1cac197878112b2258c4b587b50e2a1fda53fc17f02f22a1a510cb3514fe05ec51052cd80ba4b32bb8c047027e156403e576f80925dba937c04d003e49babb7c01f03f20b8403f576d842a4f7abb5c80529fd036e2c880da8b2b1ccc2ca5763aec63de429f8f6a8c475dac77086231ee95dae310861f1dd55da6bb48ea70bd63ac2bb4c5ef0bda3d92a90c60f2a421842bb3cf791e760ba47a657598e6a5d62bb2d14101e6320abb1c5550a7a3db2bb0c6c50e055d7ebae8f3d05c63cd2baec2df05b63d3abadc72f05be331a4bec7670a8205244be5759865a0b6c13d55c980824b4cae4575785a62d8abaad42b25b14b8e16c875b02924b8aba9c22101554c8eb9d90fd12b24c8a591c05b164546561ac85aea1cb494c8729194a19710548654595804e1652ba8c1fd12655d3e026801d03fe01faa15c03d2855254e30f8c408f67258c4a987b2ae9b0f942ce574b8b3a055aba4c72d0aa64a22971c78325c64a8a84ad09517f94b869709288ae8f006c0a2807c8b2b1654280544d8aa65132ba2c7290f015d0e5fa843918255d0631d94b8ae7f2e7c5db838318255cf6101866aae771cc42f5858f09f934ce2c787331a66173a482c767058e08cc48281b2ae730cb413d573780a20b4c1ab91c4abff0b7c19681b32bfe) (q (ReplayFast.packedGroup 6 0x1b64299921f0ece015c163803518f21d0428c858b0bca46fc09a853d1f0249249398f9b1d6600a422388b3116e04c444388d904660a9c73c814b00b238c419580d9000e4eec0f880ab06023d5c21c839aa37f487c3a086d90a6600d428c85e5058e14f47c08997245649249398eeb1eae3e6c759802902b607d49dd4863a3423e5a36cc8630db236a2431c01f243e1d9c02b82c70b6a05247cb91bf0ed221dc43a913d02625ce415288631f25487e7c5872f243e4b5c6d4801f25c54b5e36c921f8a7e3e2a8ebc72f12ae1e0a4f5c1312802322473c46d98ece0b1c2db8e790db23e2c3978cc71506255ca008e308db30b1c2db8e7900b21b64718802f2802052c4598909286e3d9c2b6929727723e4c18087352e720cb47ab802904f23acc1df934f1f351b6616385b51f2e036c7b3856d0ece2a0c7c58769058e036c90f8f66814f0b1c96b89eb00b6265c05480a71f020c0410786d91ead27ae7ba82c713d60c049158f810c9a188c5a649eb9dd60b1c14c8f570852250c1fc88c113d643f42e08ca08db34f5c759469980be09cc14c89a30ac23e2c05480a70e5e25dc182821500a63baa2c0c14923ad02d616e801f1cf202dc0628ce919da018c00b9119301605640b28d451dd63d9c024854d0e7601f493b85b510ee0c847ba90fd10ca4a246508581016a44d4c2586b90ac6192c7c086d90bce1a628ebd1bf23ae5f9a8e4c755029215642da94410f063dd4024895f1dd648fcc0580811d66080497f863b1f01014616282f106823d14798923b00a239e2407d1c9101e38c4c058eb2b0e708040fd8eb330163baac38c00b0a55601e13582690d36601a9fbc3db27ed4b8601092e0800b00840ac8005136221dc03f586f8c063512a42c0210aa25212c36c00f001607aaa03c033280d5d5627a82fb2ea92a0e16f8a82b0d708eca9c89dcb0d356dc87b9822a45f0d24afc85a8a22f071c91743ad899e11e41d583ad2a72445ab0dc4cf06220dd415b84b330d254e411d961ab0d312cc267831113ba457488b5867892645fac13c4d7109d30463768c10b01f124c47d88fd210e228483a81f7048d10062478400869f014c1a757f58caa5fd285bc6f1216d4fae33a93eaaf4b123cbd242458d7a09129c0c23927015e0e2a29782ae771524b9d52e780964b9a608c1d518215d163aa9744a2671e3489957e78096603a591c03116454cce3389332afaf1bbcc1356b5801e5ad28bbc4c722ed5e2636297d6aed715bcbf35705895e5daa966c2f5259951de369970484ff1cec13f510f8b365e2268cc74328ed125e3de8d188667125c19948d3a88a443a239c90311a511ae2358472a93308eca4c4401886210021a7c2d7069d556626b9558967b0a6459e56c7895a5b1ab66c47f2d9956fe24795bea26711648994cfb804a33ea589c2e1162528d639e8a34a6f3130c9bc47bb89661eeac32c6ed22d65084c125863875a1fb280ac85b305e4052c16d46306915f1e25f97c6a4d349a4c169382af3b5e7437d581590b26052a7cc4b30f8a53e2065c0cb24e134562178d14a33700948cd827ab0c33d8c2c78f8e9ccb0d7c732585f8e765812c2ed85d1fe60b34815585d858e0b7c8045649897e592468651bb892612fc36f84e5027646ea732ce651cea0d6473351eb892647aac2cc3dd08c1615e3748850b0ab133c21658198432119275bceb70491138e2508857086e138abbfc7ef2efd5fde2e985f49407112c50157f18dd609b2b1cc6770e1142a6c2b8e2b1c3b6154c2c8e1c88df42a42379638999b0cac66657c18dbe461abcfc6b52f3d5e4e1c184dea17b124c85e947aaeff05bc84657778cc25fda811c573060215c26eec63d0d15373636b97929b7717dc94a4db78c46408a4c0c2d31b6d13866dd84e11fe20b2c6ee48cd8cc25dda270c2dd058e3732238c981130a2334439833508e21382b98d7f12efd540636395009e535cc4a788f2905963c52854cc9d21525f02761c6e3037260626c0cd810a8215347614d819b0614d46c0585b9f0218947715635893258d2c2cc32d1c41615ec2a8f1706563cfac2ac331065e3c2ac29cda530a316d46ce55238862548ac27c81f22c1607640e981ca1d310c4874584d812e0a0c18153eb900a4faac25c76d25d527f62e189fc94070aac8ac49d594062752c24c6b7308f1ad4566584586f658b41ba4dedaf0637b2c21c7252ff61da42b858418022002c07f4c6598ca0982c1ac011001660d2c1fc6eb150d478e25f838b23c64902c1ec4d52535508618c9420974f12f4bd38ba6b07706e432d911ab0731354c0d5837a1124612c1ac6eb249a047c13558338e7e440ac18c65b0df560be8bd884eb05b046c849582b894e1b2ca5d97d109d160a636d97f6b04f177c0ec864aad6b005400996b4b04b207440b8724b047196c5c75821a7be003c4cb57d1ae52602c642552b892a54ac27251178622445c1ba90c92fa20d1244ec6e910ba1334427420d841a2274271492b8dd624aac0fd08720e96076376884ab0371bac94d909304d9606625f94c9a9920982859c8a112f6316c859882cb02f12bc41d58158dd21b24427917b10a117d635e81830be9604e2a691c8a5e3105469e52a3803e0b2c02592f1054d0cfe19c833f09152d3e00f81490a822d3a8dcc76718d246e495158118132023400b580f85a24962c06c0270a05) (ReplayFast.packedGroup 6 0x3e2c175814928a9020603c8f8b1d6600742238f9301023dd40a49610810301e47c585a11f2e1d542238f930e520bac15f8f1b027239e4759877b0d321e0c4af923f010116862238f9300f23e2c17582bf1e3604e473c8eb3275a1dd41778f5703fe16847ba869928ad168617585470eb225d4ba74447827239e42238f9706e22802223c0791f160bac223923f12be51d2223c0791f160afc78d8eb301030bac2ac81490b6a2dcc0408f751dd607fca238f56857f04e473c80791f163acc01480a70e5e0b7c79882bf1b521e4c7c987470c7e256489e92a122c6111c718831f1f3616846a289d123923e5a31fcda91f160b7c4a7863f1ee9253e0538f311f160b7c3bd8699129e1dec1b892868f2736a40538f311f160b7c01482732e7222ec89e923f12b218fc7ba877b0d325234bff87551dd63e5c9d6960f292d1a6629992288c7f151cbf042bf814e3cc47c582df057e44f44ac863f0f263dd231fc06327b90afe16f92a122c65ce4718831f1f26168491d413982720afc6d485610d310afe09c85330c7e3c6c0538f3100f23e2c16f8eb30052011c09e82b519a20afc43b923f1c623e4c89e895f0e8e16846a29163088e0c7c7cd89d1129f3e5c3aa948c827318fc78d80a71e6201e47c582df1d6600a409c8f932e7244f44ac80791f1621a43c9c72f198d0afe03c8f8b0c7e3c6c16f8eb300525ce445d923f014e3cc415a8b73194e156c7758f7519163e0209cc63f1e36029c79880791f163acc014879306b63e5c3ba835105be1cbc3a392971c6204e405992a10656466c45d858b247e145c0058035057e0b0c6d4830b16e61054775488dae720cb44e54793814e3cc4bec8e310f2621a68918f748f271d6416f872f252e3e4caea97388c7f042403c8f8b1d6621a400e8da90c7e1d3c0208ceb0f2521a63a7804119d621a46d4888d0f270bc402e95c90f264f3a446c8691b52042403c8f8b0c7f3cc41ab8c890262255c34c80791f163cc4169875b0e9e33ac996805f0ac21dcc7cb8379111a253c3c097450e563e4c31f8f9a929f3d5c79880791f163acc775842903ea0fe46518a3d1f364924113488d85f62ca2434c0791f163acc175886303fe07cc7ab8eeb10d23cc464488c7247e5dc2434c41505de511c03382c10f273dd43ba879290c70bac431853328ad218e17594ad1e62448c34cc5b71ee901e675980791cf23d1434c8f750abe268c6d4801d027a50a479880a705a23c6c0209149288601a42f28eeb03e6056c6788b731eae21dc17e888f260e58523c9c5bb1f2d1a6603c82778b6e39e203cceb300f2018402c806500c63bac6d48f751e62160478d8f45003a056c0f9804500160b444ce8f810ad2510c2f2897d1eae0bf4a0c96150ed20ecc7cb81852836496203cc7411d6633ac03c8f1b286a3cc413b8f810ad23d143c982ff05fa36a47ab801d0d32052467988628f2709dc7c0861d8ad21e5a1ded7531ead09de8a48f751e8a01e478d82771b5233aca1a8f3105a23acc100801d0096194c6748ced133a52dc2a28eeb0c32187430d807f10ea04c4bf38f9705a2012c03f8875026249d41f98c9f06a24b441338265150a0d4c02081090b620ef417e822d03d64dec0ac815710ce031499a886911a61ac444643bd8262327c1a893e32c2a12ac1de93b323f242421dec4ab02ae046c19b8b1084ef0bfca0440799d6616047988f4500521d043c9894f1f0215a49488da905ba0524a0782f71eae1a641de89910c02144c28c858b007638c41958277116e22ec443923f00f126467598f57077a36a41398f9b07da33dc4c8804d044648d47ba494f9d66160479887931e8a253c4ca8da905f200d405449958ca601bc16e81490aae08044df899505ee08b24a7c6531d661e4c7a2856d0abe36a47ba8149040216d47cb93ad05ee41cc4cc47939e8a1dbc0148741026a253c7c087930a6615b42af8da902ae3dd4100804d0b6a59c467b8f971f263e6c3cf8d450b42460c3e34793929e3e047a2876f0e822a446d482f90f252a4609a802900de0b742ab820102ae020494b88771f2644f4b9c494f826a3d142b492911b52055c16e929728523e4c7ba8735065a49ba34cc20503fe3e049398eb28b03029c7a242338ac219d4bfe40a784663dd42c08da9014e3d9c4d18f8b228639e443e8f9706b21a6409a814b152238c234cc0a71ece16046d482331eea450c73c887d1f2e268c7c580350ac2017c1398299129e1a642aa8f80a28716046d482331eea029c7b389a31f161584163835719125f640a088c31c62236494b83970db30cb47c940a78db239e42c08da904663dd416380a71f2e5224299856701b63e2c718875b2769029e36c8e790b0236a41198f75058e1d848a180db1c6200bc0a593b51f16159c053514384663dd42c08da900be14cc2a591351f151b662c08da904663dd402f8cc111923e2a2c0d1bf1ece153436c8f8b237e3d9c39d804b058e05242c0960524ee3e5c2c5858f063e4a3c7c946d9a37e3d9c39d804b04663dd43ad855322861b644bb8f9306a24e9c7cb51bf803e012c1198f75058e46fc7c5872f0eb6475c92c8c891f2e39e4a44853325c5475e00f88c1026244f48eb92a12e7214cc90fce31252e3e4a8dfc233251a3dd236cc2c70eb6154c2d7813123ad08ce36c82330a8236a2119c6d9046622ce29a8f668467)))) (q (q (ReplayFast.packedGroup 6 0x14cc03c8ceb0e9e08cc7ab85b51f2e0afc718801b0286584403e8f93247e58b44af92fb1f3626b494987e50fc6165c424833e857f3dd403781190efa0afc77581f90af20ef61758759023214cc03c986f1f2625d49e042bf80f200fc0b0801707363e043018213057e516a1cdc06f02321df4329857886e7257c97d8f9a84670bbca1541859e8a04640c2855d1f021dec29982eb28ae01e401f820503f63d5c7758161192a105400b91fb058644e4ad94185830a06361758f44830b04642ae8f810ef614cc03c81851eae3d14a2b81fb1dd6325420a8c9723f6525c8474185823215747c08533040a515c7a2411980f200fc9a78f9b0e5604640c2823306e636a40c68f1b003e508c89e8959073654bc7c997451f2e15649028f7500d64c921cdc18d1e36061403c934f1f3604641b98da9003e508c89e8959117225b41df85e50c0646942ad8f80831b0dcc6d4823300f24d3c7cd818502321cac01f94432282179430191231f023dd42ad82050eb224cc4c38a571dd6006c0c6819f00ce38c400b80e718e90dce1198079007e01741b98f1b0e9e510c1788295033e02aa1b9c3731f0208cc0c2811900f24d3c7cd872b073601e49a78f9b077e508c13c80251c624a5c36c8f44873744f44ac896910d10dce03c934f1f36061408c872b007e180c8b894432a5e3d142c58f1b1f260cb41df8279116e44f44b289592bb61ed2119cf3100f208cc301944306a7160478d42339f0215540c2842f0efa01e49a78f310eb63e6c08c872b007e33ac97d834f16a2255c775813102c208cc6d4805b041e005c45f83531eea3d141828c89228239e42c297fd0c861822119c42f16a201bc1844185823201e49a78f9b0e563d5c0c28f1b288604e42f2860305f60bbc7c08f451b523cc42ad804b28fe25dc4ab895d12be3e5c0988937247e32249738e791c625224c0598730c4619aa0c2cf57023201e49a78f9b0e5600fc0c282330b023cc417a8f451b52007c1b9860322e254bc2c58f932e720cb445b913d12ca25643da87110f050dce0c282f51b52007c7a2823300f23e041b98eeb009207ec6689671243d0dce01f8161192a0844033841503d6005c37783530bfa448c3234353807e45c415fc7d1231908ce0c2817305ea0afc6d44185830a36a42c08f3104660afe2a38868846704645a8418580f24b340b9c5811e61046603c82c502323d5c09c8f1b05ca0b346d492cd1e6104e63a7942a82330b1403c803f05da0b8c16b8da91e363cc4a03874f2886067c14a407980f23d12064c7190a2d02068918f3080f301e47c581391cf20afc78d808104663dd4064861902323e040c281731e6209069d681878b6a3e5a0b9c54305a605ca0c2c543058a0bc47988173a6d2477a08cc0c90c3208cc7ba81391cf2020402c82bf1e361d3c02080791f1615ac92491b10cea05647cd80ab0e560bc4798853f198e496c8ef40c984663dd403c8f8b0a7e01e47c582bf1e36010404081391cf20164064856b02b249247cd872b04663dd43ac81190f05056616282e90779046615f8f1b0e9e020406491b10bca15ac09c8e7900b20104759895912ae223c08c8295015602a498c83b303e2052c7758e3102b6008c0c24119826201e47c58081019249247cd872b057e3c6c2b591410b161d3c8d885e504663dd43ac8041027239e47598ceb058a0bec1788f571e620f046e089eb24ea3bac71883f3042e1c540f48f9304ce4732064c2331eea020415f8f1b008204e473c80791f163e042a180c902b205cc16282fb05e23d5c798898d0f0e3bac08c895682e73e2c7ba8f810a861d6475981731dd6188c65481f711ee257c9c28f9b09ea3d5c1138e6282e73e2c0b993c71eae0ba45b14181825a0994b6741739f02027c0b98f5705d2080c5174173813e13d48658f9b1e6217bc1698b5c82b301e47c58081019208cc7ba8f810a861d6409c8e7900b20afc78d874f00823acc2f2850502e60bec27a8293052a3e6c18f83b30e561dfc4ac895712b6223c4b591ab11b21c3c3fb8ca90fbe1f7477593c7042a04d40a58e310046432c79882d3117e06040ac8241030d06066748ced238e0e6c1a884bd092a4bc479883530b6616c44a041738bca3e2c7c085430eb23d5c17482032ea21e1c775895712ba24dc337811916b228bc2e592ac8233028417880a326f63cc2064c2331eea01e47c58f810a861d6404082bf1e361d3c02081391cf23acc67594432282179436680c90c225d547ab82e904065d447758b5105e23cc402b89731f2e0dcc63a907b00b2295c55c8bcb013a05cc0c0811906a2434c9a290950162588400b411993fe2eac08c838b27562ff21b9d44316a2450402c83b305020f841e89193289e295c24583f3013a0dcc08c40c9857e3c6ca2185e504663dd403c8f8b1f02150c09c8e79010201643a780411d66176c2fd914d1f3602dc3958e31257a032417d93e7052a02ac77583b303e25c92064cf8b1f023e6c7ab82e904060f045a88a5715722f2c04e828113fe03245c5423381020afc78d874f027239e403c8f8b1d6621f42b0864f265a3e5c8a0877b1e620b4c1198f810aaa4d347c085e50c32175cbaa8f57040644c48b242338e9e4cb43bd8f310c9e15843a98059008208ccbfe80ab0c3218ec17d8eeb12ce3d5a040c0791f163acc6d4801d010215646d48f310096) (q (ReplayFast.packedGroup 6 0x3d9c29a81bd05b63d12002c76f00f233ac0028619008e36a4bb5805d279200c49a58f8119fe133c3118161041e2c8c649841b002e4ebc84783170d461a6c352848b0186092cae783e32319011e03c8f6719d601bc010854d008e3bac02480d71e3650b49e894631eae018c7cd81f92ff21cdc03d887721fa14042c785911f260e5471840d7869e00140238eeb0092186406b8e79275a3e5c2da92011ee9035e03c8f670a9a00843b7813f00fa21dc87e9313028902d603c8f6700421cec13d831f0a9a14042c593131f264a3c7cb80371cf250dc05b8f45026a02d40824047800a18643b78067008e14c47ba404799d6019c9e88f1b22ce3d5c176816100f23d9c2a6802100de14740269813101e38c473c97f9006e011c03e857310ee084c4d84005800a5c0c60c8118800b001406b8da9259a159c7ba824104ed05169c78f9281af01e47b38005285a3c6c39d802d22ce3bac3b78ceb0092153406b8e791ab60d9c7a2840905ba33ec0a4807d24ee38c443b831f016e00dc125875681af01e47b3854d22ce3bac024873b005a04fc7a282dd056a49dc43b831f065a43f47c985010b1616e49478f96808f04fc08480791ece15340378155137d00160238e79000a035c6d48f5705da21a43b789111f263d1403c8f670a76008415a8877227a5e1c2dd8f1b290e3e5a023c005275a3e5c2da8868800b035c6d48f5700f23d9c6758533028a3dd42b1806b21f63e049e883f305da081478d80471e8a036c0a48e31287a602c01b88751dd608ac4498049000a070a023c0791ece52a47cd873b1b52081473c97f9008e50f493b92e110ee21ec18f85e521fa24dc9898f9324ae3e7437c866c828b035c6d4804d1eae33ac176827700c64eb49e88f451f2e3c6c3af8b4e81af01740188cff01ae4b0c0b08b230ace005c08e811984ee3dd206bc05d19fe1dbc9e484cf19d64f9478d80311eae01e47b393f3084e0eac00b80d70a66159c7ba85b71cf202dc7a28e3105b6036a06bc03100ba1dbc9e483ab002e33fc67593e51e365dac7c080791ece4d7c08e83ad10d2147429b864d169a2f1c13a8b8880f3035c6d481191f1601e49488f3080f33d140a2807902323e2c9398f8101ae36a42b681852586188c3268eeb014e3c6ca168f57059e2cf20c2c1191f16035c6d4813985fe0d4a08cc1451eea04e478d811911ee257cbad8f448233061409c8f1b01ae36a408c856b1f0214cc0a28f750eb201e497985b71dd639e4591814b030d061609c8f1b01ae36a408c856b1f0214cc0a28f750eb201e40c2895723564bcc2db8eeb1cf2602c0c3cf45150638c20c2c2c502723c6c39781190a6605149028f748273046406b8da900f204e47cd860b135a4a4c1f2946320f6028c0d64139823214cc0a28f750eb2035c6d4856b1f0204e477592f311ee257c9c2413981ae36a40a28f7519d6016c09c8f3105e251943ba81868273035c6d4811900f2058410781851f361cac02d8533028a3dd445f82c505ae04e47ab41858c1622f20a2c0d71b52268c2b081191f15035e0c28f8b03523bac06b8f7500d2452206bc079030a3e2c1198f1b285a3d5c675803f03523bac6628f3105aa012c0b092731f0208140b78ce919da15141b98e7900c2602c8498e31016202fc00d949110ce2beca5b887710ea186430d8885026249d41f983f707ea07bc11a82670c12516c2c5814501ae036424e830f08e90dce1198f1b030a3e2c6758079007e06a47758cc51e6249cc7c08545285a3d5c16a82051e8a222409e949f118d06a603c81851f1649cc7c082331e3650b47ab820500de06d411581a91eea1934311896f1e620bcc51582ed85ce3d120d4c079030a3e2c93982331e3650b403781b504563e047ab82050e8200fc2af9149285250c49a7851900263cc47cd85e505aa23b41d98c7520f606a2119c1851f1608cc7ba942902e508ce1a78079030a3e2c9398f810a8a013400f85811e6208cc77581fb00fe21dc43a913d23564bcc3af8f9704ee0dc47a28a852e723e4a119c5811e6201e40c28f8b24e63e04119858b003e01bc01f816122ce019c7ab801719a602c443b888504ee602c7a28e311ade50ba119c17300f206147c592731f0200fca188f75135a3e6c1198f570e82145c28d85e50a660bdc8b38eeb0c9a188c176834f85ba3d12176c1fb2fd22d5443d89370b7e19a2119c739003e334c1df82e128d506161768f31030a3dd41a78f1b0466018c13b434f85da3cc40c28f752fbe3d12176c11906e614141a78875026216bc1a882ed00de01e401f85811e360f6463a8f4520f6549c64481b12c524c5c73c4373869e48fc4af82d9023214cc03c89ad1f361caca3f434f86a60bb416c81190a6601e43a783d91e8a4b9c718834f0a0a33e40f894a4869f01e417683d90b3a3e4c39481190a663d14b9b8e7905b2516c3018f8130e6515a176cf45023214cc7ab82ed0efa01bc03c834f1c620e6c79883090eb625849738f1b247e518c1b9439b8036046429981851eea01346688f1b0466018c0338e791dd607e4431434f823214cc03c834f073606160358184869f1df40378f571e620c244b08f1b28c63e6c395834f2e6e3bacc058e7887373dd47ab83c10466019c77581f907360ef47c043c19eea16d47cb877d00de0c2c15fd3ad04ed08ce7a282eb030a3dd402687590232) (ReplayFast.packedGroup 6 0x3e2c03c8f6718e2256487e913d19424a840d9858b1c620c7c91d827681b300147c580d902273c6c16f8f4481b30b1405a80471e6201740028f8b00f200cc7a282e902b23d5c7c084f527ce4b3431186132ed2193460d40d7800a3e2c03c8f67005e00c40198e311d663c6c2f68ccc816b011c04040b3875655b2023c0051f16011c058c2d31e8901fe9918f80808f3d140238f7500a300147c5875b00f23d9c3968cc712ae330c4f58e30808f160478d8f45000a3e2c3ad80791ece014473c804700fe02c2028c0791ece00146608f8a808f160478d80471f263d140028f8b0eb601e47b3872d29123e5c4bb92e90002255c87381310b160144058ccc31c61011e2c08f1b006600147c5875b00f23d9c396878312b2255c87e81310b2a38c40238f7500fe0bec7a28f571912245473c8eeb0296602c4cb8eb3120e3e0203fc0051f1601e47b3938d02963d146608e78808f01e47b380051f161d6c396878312b243f42ca8e3112ae27ac7a24007842e6082002c0051e620d4c05880471b521d0c01993bd1eea001c7c0856f00fe0884055879500b21da405a407f808e36a40038f81247a3bac2b7807f000a3cc47ab842907f22f8a003c0070ed23e5c0238da9277a16d47ba4007808e36a405893bd1eea34641d98c7d063e00cc03f80051e6201e47b380b3285a13d47598f9b00562bd4484890d121e46ac44388f51122477c2db86231cf24f1c0a581351c62164406c80072592196c2e740b38166035c32980471b5202c49de8f7518fa01fc0028f3100f23d9c7ab81130c3219348ef8917123243f449b81191d66518c0b08b231f3654e439b85eb301a38c208cc5ed2e79044e7ab80d7008e36a432980051e624ef47ba876718fa3464255807f00f23d9c0898eb3005617b410197511dd604647cd861307d64cac1d383a503d6027c09cc5c7140904660238da901624ef47ba85b525823e5a089cf57000a3cc40238da901624ef47ba876718fa3464255807f00f23d9ca318f9b0bd65d44775898f19264cdc68740d7808e36a49de8f7500b209da059c0b1282501fe03f80b1808e36a400281391e6101fe29980b31e361d0c03f97331ee901fe03c88b2808f001479880791ece011c7ab807f0a7615447ba8f811e8a029c78d8743276101fe0238f57000a3cc403f80b31e361d0c17e8f452fce46b47cb407f800a3cc41a988c7247e230487e80051e62011c7ab80791ece50b417e8eb315ea3e6caf88e3125ce3d12023c0051e62012c03c8f67004233a467682d501663c6c05880471182231c87e923f11ee335403f8f8103e207fc0fc8eb31dd6058491a94951eea3e6c8ef87370dc21404944857f0d7217a449840b180f215347b34047800a3cc416a804b00f23d9c01080471212244c8d5887f19aa01fc03e8f8103e207e409a81131dd648d47ba91df0c324dea023c0b31e36001479882d5009601e47b38021008e3dd40588eeb246a3e0464c8f9b01b61c3439982a501ae3e4a06dc0791ece1404440858f0b223acc7c9974d1c6102c60028f3105aa012c03c8f6700420fe4953894d05421d8428083511f2e2a142c78f92808f02cc78d80051e620b5402580791ece00846758943193e49d4775835107e602c448e887f19aa011c03f807d1f023acc0f88135007a0584a4a8f9b0e6e4a242f281af079e0f7c06d81139cf204f47a240db80c20604a5140b1800a3cc416a927507ea327c1a8894301663c6c8ef80b11f262a147cb97e71e8902c6370804b00f23d9c0108ce919da1cccb9385010ba61ae42bf80b111ba21dc4378cd50c55035e1a880051e622a14a1c8f44816315fc3708eeb00f23d9c6748ced0ba613ec35c88dd10de18ac4408eb301ae00f443280b10226424c73c40d78baa057c55a40b382e6001603c8f67000a0be46d4854d016502d67cb85bb1cf102ce03c8f67000a0be46d4802105ee3d5c7a282f31e360b1406d887710f243f489e88d91942264cbac81b32846162c2f28f93063e3e6c92b928f1f3a3e5c26e80051e8a0bcc78d82c500f23d9c9fe8e3101663acc17c8da901ae02d41ad839881b702cc75980791ece001417c8da900420bdc7ab8f4505e63c6c16282b52ede39e4775980b01b638c2059c0791ece001417c8da905ee3d5c1798f1b01ae153458940478a765d3a002c04701ae02cc7ab8da9000a3acc03c8f670a9a2c4c78d8743185d035e6d481491e8902ce0238da922ce3bac02480791ece153405980051d6600ac03d887721fa2bd4b1d8f9a8167011c6d480051d6607fc0f98f5722ce3baa023c0791ece0014759802b19d64f9478d804701ae3d1473c8e31027601e47b3859101661cec195960902a6466c44382db121a3d5c652922b0a923e0206bc05d275a3e5c2da8144808f01e47b38ceb27ca3c6c39d805d19fe1dbc9e484cf07e60014759802f008e4eb41b3814b146e4efc9af80a51eea14cc2b781c71f023bac02a8118808f39e4017805d01ae011c0a2c8c91ee9011e775804f00f23d9c67593e51e361cec3b793c907e601740028eb30a3a14d408c8f810ade5f8c02380aa8233188c8b9404799d64f9478d80051d661dbc7ab8227008e15bc91c8f9a81af00bc03c8f6719d64f9478d876f279201740028eb322ce3d5ca578f750a6a046410b80d6823300bc03c8f67015615bc06bcf451f020b6c9eb404780f2))) (q (ReplayFast.packedGroup 6 0x1944ed4863acb643a2424c757211d20fe367883b106e11e43df87b9103e613c8f48d20906b124c0e086e318c9203e269881910a51fde25f8fb48fcb1774883477f9a4a175c37889db0efe192a138c6ef03be09c23eec0e501ee005a3dac84122f51ece2828c290b4d1e5642b84950d6a4374bcf479389b249a20e5cfbd01e21b54b29818903950f4621883d08f0f065c9f495612556074c04282248f0b1bbc2eb86d1046e09acc0492ed03bd1e0e37685d709b2077c69282712cae1dfe328867329111d8626c882126f91d7e2ef81d9031e4d820e8c1c703a24aaa386c757300d072e12a84770eae09a4c0481cb0e1a49323abc11f265d1d5626a913904d1057e39584d10da209a484781d70d4a4aac0af870e8e57047cad1446b88d6100a38ac66b27051c4635a88570df51c3e88c92bc8e1b1a940af466b823e19aa36cd26b21c255dcc0593828d73160c3924699a8e61e3a335c11b22323ef2327c97b1142316cbbf909c8c7f201486246278076425a30dc5290a561c6400585168c17145cbc445fb8c921ddc91445ef9026189a2f4d8710a29179e249843f260632ba2eac4d7302916ee21c90bc8b671af40bd85f328f516c61d2844d19750f9628283e50fde429461487ad2ee6462a2d1c7ef105e1eb485245a191562284a3d459d892a57922cac6cb0e05163636387008b032174382457f896a156e26998148a8b128c8ee410f821e043457144fb87fa4a8a1bfc4d708f211ec216884106fd111e19b83d2883f1dbc392441ba27209c2203d5cd100a3a0a1fbc6d1223218521fac93f2fa50f963669203213a05bc4c193f926b10f8e3dc872487c3198464e897f13061a4c491977687a3125468b9330879f0f3c21a843917810f3e522843114a10f06364883e82bf4aac9c380c2828b05140af43bf83124aaa1decbcf18721fcc62443ad8dd60e6e0ee826c84f700b413d411990ae04621cac2372d521aba1b9c4cd09521b4c80a436fb0da4f9a1add0550c4a3bfa1a9c39f2aa50d3e23f90cc8653135c86d42f381e649b2176c2ed05e6285c0c18a5285e705e40bf8ab685db2a8c521817b17890b660a5942685ab0bc4a0342bf8e8a1e8439242b58e561fda152c33f052509ee4c9873b21dd09de029927a84cf107c41d425988f220d43f6424185ba373a11ac2d11b7908ce32b820883531b2cab9418d8d8a1a220c3d58f030e401c1658e08830f0b941668dca830b12b44fd4181b06e45520b9c48f2c91057ebd88e2482b310f46364145af625de209ed85d1e3904ee7f193471f5a0b647ef41198dbe478a089c4ab1f8d036e26b985681b307f40fc8d9e807b320c01e8612816343ec6b840a78da620fa040d51f2612212a03fc677244901e614490e280a30c240198304808f1cac6e04005800a3e2c03c8f670a963d140408f3100fe01446d480791ece0084053895f247e0ad473c8063008e00142ba857b02921dec05840d7a07e09b2058c07d009214c431d8eea814f01fc00287871f1502060288da900f23d9c01080051f161cb4971405181623e4c7a280811e62029c78d8033000a3e2c3ad807f00f23d9c6618051198238c47ba8e79029602dc2ce834100be48ec8ff85a32d8d02c60028f8b01023cc43ad8f4500fe01e47b3872d0f065cdc4ac8e7921fa01642ca8e31029602dc9c98001253a4712040cf4500fe011c0028f8b00f23d9c675805d01021d4c3ac8f750aca3e0406b80b11f26163c4a28f1b05e24f3c3a68f9b273a5cea058c0051f16011c04087591eea15947c087551f2e01fc03c8f670f3e1e1c4ac90fd227a2f7471880b11e3600b465081b324a6162c18f8c551f3502c61788a5c8103020403f804700f23d9c0028f8b0e5a439c2c5858f19863e4c71880b10aca3dd42db8e79276a48ec1a08f1a816301e47b3807f000a3e2c040872d0f06330c71890e70b1a256487e85030d72256c46c913d0b1601747a2804719da3e042b890e50bce22043bd8f9b1d66036c78d81b304fa58949da832906420ecc7758e7912e20504058809f0146086c4d48f57076a0962058c1b3063e00bc99096d702c6028487d8c19099e0d442138a290731020603c8f67004e00b47188f1b05e229747c9858f00fe01e47b380051f161cb40138e31005a3c6c1788a5d1f261e0c4ac90fd00563acca318f9b008e13f42f587b31f021e742b28f97057e3dd203fc08100fe36a2040c005031a3e2a03fc0051f16044c03f8f9301623cc402e80811f2e0b140028f8b19d61d2401996ad1e8a0a549e789c106720ba43bd8f571eea514c20485bb1a7a0db473c40b1800a02c47c540819e8a0b140028f8b19d60bac16982df05d236a47988f1b1eae00cc4e0836e80ff0b140028f8b00f23d9c7a282eb05a60b7c1748da91e623c6c7ab807f1c6232c487c8e79275a3e5a03fc4f51f36011c0028f8b00f23d9c675833d06de3e5c3aa85b51eea159403f4047800a3e2c0238da9031a02047a2895f247e255c09880d91eea01e47b380471b5200840028f8b056a39e4a4492291f2e1dec8ca8f3081b301e47b380471b5200147c5840718e23e044ac90fd2e92179406c408180f23d9c0028f8b0e5a48143c28f75000a3e2c3ad808081b31d64026895712be46ac91f8c69289a18640f88688816b20cc3b14047808e03645a840479e8a036405a8f75008e3cc41788f1b000a) (q (ReplayFast.packedGroup 6 0x43de36e86faa1df28e43308b9495f32be43328a1e8f531ea42c450e99b2e3a8c0f98eda851b54e494c834b06920c548f2828d0e4936b66d68646a1cf56c488347a98f52122a57bca552e2a2bda0fac1f5271103ee25880fa906b130c41a47b38d9a1eca1b7c21506dd101e2578406a1cb0b2cc2f42a58e920a927d5c6b7301d11be21f846e96df2dbc7d5464d8c9a4dba5a7c63b169d0f7e1ef9402a1bb12acaa150d58caa60a21fac4db07e915162638544875b13441d6404785ae011a866c6572f69432e02e97e2a157334462342d980b20b6284ac2f525e1280e2678a02a1231154406508f858a5c5a842cd172d450d76218835c88e712442394471892211c281fc79f3085319625f8c6495e7083c5794a2189425caa271c4bb09c515460f88a2084b7154412d50258ab24b8a80ac4bd097e2b8a5d3c4bb174d404635a84952f393fee35b84932f391d7e21c875e86c70d8c2dc83609fd312bcad8883a9fc716fc5ff4fad86260c542c44bdb97b624f45bb4d0189562532645c383147128061c38d008f0b12f41c194cc8ebf124cafe46ef81d6037c64546d18da21bbc3c280e930111c36377875f0e1a03a406e875703be09aa34bc8270fe610d41cf817f0d2d1c36377875f03421c340ef87571401068625681a1049d3eae5d4838516fd2dbe1c8838b16dd28068478481140260223d5c5870f553e760a18d988eff0784410877e929b25ec4a64f979f2e26d27cdc76d0c8d3e5e08b89e28c9b306498584150c993e2e01a851a9f033cec79382d11b3d2536a87894c89f71d9427d4f758ede4a62674c2eb05a2402207dce8b01f633a2204c31108113d9e366850f0c1d3d5e284857486fb50441be42cf9e4e3cec1678f4c9e8b1f847dc4f318cc22faa78dca2f0cc22d7277fc69b24bd3baea058c190af13ace34e869b0c912ef69438bbc9d071f14c1690c49cf31bb498e4e638af215cc3a091ac8853208c2144e3187ce42ea6e0c0350062183a5decbbd0fb136f635b8ace9adf17746b74dada5ee19224cbc281132d36a61a58cd50f8d35c62b9857900761e3428d40b383b602ca6b7c81b30c530e61848c3906052996b448a649aa728643308abe9a97404481282d71fd1345e7bc8f2705a63cea685c0352de107b60f68d7d1b32080c6cf4cfb8e324e6267cc31128e202a401993da99ef22ac84388a112f6251c86a4cf3af323dfc2f88f5c99e3532c1a44ced8502451485d4a658de62992675c07129e126064c08dac99d30d14a158cd586961d241a24cd3ada64a52668cc1310ae312a666c5c713e93136bbb90f71899332636793ea998b1a746854c1b98362b4265dcf791eba33247b54cb18eee1dac2bc4ca583265592638c84118e1328e4038a289943175c3238069249d32661c583931651325603c83449917077c9354c898da65a32638c497304931b6690986498d35464bba956693fb171c4fe4c558d6e1acc55f49a993522c32559c6b50d6e2aca555c6b70d662aaa0e9c64b0c8e074c99245fba706073c37785fb244530e63a1878e969f18e45a74c1b8c7a49aa5f8c0f92c6648ba5e7cbcf17e214e47d54bf19eda154c6ce4bcf9eb63d7c2a38d9a979708eca744a05940a039c00b4bc78b8e283a5e2c5790ae61d0428d4bbd862a0d2a041c31101052eae38c851a971316dc7bb4b55896213a25a7cd252912276a5a6c30708bd2cf63d28aa3817e16221e7caa3079e2f6257dd41110a12bd61c58bb695470f3c55141e383c6076c00b4ab98de62ade430918908c23d6255ac86123112a8e526843f17792a465fb843914d92a0e9d68a3c94a72f0460b87f3180d291634e93f094871a347c14a3d874a10b23dec7c30f7a1c92502ca05002d282635a86b31411106e26a841a87c305fc1f04a2bab76125a514c50f2e3528168f2934894031a7c06149eb8bba1fb24e8c0150bbe53424e5c48f29a9268e0e989a29383074c324805f044926fe1d5964493631bbc26a908f04da076489c49ada8e64e3a4d4cb010fe62b9a4d1c1c9002d267633d801730225612120c2411f59265e1f3950d07d9265614090bb069220cc8a249938026002c0d74991857261524c6c5050cfa15ca4c3c4d5300525fe1d5842c92ef04bc73b4779892a42acaf2441d883a1fa43bc40d7838a062406b494f929e5c3a4bad58d282125ce8dd927892e31c7499e496f806a08b24b5d84123cd25a61cf960092cf1a0caa049618cfe5d824aec5090b51253e258966c929b22848424945a482250e94095a888d71c8439187d91a490d96235825d102622bc84397bd11a223ec3e9836488d712fc21c81b704ba22bc456908711a223ac47d846a928302b46d8493f97e206dc582493389622322498c6bb0fe656f248ec4c3123306dc48bc17b2e2524563618cae88db44e4acb436588da0d92489c5050d165b82488cd532fe5243621c8d4a8b47168c4164119892a0462483d279028e46ea47bc9b90d0e3cea476c29b1ff5237626a970d3079232636594bb09d200dc45fc4d1075a02dc94d48bd915622b444188eb2c9d22e62599814916759348c3489388ce10a2448c4bf0706223eb5d9184807b0a3ca69803c91131b0c44f89792f56321a443c5092b55221636696af0a224d62434c77710d12206c12878290ff1f94392487d8e96144a43dc85509e521e63679183106d21a6298916d10cf) (ReplayFast.packedGroup 6 0x5b0c06380cf11f60c3c1c18493045e12f461f8a6117d6209ca4d952b02e223cc39887df220d2a463bf87830ca61b74442c4930d6e12f41aa979d0df60e0c5488951233628e23c1c6f10472452c2c285830bae328cc12878319425f5c0d38884a5c71b7462652e186264d22138c27103be19442ef8756a5af00bc8ff429d90aa53b20aec15d053928ee37991f30d163e0a474c94d129122f62488a3a86ab1adcc33425d846206dc45e825d06ae0d5447442098472102c104848a864708c426188271a1a22ac45088830646289a968d39f06ed4b3625396768f674a1c38c90de85370e7c14d8d0d038254ca368c5052316160c2d4955d0f6519ae33586d0873713441cd46b98b52456c28786b89bdf37c46f752c988f24dda961c47902d94b06007800b03dd4ace25b848a9be315242aa85571be14ab67bd8da304023aba953c06122a60352951ceab1d3a07ec6be52a1807e145a69dc06903cd34ae006800b2601318e0068d3a98bf02540448016952703ac695485189263e7a41ccc63050212cc41e883915262e1434d86a10ffa4954428884f0ee21c92353c6a10d4e60bc62f4fad9f5a1aba896c2270446027c342426ba49a1a7434d826d04d611fc08f8757225a05b294ec0ed02ad4a66111809d2b8d4a4608e95b298db22ac1db964a97972f2cb574b27871a0e0c59343c7ad5e0f1a3fdc09f0d0208b2193c8412daa34820e9c6750bae0c9c376986518da205c3fd81d2829f02840a74a298da6280c225927914525b72944d4992bea079a41fc8132e11090e25d849109be090c47e4801900220fc3dc87bf0ff63484c27528190aa26fa121c22f048545ee36996dd1912200c3eb972c848705e41cf8242a1e712bc8bd883d2c5a4562688c6d3089a0e9451496dd21e649e45014a29895e135c40192809003344441f887910021f5cc2748e18f720c723f2d479101d0f1e2d485ab0a22161400b41d3aa32074a1e2c3c50f721efc63698250ffa1f921e2c6d32dba344464488030fae6192199c16f22110c9e4008a2884872384450824704860f141e3869106620c9c19952818ffa49ec690915928420ae4ad8527b8da61ed4a10881e80f714cc03d52798f721efc40f527789160da42164b698f7e3222480c30f0f0a2404af6469591f61a545b4526fa56610b2936c47f24d312141d49844a447488c8c247e1889a1f82864c685045142fe06f9539134602141154a3789660c441a390c909ae48b41458a370fae1f5485f86a12d1941ce22c9072861b0c34b0e9336a43b21844df5079aac25ad4b6c94b301ba021400b49bf8de2136483c47e196a60e948538197095a1f8490e428d89ae0c44259961b024261ac4df915d051a0ae43eb8328a4bf062c0cd8016a49f114c56951379a42560288cc8a91a1942cec1287e49c630a0422c8e30932b12cc22c899499db1b2442f8706991702dc0994a3f8512005a4f6cb3d1a49265e6458a4e9197214442794790ee2504441286332b7522c61c989ec90d721ac21b913690d7288c21e8a3e866b12f41c383348d7f1fcc2fa4473894242ca1d0c43714990cd621b84de84ab0a0485d8ced2eea0f9a0c7d24f0a5104562568cfd031e4aac12a40d1904e08c44cb87b107060c3c24a84bd1156421c45888cb12f6220c47d8473066a57b435f83a12232045408880d10e7221ac21b88bb04f9265e25e8431073e5f9488c4995932a5eb44cb525b874a0fba41ac4311069175625985d4a4b33cec79e854f1e6d2c3e2969229161d494e233919308c9493ebfe9248937f0c4426789be9bdb401481e8deca4931dcc8918378a48315ec3b6857287eb0fd4528523d8fa66072590c15b164148ee217859ca47308dc2588082a46b5eec7714c678882319a657c43518cf319c657420984120c72917c8d3167a47a42c441a1a4d61cac9c181d7255606843ab51278d6a59421f4c92324190cfeae688050f460fa419f9126a16b42d444f522b862e005a912c0372df9488e8449119892212f4bc94aeb913e24bc57550b5925e42d2488c911090a5c7a633c17929811c3e1e784611db9057e395815f0236319c387911908f203a495581dd2a2d487e94096a0880b10e4202520d8db660c24f0cb6f13c14816225945ca3f712c407791faa38726e434388611f05343e2558d0e898350443ec877522ed101e2608402834b0e940d28d232386112c2034209a89e47a20c8c16f0346064410481b508352e4e5c98c3ca3f749ac9c1986d275e093a8f4d58d1a49477eb8a8bf4a39b0e94269844b2399346e4bd88a11a3547768d28aee95070a0454151d78eae276a541c4ab1a1e0c4c26983a5047249541458289103e07746928a8313b547369cd8cac95bf045c56f51c9862e464a158c0ef08960a0485d83e7062647c404382b12a6d471e64888f6a38b110cbe543eb890a11ec1f551bf9026280a8ddc28119da5eb41f651a5898a60ea7d5c8fb11125332486c4bf121907d624986b70dbe12fc7d586fb2f3a07d488d409b8a1a026c3c68576a3375f0c5bd519595b61ec45855193899e47728c1c11d22e7048400b516582420ab41bc4fab892645947d595e5113e07f4c0f5165a0ee124c7d582032bc9458e01780aaa2ab5f4c220920ca29b054c0aa802f020945265e5801689d713ac2455143836a5c4a89cc093060d44c62a38f78a20f1ebc14e50f99292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34544a643259ff610bc1924731894233da1b0c19f0cea4c120aec5c71411008e4bd909d190e1cc44138023098a08c418780c71112220c3d783610fbe0572477c6b50d6e29ea474c15702a6016405548e182a653ec0ab48cd8d6e1acc53a489995de215c58548958d6a1acc61e4865994230f23f8c6b50d662c0a12acbb7041209546208b0920de1bcc85584af10aa1b4c4fc84f70f722e7cb9f8fe9247a3efa3b0c6df13e625145574255976e1f0c5e387f10ec2304c56584930d6e13148c288ab210e228447d96c32bce1394062842f18965cfc12a85ba8ec31f0c5db8bc70fe2304c56581f50d6e124c2628a69230a22444559087173e228447d87610b7613920e1c1f10386219444a487b8f0a2b72434c2eb1f1920e608b95f68fe3061483747eb95de0e0c56d47c58b8e26d23e1c20916111ede3cb9216888b027c0ab43a3af22027c0b7914304550c9625588e90e2107461d284ad032e55840e89298837f12fc24a86df04621ad4413865521aa4844808911b128e25241c681c1037e25ec222979f224e23bc3f8832507451ece13187a7809e2c84123479da4be08b23cdc42f2f391d8622c809d132a46eca9b89df10721ff47ba470d89221acc90844ed8d6a5efa13cc82905020b1418f858b0c7e1f143438f7b1e261cd413c88b712ca1edc3cd879d191247347be877303d22104c2d8f6a886f0ce419b85a8841308245db43ffa33e452a1d8c7eb076108261048bd0879b41ec837434d99763c4a14ecfaf278a502a094c30500a204a2144c8691f763492104c20909b2433c14e8c128413136414e8bc7041212ac1448c1321064204276834d14d10d8e37884d9280a29b4692434da4d61364378944503d605a48a7842f30da47ec892962f10aa06d411c86f320de03cc1a686cd0d5e15149fb97190b2e4d6c0ab865300de2b2c35b820b0dba226c4a586fa869b1bcc4dc8687159623347938f3b06b23df45368d1716b90a262559383023649ac37884d904721c3483781e10ec21bbc1a691a306e6449484184ed152610bc3e18c71284a3494a3c8a69152641bc3e197fb051212ac1a2848510aa06d41b1914b034e144495a80430ca601bc56591a904162d9c1ff889886c720241f782718062055a104ca6909b209c41b184a3210642049c1811b09b21bc4a22926b30da08243c990e32a590d8e138906f2706046c93586f109b208e43798363086e1e9c25783cd2b9a23847e347a7a0de49ac9c186f310c2041c4ba87b303ae0fa451d436384e20d8c8379383023649ac37884d904721bcc21b87a7095e1b4c1e683a50fca075ca559414879b1b4c2579445047261b44698d6516210d8e36c938302361364378944506c509c69c1811b09b21bc411c906f234609c4251887b0d9a452c2eb81a70a2252ac30a83cd09d921ee83786f106e61364251870d10f62b2c36e8c3b189a312a138c1e120de1c34379891304e221844ba49138de610dcb3e8aab12262aba1a6c6f320de0d34430876092eb1bc426c8239020e2b4451c8974886f215421b90aa92272e0436e86fb129222847e48c068f4f2abc3d38c148a8b1aa42a247a7a5c630122a2c6cd12261852260c4c10f4e1512536d47325752986606865917f9286e32a8ac092232f6c5ea48ed893e2a622d6c97b114212845138c5b105e03140b787ad0b592206288850f11010a7614e8bd08f071f643b98646886f12bca76429d853a2eda138c4af0de2136411c88052b9a51dc8a584372a321e0c3dc8585034e2d3cc1282708ee30e1c51644378da610da3b0c0f309562b44083877117790d8e0d091f10de21364a22926b30da438c9c184ad192259fc10489c88667024c0ab429d978e0a74048d38324d6046c926809102ae03b4837429da0de0d8c19986d9095e12f426d80f3053a43143e28805261e31541a689b90dba16ec1aa8a1b158e2a34906917d140116ee1c38b62869b431407987c5261e16ec40184af29da1bc426c81e118e211941a68d248b7703cc741434d81e61f14257834d051253e45de83130ee609c2199d06f06c61b64b5c84af053a0ccc56584bd0d6e136cb9f87892cf63102199c363095e0a7436c86f10472078456583330ec229a2199c4bd066510de40295cd0bae165c88443338da6136c61d973f100a57342eb91eb0b2e0cca1b1c4db0de6487483783630956136426d82390de62184855810715a21dc44888ad1020e1dc4079907b0de2136426d823903c2205c51c91250f7a4c3c23284370b762a9c546843911d910de26d8465149a28bc21b88ec8b7712f461d85bb17e90d8e83784db0de642ac1b14a39a296160c1be495d90ae29aa467c383152d22161c18ba08ec312f40bd90bd23d610e41c18b7887d3047c3ab96af12b90d8e1b183e90dba061425e968f159e286c54c8ac70d6a0e0cbd143e986c612f4386968f159e286c54c86b50dba0e0c8bf86530cc21e0c5604363897a1adc1b186dd07d226e41aa86fb070625245d18a392de62e521f4c3e90d9a124c35b84bd06aa5e7437d888507060e1c2178949074a2e8c58d897b224e4e543d683c703ae4b921f4c6b70ca65c048f9878507ca240c62283e914d90d8e54881e10dba0d8a0f0c4d9291e39e43b0882103c228f422593ac86c71adc25e888521de0e0c187878523d623ec467836314c22884650c66114d929863c288fd1142) (ReplayFast.packedGroup 6 0x11ce561847315b11e0e26b8841102e1e0a48cc7d7103a5f52477c7190e362da2466c5c7134d232ea8c83dd2acd22f68db966e91333484bea4895871e2e7a442c9b503722622441c4c317e9220636a87d12d8d200e8028ded207a5e0cbc047b5a25e4baa3d7c54120a11e8e34e95288f170b9c1758f4e8f074e7c6bc4771974e42f2386c0332d211a3ea2f8ce92cb240aa31fc3af1a4118a6915950489db017405244e5893a1adc12344c18f161e34392427b87660f5c92983db06ce3c7479982c704f50d7e69085d906bd112640187fd2b623484a8d43cd850a577c1f3437d890a0ea4690837686bf2104b738d2086b70ecc08b833faf4e2f1a192c5d704721b34bc2858311010c761b892b91ab50ac61b38b1084f30c44255962284af01a4144424f8bae572a103c3c520dd04668f8824e822f29a410388550232128c9d28023176e082408c820704ae18640f48b09098a2c54456889b115606e432d84a3022e2f1c64884cd20de228442a84a30de62b2c158827909de3bdc217845504162d8c9ea82d11de909e613c868a85631adc3c142798a0a1b348c591a70d4a232a08bc4cd20de18640f481b9098a196c37986871876045c472837c84af0824011861903d2081c58481b910aa196c3799234822f04bc08b8e60840f008c08c8bb7041241bc32d84a30c322c2426281b9234a1a3c35a86b7170e204c12b84c7089218a47dc91772a6a48c403381e7002a08ec5888207100a131c26088530d4a2b34691979b275234dc4fe420788920e9425181a50d622b0c745820684af2c2430c81e9234a1adc35a82571fee32445674257a34a1acc35a81b90cb6186437986871e02216c61f420784ae272439192c6834b133425186d310b61a9cab584c124f25ee208cc0230db618645db8209034a081c13c835b149e12f408c8a1914d61e241924119949e12f41ad8c91143a29ac44a8a5f023219544cc84ed22361dc40e082b117e909e637990ab04f20f3418e91a503ea611a18ec4bd11de483453b87af161509e61e68ab323b9081e53481a5004618645db82090de6196c1e6906f0c7e27e4862827910aa1fbc1038c552349081e466920d12922544450892710e6081c5008a6f28f62b52103ca7128ce2bb20d2c023176e08240d2831d040e265c1ad8a4f097a5a3c27288fb210e461450e4207863a1bcc85582070d6a1adc4778ab31536221426296bb2dd5081e8d28206863b0cfc18e835b92ba293a18ec997063a1314527835b1922297a068c0d11a190d6e36d86b30caa45fc27688bc867f0c743798c912156131458a9087128e23ec8d290d50d6a30243c28b96863b287444c820719221fc2103c7eb241a254443989bd15dd069610481a500462edc103835b098a0c744cb8b15210e251c19f918f10aa608c1af433f898a1bcc1ad831d132e2c54843894720de1b4c32d84d3095e1864343833f19be3f1c3868855107a49e43dc928910991c368d29823119e2aaa36bc04d18a10d6e30c81e9067e463c42a835b234a06e435b8edb06bf233c558433f8c321bcc4dc868711ee3b8c0dc8996840f08240118bb70fd6081c18ec4d3074a12bc30c86f311ee335c36795cd1f8e1e8c698831d1cce004400a81e70dae1ed493c835f082e0cfa36bcedb074a00142138a3d0c4a112c60c8f38840f2edc10487eb004618640f48a1f11e23b6a0d2c4af00462edc10482370dae24640d2885518fe555440187fd040e134c7e393a90f463734c2783dd21e5081e30c86f310aa463c34389b903d23b8c0e08bf4834b0824011861911062edc48c820720de12bc30c81a51372134cbca86290e1a1acc52f470d8c3226e456f462982de131436d8619234a06e434794c9170e10bc409941f2dd24562103c2090046186444184af176e081c837435b932e591c52642078c3207a43798c912f2a03c44dc868702de081c4cb8ef70382291c524870d1461081e26286db234a06e458a868f299222b45c3889b10de081c314806f0a3a16d41ad8151292e3bd41fd8bf49107278444149198c321fac441c6f3238d008e0118c4090731adc56f425582aa054c04296ae8047095491b80228cbf197c6124731a7d2065cab080dd01d24aac4d180850445008e12a87c300462f1a1bec6df06fa2b2c48c8bf486fb21545678bf702f61b7c0db91132991008e5db80230946215483788e5099a1bb4ab18a69109e0df440e85830f3e461445588a115961adc3988c3b22b61e0e06280f32df62e7a398cfc9048a2e7c0628bbc88e7477c53443738dbe2b0c37d894911425c545f68b7d1f922aa2011d06f11ca008c07989dd022e0dcc35a86ed20de1314afb865308e6175c3668a2b0f0511ce36f84c504c61ad4afb8d530e6230ea1b9d06f0dda0dcc26284730bae1b3451587830ca6045c41c47838bae1bb465198250f065f5241ccdbd2bed11ce83786ed06e62532011c83920de1bb41b980230d9a175c08b86b5098a1b7c13195f71156194c2398aca907341bc37683731895008e2628ac3129a008c877883880472b0c08b849f061e209c26286df0462128c13195f7115622bc84388a1110623441ce8d5318ba316c39896fb0892008c5f4494d9586131408b886590ca57da4a2d80b0455215e42b84930dbe12f43c28fab11fa288484388a10f6641d2489d10d1b591f7e21782228f5f12ac24a894912a2)) (q (ReplayFast.packedGroup 6 0xab6014827b14761bcc5e383b3022e539452185d70bca3e0c7a38cef026a162c6d581550242055cb5792e503b618dc31d82ad252a3ddc1628f690a821b5a13dc029178e06141d98117059e0d6c7a394e5034e09ec32983272d0a43bcb3e82fb092212fc05086f70dea05540ab8109018a3adc6a943278bb6329217dd0ef2cfa0e3478d427b80523d1c5e385330b163e0c13d80a10ade15942b58f8d1eee3da43ac977d1e3a60140a582b18b6e39ea13dc3b3022e2f1c16781a7002600a4299813506b60d446d5815504f60ac426782ab140648142258f3322da076c8fb8f591eee3ad40ff8767003a42e2158cf8306b61bcc158868703d24b92158cdab1f063d1c29983b3022e186417d82b10ad2158c7b48f77004216d48dc8f9906e23cca17dcf831dda18f431b9826856336ac1d38cef036a55b4158830706160db41b383ca85630f647ac81f914d109ee1d98117178e05540148dab1f060b3c0d3800f29ca3d1c2998cef026a1bcc15691890d0e179436685050bb6064c7b48eb50c2a201c13d82931eb22c4c78e42ad88ca3d641738b6280ab49042bd87910e7e1cf48524029978e0d6c1d981170de600a402a84cf074a420443084af2b9a2014a3b83c514521ee493c83272d4e1c9415c8a3d24620a4c1f793af06f1015601483b3022e2f1c379805510c2135c257880528ee0f14193835b03d24b941d98117059e1bcc0d382ad23e61a2c3cb84652ece2d8a02ac0290766045c5e382cf06b61bcc9f0805503d24b940d391f30d161e5c1588ee31ef2353c287818f000a3d747b585390c4a3082167c317023a161407080c285634f8426b81e925ca0d7c94881a70d161e5c77182b116be2cfc0e08ad88563194479d41a798be05540ab81212d5d03b6090926880ab0ecc08b86f300aa4f8407640558052175c3668bc70766045c37983c510c2478402a88cb100e143c3cb9109034e064c1ec87510f5a023cbc285850b36005c0908152855b4a448b282a1ad5e005c28881a701265ac202ac9190f065a9c44c40298766045c37980291372015484080ed878a218202acbc7005229944dc86530766045c37983c510c24f8448c8f1b0542141c02a90fb279215ca02ac02914ca0ecc08b8bc713721bcc1e2886127c23c6c150850706b65a148778055098624648f084a30dda135c32980ed01120ab43a1873d277a42a40a596af06f2177c4208646855b46a43a683d92ed230ea076cf1b178e0614561835b2d0a1b7c1d981172d920554076874302125b3443282631aa6346c45542a192321bb426b94250f06249c4a697d480ab3cc452540298de62f1c1ad83b3022e0dcc3438cdf00aa420443084af11de49ec1508a2900510a861d284cf095e49fc8c982b906d2357cb9686a321cd00a625788ef24f6337c1d284cf24fe1b4c1f9818506a20ecc51e8f2724620a4c8c68f131d560fbc01488330ffa45ec7bd8d210d4a1cd41508d9f0b56052c1bc42a180960b2c6a082a080ab2f1c37983730d0e04d41ad83b3022e07a477184d7059e0b149f08861095e23bc17d95c51ed601541568f4d05ea0bbc17b8d9f1e263de400f872f0a8e472c13e42adab8a0b141d982ad0142024cba382f10a320d32156d5c51ed60abc1568cdf1b3e03641be88872d3e0474158437d8f1e44c452b42fb8de60ecc08b88f7058a1a1c1ad81e91dc604d41a88f2706fa0f746cf80870602028404982fb0a563de428c8f131ed65a047ae872f005a35021eec3dd04ee5f9c00288411ef90f761d988c1118e44f491f8b731d560f641ee8f131efe1ce400f827c86fb0ecc08b86f327c2218425784d70d0e337c1be848b062e49fc1ad81e91dc63c9c7a683cd07f2021c050852b002e3dac224944f08e511261bc8449108218fa1fcc3f901b2292a167cbc706e606143798687059e2b0c87b88f71292228423486290d1a1c646ad93c902a91a3661786519ef20b7c1758f132962367a314cf271a2e3e041638c7d1e250b3e1d9811709ae0d6c42d84650de61a1c0f48ee3059e43ec7b5894d08e716d47be42cf9e9a0b3c9fd8f2688d31b745ad8a8b145e31347e48b1c86e72f1c1ad83b3022e1bcc0c283c510c24f84840891908e62f1c1d98117078a1bcc430908106e6141c23487430e7a16a406286290ade5d1c9de814b1e763d747938f131ef63dac4828e6e8c530ecc08b8bc7210206141e28ac306b6055408490f90c52220cafb46299142228a234c3730a0e0d6c5e381850766045c1e286f310c24f848f0908112321c6c38e842f1586135c31497d51af2257408483670ca201bc0a5980523522d6c5458ad92bee11a42618f9f14451946b6886390af518a61b9850706b62f1c0c283b3022e0f14379886127c24784840842f09461bb426b8841129a03b404a80892ba618a408e944f162118a6044809500de2b0c0a990850c5203142b285df0ca206d434686df22361bec23484c31292252c450889b0492082c50a468d8d1a228e53b8a2716151a36451889b04162872076c15502ae0474090944f01da574c58844738f2e1a342398f3b1ef2345c17593c91b3d0dce1d981170de60f144308919178e42048f093e10946061456186ed09ae0d6ca1287832faa1f5469083a921660f6c4a6892715162b6436f86fb1292346c1b98a2e92bb05549e48378929b0dc41b493d302a9249e8d494b12d91) (q (ReplayFast.packedGroup 6 0x5d4b478b9f038623ec47e90871142091c5fa8d0d1589091e24f8c4a82eb013c25f8361045200a40368bc716a61b7c0cf86cf095e2014ae682470ca605d40e1890312461bec19fc6b71595070ebe694cc82eb1b7c0ba81c30df5091e26b86130c22320c3a386a30d561764b4583ef1a42214cac6841d0f960d3c167893b0242438a0bac947210e05d2027c361005201b45a9955f0dbe013cb828ab3048e1bec60b865314c22ac41f28fe2848f01b4014955f16a608a40279705089a2e04559894912f6305cb7f87ef127a2abc2d68bfe809f0d84014806d16a6557c36f8b8115621adc02783f10df6305c329815b94c224a41f28c00809f00a4aaf806d06c22e045a986df009e1bec530928b1fc5013e4a39087009e2a946868aac809f25244508947210e1b7c2f283b3005207c424e8249048e033c063833f0013098c130804f02b600221b0c229076600a40368b530bca07c433a8cc906c20facb478b9f18961124565849f8d6a12fc36f8fab08d311a4c0f44498052067c45088a711fa2614b59979f085e11221f5c3b3005201b45a9955f19922acc2eb86750dbe067c2f281f11702305c24f83eb12f2260c843887117ae2abc26184e384c211a684387b287d75bfc49e87ef25b22ffa114c02900da2f1c5a9955f0dbe067c22c809d09c60fac3288469097e2e7c32f8c4b0e22194c11481b520ea421c321465f897e25244a888a112f621cca668c4b0d6a5944bd58aca8ca311641d282ab2c4251b4b308017023a341a234cab30dbe2e041f886fb0ca6298411481b5182e19444bc908708d1194624f893d0b462ffa1f8c947210e2f5c6868c0a87d711640cf88052b9a300c1f8931507d611fc1d483a7050e3484c22929122e5138e0148bc7013a11640368b53033e19d46648229036a138c25f9075210e2e7c62586439f562b2a271c0292abe01b466486f310c2175c33a819f09c64b647f144e3900e1ffc376913688d3098419fc4c317ad081e3d6808f0b2d070e35b8a9880db01b4312415d845a088c32989aa829f4224be3406d8052053c0cb86f309ae01b4329815d09b6070c4308207178e55848538fbd0f0e1f84074869b109e353c881851b20f25da47a38459071a2d6a13dc6551875081e32984730f0e171c4eb415d80da194c0a78029178e557c3c3959c80db1b7c014814f032e1bcc036833f09b612fc1038491038621840ae90a71f061ac4342911b2f3a027c0da87de82bb0cfc0e1815d040f0cfc26d806d0dbe053c01486f30386081c43086fb128e421c3f0817480db1b7c0a78029067e12fc036849104f6057485387310d621e6a0aec15d092248441c88a0e80db0cfc25f84db0dda00a42d893e909ae1b7c0a786f30386081c43086fb296a446cb31884f129204240da87d512f6609423487ef09c62f1cab087870e624aac1108639129a01b2271c459050e5642234d33117450cfe014814f032e2f1caaf8fbd1fc5074622681d084f755f401442078d6a1acc5cb41c3805255f40a7c14f173d05d65bc8d0d1735053e19f8b09159630ec23484e3029e19541038c40829f241c25f849d0d6e1b7c01486fb242252d4bce911b128e25241c68109009e10bc843892f11425becb6f8c6f018a033c063816f02ea283c0a78d0d18820f14619414f836a1bcc0e1814f185a2f9413d8b56829f344459f809d029e43220e1c6190385138e5cf833f1612312c2718ac31596127c36f86fb129222844bd882f2f56484423444e38c4a138c565463f814608aa271c4e31876195462044e389ae00a437985b10dda557c4309663109e1f54c128c4b17ea1b7c0148c131876288432f84e322662d8a13dc3a5140609ec5e1463794362b1a314d5a9113e421c6208d0d17e911ce2398b9a8c4b0cfc584446988d2304a30aca9917462dec88c909c89df1ad435b8a9a88e719545ca4469aabe00a2224c7ef23b50fe62fb859687bb0704632438fa1f60b043b7857886fb0e94a36835f24bd0dce030954a86bf08f48e442fb85f627121adc125024e1e721a6cd2125a10c9e18b925e85f70e3c1c98b80805300a41d9811720de2f1c076c4d7245a12ac07980ed13ba020a076c4ab062203cc1678279069633540768016855b133c15b8a3c85430ae451e427b836a5f12127c8a121f1064e55284e516ed00a6837802910aa0d6c1d981170de6064ca728a6921562c24257918f09ee1b4c47787b91fd20f143eb8687309e07a477181b9036e2fba0c9c8550de6064c8558a6909461324277865b0cc2199461d8c25119631020c9c855231e0f144dc4029805209ec51d8bc70766045c167835b29ca0ab43298a6515f21b348c7824f0bae1b7c65182fb064e021c15092e5032602cc0da860f069a042412f908711f6170c5f08bfb184e4d0c52a434d99de39ec0a992950c862e22193c7971a9a02ac02e892685f709ec5e38185055a00a4532918f06b62be436f8f470766045c1678dab05f6055465b855702120a849728193036a3ad412f8201210e285c519888914b10bee3cb88691a990ab61d98117005253947a3827b147633bc5e38185059e0d6c3798f8314861b348c782ad05f632dc15092e5032602cc31d925d1eee160c15893ff064e3e3418082ff2b260fb43e486010b510c9e29f8be115762bda17dc7971f1a0bec16982df1e660b5478e42fb95162c2451681f5168d) (ReplayFast.packedGroup 6 0x11140ab80852a6204ca0c1d349002e02140a641118222304a0aec22b04461a040d84111959604440cf906f097e1b7c08482631156228435b96c3018a41dc0b781a52c0630ec2e181c3184904460888ccd022205740c18907141d060e04887c482bb064c54b89a5029f053c93e411198262e7c0cf811111222eda088c19f030604445658b9f02ba065c0d38bf5182231020d3c4bf086231ac6194197801216fc5e6415d80122f4425f8c3303a231bc0ac889f16c6421cbc5924e82232b2c0cf81110ca6060c0d281a702ba073462183e5032d073626b86cd0de6175c37688612cc6213c3ea98250a1e3d9c306816f0fde480c62541978b86307a0aec653032e05720d3c65303a6069c04f8505248215cc2bd95ab240201a40e68c4103a320d45fa41cd9002493c1bf94770f21069e0ae8c40832f0f946254111834e065c25f81cd0d6e044454f888f152d07360d38197034a123cb9f9210832f069c048819714ee405436e8354834f067c19f84bf0dbe1bec88d8951036a21cc0d2848f13965e74217843d034d070e340960a8307060c60941bf88620f720c1cb9f033e2b2c0d28c3b092612fcb018183113e22848f5908711fa0e3483a95e5139606d4217973f034f2d8c5698bf4834b00245e8419f81222c220cbc7eb15c5064e0488a788087010ca5f8bce812302445e34181839a57ea0bac77725d5057632c8c2481af594c06b81c508da493206bc4d50eaa09b40c480d70d464b0a0adc431154d04464678a9e81a34b04b7c91290209033e0cd8099045901b616781a6809f0b3c12a81212d5e552400b400980120ecc02787c280130024067984900d9033e0688b53005101b61d9804f0046033c0888009176e034430c806d02ea0574329815b156105d64488c1682bb0e0c0c0406d8766013c01180cf0cb200245db84c5005203440cf85e50db607c40368b8b0fde34a42df8b90819f00a40688b53019d044600483b3009e2edc262802901a2067c01186190412094c25184570222194cc24817502ba089c04e80852d965b94ae34175801203441d9802904a6013c01181113092128c5db84c5033e179436d81f102ea53fc3f7806d03262b3c4d396ff1152344a036cba315321284036909c82eb094c0ba88cd0327091c50741758cb218544eb8b8b0fde172c6948b90822300a40688253019f0024c24836080130ecc0278bb7098a03440118029100a5734b8287ad02ea2d4c06780090cb22e7c08887850706240447d8273210e4c54686842f154e2f8c635928b17cd044601497050c3229845ec928b243e3432067c02901a22d4c0ba95cd0f5a2014257804f176e1314118819f0d221adc5588a99061e1e141c18491120223ec4798273272100261d9802901a22d4c0ba9705009e2edc26285e500461b6c0f895f70df6446c0888947129225440e09087114221cc0cb8785154a064cb7d80cf0011065e01480d116a65c140e18a8e82eb3fdc068c3b3009e008c36d861904122edc0d280d12d6e1fc437d895110e605d443d8af082eb48dc01440d1834a05d41d9804f004618645db802904520d3c1d181bf0c6e11cc32a959d032e3ef40e88c3f185603445f541bf869e08a41d9804f176e13140d2817500461b6c01481f10df6446c4a48951038225ec43983eb15822b3c54c81bf15610fae0cb8fbd03a224443c28b7a845305d41d9804f004618640148457069e08a432986370cb219540cb9791183908a61a783b3005206941d1804f176e13140ba80230c321bcc88d81b5038208a40cb9459154d0d3e1d98029034a0e8c0ba804f00460d3c1b043a3a4c22b0a1a7c6190c6e273c32a93b70b9630aa0d2c3b3009e08240d28175005255f453c41a582ea013c5db802907d655f40d286b31556224454a41a58766013c011861902ea00a4abe8637069d05d61d9804f04122c240ba86b70766013c01186db0c322edc01481f1098a0fc40d281c30ca6196432a8c3f183a215cace845707450fc61d9804f176e008c30c81a503860fac448959c87d757bc0144361809e0d3e56f8bb68453115c89641a58766013c011861908e606920e1c04f034b20e45db41758766013c01186db0c3208240ba81a50d6e0ecc02780230c322edc01484c503860e942268229048e273c5c7911b129225440da88a110e65b7c3c2816f13ea128c7a242479286344a114c6b706c1069611f83b3009e008c36d861904122edc123834f2d6e2e3c4a48951114221cc11495a10f0a26bc0d2899a869f0ecc02780230db618645db84c507d60d3c4f083f112e6273c1aa43f1847e1d821a7c029069e091a1f5c3b3009e2edc35b802306c3186423996ef13ad0d3e2268c9a848f0ecc02780230db618641048bb7038605d6b5b817504530ecc027820915b9070e35b8619098a070c114862913dd08a635b86190de6070488d86291415070e262861908e65bbc88d81c11399013e027862482eb56844da406d92f2260c843887109c5013e036802916a62b2c03683b300522d4c114804f02ea5c1422681c32d1e1b7c2f281f10d6e091c37d86531896112424f4247ad1e2524450824683872a64277968f097e1b7c1d98029033e17940f881c30df6194c8ed87ef174620b4224846912f1070e277968f097e1b7c4a38949210e228483a82630f4e2e8a0bac04f097e0d8411483b3005201b45a985e503e2)))) (q (q (ReplayFast.packedGroup 6 0x8be61d8c69184908a6c348ace83a71ad401198690761070e5348023038300245e34173821e3e5a0aec4931a5d010e218804282b3016c0f341238b8230ca011c023178d021623180ae8087123caca403da4265314128402390aa010c042802317a2021401e8855099a442ca6f815902ba29a456586ed17ea56dc427839f086a227c40988e726f22c24091926b176e06d42034023a9ca008a01ec03d2ade021201ec3b3007a118c0aec8552312056201ec08508a210bc1d9885516c62fd4266839f1f82442c5cf8acb04ea056418e8c3b0cea00f437c8f1282b3010c62040d39e120b446c9408580861bcc8558c4120de02140698bd0810b304c42a86f3215641bc4fc8b9f0922010c620918917ea12ec37683b3073e10c41f28acb045e1adc0ac8a6908c208a412195b724a2135c438832d0642213c23a80851a69056660983e51596010c620906f2aea2c2442a918917ea10c437990ab13f22e7c36986ed24462edc26b81d3109e30ec042886281a70f1401140858f7e1ee4c124043810a034c021802917a1010e04280432abe2f42069c08510aa1bcc8558bd10052463c61d827b00861bcc855808517a20d5425788552f4e2c242df8c3311de1b4c688883b17ea1ff426181c11a4220fc7db408580860214bd384d70c32034c0ac87890d6e010c1f2885514d2057458481b92b6e319c44f8b63210e113c1558cb508f6589a0acc49900860ecc42a94df2cbe5424a7a8b6304e62fd45cf8b0904ea0e7c78583231895034e1f28aca810b010c1f280d310aa1bcc855906f14d22b2c0428bf5100205ca069c0432f4e2c2437990ab10aa0f9436d8acb01a62fd41468b9f02e620046198c6f113e421c6099075097e05640da826316c60424927417390aa1bcc85584d704f616fc61986d318765fdc3f7883710761efc93c9161109e3484351825881a70f9456584990d6e1bcc855804309ae21546098d0d2a4605cc45588130d9e2284b84884f04ce09243ea87d70d462e7c069924510f230cc3df82591a4105ceb3c8c3a8087070c0b98043022e0f9442a8a6915962edc5e886b7125a5c4458441c38086045c5e8804307ca05765348bf51596021635b81c2808705cc42a84cd09e22f440b9885505363bcc2548bb7137e2c2426293ab173e537c5b183e5159611e422884cd09e21b6c13a8043297a3c346258449036a4e84009800b010a05743db4043a75621547798b9f29be2d8c1f28acb08f2114427886db084a108c40981b50866098461d88ab114213940b787fb184a1e5c0218fae853721540b989bf176e215426684f129be2f445b18b0905362fd20b9c17319a20f946098acb04531adc08b885514d241bc5db8bd113f212f4b9f85e68387196c20e4173982605cc5fa928116120f9456586b7176e12f46689185115622bc45688a111a221bc83b96c302de03141148c3b06fa070c837422990aa134c1148bb70db619542e996030b7e2f4461983eb089a0e9425789f909ee49e4245973f061905ce60983e51596124c5db92811612343484388fb066a2d8c35b88ab11425b0c062907702de334442a846d1876463c5e881732e7e27e4837446d9a1a22b443781c1176e59e4bfa8bd10b6a38c45cf973f1f7d10ce5759602853710cc14d4469a3522d42224c4c5104e08bc1308c6d2e250a6e262829a84d314aca5c806504d110f638c92ea883b06ec65743f18ba61afa1f5c7d30b6a17bc42643e587ca55ec83743e590aa536c66843a3887e12f48084209874608241eed86915950f1e85b85e2876329e48d28aa087470024534438f823e4dac02d815486c300541b04267851a135c2598311045220f441d808304ce1f049779559065100261be800920de03cc2224383839e08921bfc8410c950df62e18c2486c3116492f90dc86ab135c123922d146e460c3d687c124da023c8564353889a0df214ec2c505390d3e36683c6863b12644714291899e561a0acc4bf02b10a3e35d83528307123c0c14279863a553212fcc911101095638e90b284a72994533424781d609e2114c47d0d4d045e1d9811680470ecc01141cd82d60ec20d3c0e725c1067e24d869682230b14775409184762742004c009173d01562ec880a80132f1c08881a7033e0024048906f0452027c34080550da2116c0e6969e80ab141402a42298952094c114845b21a2091caa28254833f067c12f85c713fd097e0cf85cd141d067e088819f0dbe0a3c22d809d069e1adc0ab8155018a0424b7d889f1142421c4a4825f0df606d490d428f984a1e5c0d38009034a010c5b182751e2a46a4785912305d20bac7888f0d1b26150c1108f128087484ca628c75051e0a449e2803d0086002c38c8a5a869f04440d3825315950cfe89191a884e7484c9e2815684ab027418583030ede0b0c009800b00ce018c0ae814d0f1e51dcb7c4247813a12a4a3b8297001a002c01c93008453027c34094770a0a49043c8857a834f2e7c2e381a7141d088e4a2822c839b027c4a29790834f088c0e680090222203426681a711ca51f43e692cd034a30cc61d8b630f6209d43f98fe0834f002411181a717a1088e0e68c4a83a3018c1c741cdaf5204420d3cacb2c6e30ea0cbc7b11829064e0ea909e822316fc0888c32830712ecb85411198262e7c0cf814f141e04444fd847b1f7a0624b2980f1175a1b5404881832306) (q (ReplayFast.packedGroup 6 0x12ac2458b1100f203ac23c941688e703cc2d494432e3111c62b691ae88db080c20e446b8a9a108a227c6e90e161c0a150c4cf10460a82224c1f1047e58c2219c6e30372245a004c009164d10c6004936488470024699441d8012242a20dc00916d9101e004866887ff002433643f78012173a1f5c0090cdd0f960048bde87c300245fc43dd80122efa1e8c009166d0f160048b16871700245a2436580122f22085c439036e12fc1c5810b06c90ef6b4390988773119cbe985511d490ede034805b0ae906f67bf8f131eba06f475543b58af20ec42ba40b3835a02cc34443b18cfa516a1d1c1f31d6906363748709031a1c1a1bfc123141d0df6006800b048e04ca014c82100510d4e40e92f4869719dc373954083bb046c12b84d904721f940eb81dd0bc6317c1f48f570d5e1cf4a3987910f42130219ad39f06f50c96375929b19ca606a191c73d22a10c86a718d2c863b1b9448e430d89264c0ca3d429b89ae522a146c743189d09ee61c879684eb3cd47ce8e2284cf11dc9e542638d9633f2130c85d0e11096636391ec84a301947dd424f988200246238bd103ea2b2c62586e912c230ec3f996372fee215446f42498c465f2400242438d8e5eda0e2c0231882569c0e295a4846321043d5982484531b9463241cd839a304a087c10f1ccd08266f78df10ab2153482241d38012308a0dfc6ed06fd06a633c81c283331fd40e040479e6a3c7c76d8f3d24b2011c7a1418380463104086c1a90385008e01180e3aafe070a011c02317a1035e37588dc8047008c42a8229038503365e78c248047070ca6e81c30d9608240e186e92af2038c36581991896008c086818317d6281c5808431129e035c5ca80cd1855060e64e898510e6283c584894f01ae06fc0c181cd87222e7a0dfc5c117cd043624d86e3021a06fc5f5410d8dc608c424d8827046e174c35d8c9d12f2261444588730afa1abc0e69239141e5f1c0df8b7a8047070c0719579189606644fa8c07193a25e40868af101ae008a086d08717b204346a840e38386038c33f81d281c7304c1218a0f038653dc0718b0918762e7c25f87f30d760e44a4d40e38dd2066426794f70d96186411b84b10622038c452907b22ba004c2f186af22de5772121c1c32af2312a0e9c6e90b2906960048b60819b0e443d880cd08e224f20ccc199038655fc5d281c329ba070c30c81a5038606641218249038655fc0cc81d315cd0926abf8bc08487070cabf819913cd071623b8d58833318640cc81c3034b49ac0e284d927061b2c375823723f23524ac580bf0d5e556c23585e283332c240cc86cb034a082633f9206834b283c0d28829076620345db8c3b02161fcc4bb419980122c1c00481a5045e2b8426d849b1052209c1d98231048606640e0812f176a04341c582091a2610bc5f988ab09a609245ce830f2c961c5c1dc83b5076e206472d96731cb9092600481991d1617046184243801220a41d983bd101a07040048bb502160e2c748422f838653746094209871612f46a38d12834b06940fa8bb8834b07d45868209034a123c0e186e323c62154114c6cb2595082650981f5aaf2070a0e9c10b248d07060048a0c834b070425395110349070e0048c46834b53740d241c1982e55e40d7c009181d06960048c48832311dc1364139862212ac64a93808053078c32540238b822ffa004c023001207040144117895611341af8353074a4e8ca368a3e80132f4401181c3178e002408b819115961adc0fa98692c6a2c2409c8c408323002401181c318aa2b2c61d95b70cc2093a004cbc720de55ec00441398efe2e9a093c165035d002601181c320de074c62583e1034a002438a8c3a8013070c0e98c4b00460f840d2819100121bcc9048ab50272008c837822f07c208a421f86f10d6a08dc0f886f30bae452c2c282090ce637744ed812704861fbc1e885c713dd08be01183e1046e04e426c86f107fe41ba114d06f0012301c3358ccc8323069437880230386312c1f0849b0d6a074c83781f100121bcc1178c410db6196c90689471292252c4a8892f12f6226c439882f105a1eb43f78117087e0e8c27382292412204c61d86d5046e07c40c885450d5e17442ed862b036a106c07b85aa84532bd44f141a58386312c24d802307c20694124843f0451092635a802320de00243798c0715e22ad45ec97c12e2a22ac329866512f6168c5fe41a58046070c62583e10936045c21f86dd034a1ad4011906f03e248343888b050ca647ccaf288fd12f6168c61b41a58046254443981a48487175c19283f6845f002401186f30e2a470a104c2390dda452c1928c2904124452114c1f10766002455c420982de1fbc3ca41d383a6070c0f880090de6312c104843f00460ecc55b41d38386008c0e9420980460f8483780091562301cc348c0d18d2170c5fe41a58b3a2c2208bcc130013045c5e3906f001203b45e881c3178e41bc4728acb0012045c5e3802320de03cc18884a506961eb4bd786b7093256dc7778c4a80135ea40d28023178e41bc472800914d2312c11482091595069601181a48453008c1ee41d3959661a46204117af52070c0f8811717a2074c8378bc711ca2b2a0e9cc4b03a641bc104c0232c6e31042e1822e83a72f1c0e9802320de239410441d3838608a48378bc711ca074a114c1c3178e008c83788e50451) (ReplayFast.packedGroup 6 0x48048b384c90af20dbc612462589ae553a264c415042a0bd4bb6909503d25e9caf9436fa2ce1054299818f05ea0dba1aad60321ae24c218acbd118961fcc61d424780ca497ca7740ed848e135c916918306220d5407684ab062a01e4a38815480f361ac03c4469a4d601849c1440daf4e4492060c0c109150aee1a88387057646421a6c4d706990e666e297fd1ae50c0e92492d485db217400c423586021e5a0c7c6290c4a18ac6fb411d8126520206dc14521522e42042c30b2a760c0a027c68116cd006605784c909e611e400c804f08b65deca84813d04e61c2433c867f0d0608840c7815502ae518406d8797292e11a2027ca87009e1c243518219043e05b200cc4c909e611e4a71813d0d0e0214a89869100321b1c54395510a8a1a8c0f485a702da5aba00cc691027a132404282c50d0e13cc23d977b015e5424885956929c60d4409a8a69046a14cc05096390e1205540ab81e90cfa04743da880d020a15d400c803905ee1f346c485bf16ea4854345807d10ea04c464f8f2f1d420f0c784423594d21a4426484f3027a0214a8982c50d0e11ecbbd80af2a12442cab494e3026a136c34a811d0d2e055c0828019246600e411a82f7226a0ddc947866105da360440685ad081a0d440cf827d116e22ec46c923f07323b6c5b98d96881b364c2a08f1085db0bb4206423582ae1a5408e81050072538c9198a69026a44e48918bcf0f9a16fc3538ae911f2203411a46a79dbe3b6c76b95ff1dc91a5e26480af09e611ec09e80850d2a1a1c23c94e30126460c34b88f903d2545a34bc4c909e61c2423c80af0d1255b4952889c8d2b0dd417a81548d231324279813d010a544c34384792a12442c34894e3014258e40aa815703d2047401d8017020a05b43518a868d231324279813d010a544c343847929c61a4434a82cf0d8e2a1c00b95510d465aaa34ac691027a145c28a871d0e3223e4412889c8d2304f426480850d1f024c346c03b02ad1a2e77081f31d511a1e264910b2ef606b4330c6c52aad11a65e7846888474284567440d8b7e36042118ea6846b0bb4330413d8992070c09e885509e611ec33a80af082e0dd408e837708fa103420c961f2a12442cb2f86872ad2420441086e9150e2cf411a868b10aa1ba45438a690f9a555c139818d0d3a1b140b6880d18be138441585be8d1721543748a8714d21f3433595570d8a29fc7574235835a17e4a70413d8d0e070c264956929c619d484094dd10ba2084a7986e92cbe587c0578a87082e10643e68a69027a2b64335868b1e0e06e4544413da9e6217411a93c5027a09842b7818c8d171f340bc8f951e663d1c75a866b058e531478e4687a1022f42271c683088a027c27181548d0b5d7c78642418d92070a11ac68f297e09046ef82c704691a065ae87f3167119d644e81c28ce702bc338c85d038519be4f583af03cd19b6baf86668cd730cc58c87b116c919a6baf8f1526ce3c32332c4cf24dd197e2c88bdd26aa0fda305c65f0c15067e0bc819e8cc33ad4757882b1d61197ebc4803f211906865e881790341196e1018f4a840b081477e903703f237da102c2051df607ec6f1420583fa08146c54659858a2502120c2411fe50f8e3df83e28cab112ca9e46518f2249043cb464b9e0a38340f98ed28c87110c60946378f4a16aa315c6290a7e3802314c6250aaa14f46fc46258ab2155c3d74623903e109230acf871b4a4ef47b8460d8aca4d322f7c69d27b116762ce8b488bcf134c40f8a3d11251796255925a8b9f0fbc1d284648b9b489c03f85188227119408984668b9721ac9078a408b8f134c69343b9835a0ee22dfcee70b7e368a2e1c6012de116fe0f98eae8b5b16b478c87371e1d16b639d87391ec9168e221843b17b1168681985911c950ec61d891408b3b110c21c8b408b0f081477141f7a54607dc0f982011dc507de6cf81f71b0d10ce55884331819160660c97030af115fea2195e9014d15f6910933b2f7915462448fac814f54bc28a9097014d151634f93708a3f1a7c9ab44f7948a55ca240c6c70ff2550218ac31301be030c2c38da884671684b7541dd8dd21204188831515f6522a0afc1c302be07745fa843911e207c430c81e909b62b2c58496eb115a1c3c44d8263192205bc1198c3a83bb057c5078acb0d96533c5848b9f0afe312c37481dd10aa1c1a187c51f18490776b7588ab12f65e9449e8bd1030a30ca0d0cbd1033f05fc55f415f941e070c0cf81f10c322b2c61d815f24d661b43c993830236136437586cb1f7a48ba0cfc1c30bca08e40f8861929c61bac0cf84d12fe24a6c0eb87e50bc655e456586cb034207743578bd1167a041c42a90cd1895067e32b8bf5174e1baca718acb176e136436594cf0db251145cf8c4b022a0c3c35d819f17a10d6e06b983d012e0d6a12ec6e90b01010e12e804289e31b24c0b44ef895a52ec1319383301649aa0cad8350dd61b2c1df81950eae6022042d77b0109139e8bc92c511391396375881083bb134494d86eb04da56bca71825903ba1a22271c14b04450d7637288b2808706dc021869506b9133669f84bd8e325452259d19515f912a654b94e71579126e24d8a68893f19c40e1449b9956314c0f98cbe8933000cbe7848908fa023c3d6834724c912467a88da303fe3aba1e6d82b03850c6e1e6831b002d11d6143887e80f3))) (q (ReplayFast.packedGroup 6 0xfac87584fe8e2304c44ab93c2825b04bc09680612e511c3e13b83fd10291c2600585188e0b14f47b546fb9ebe042c7bc46f9a69a5ff40aa46f79ea636940fc8ee88deb382c29f905c8de722ac8438d0111f648ea376cd991e9a07ec76e42f585ea0bdc1f246e59aca4b1c2d5408199064dfc52e910080ef020403b8f9e8dbf21644fc43e39ade0f8a36ec7732dc51b6e25088ec8d873c84a6b92168cc71d048d0465f8fde4234027465d8e12070a319d76919e5172611e823b302115062a081230386088410d85ef0b761722311c6e9038515062a081230f2d15062a0812304424d3429a45418246070c10a82210b7914d62a08f6d1ef214d47af454f8a96137c7ae45418c4615042a78f5a8c473dac29b8f5c8247027c507822103861ba4aa081228b9300d42e485148b97172c29d84f72091172e82b810b2081172636295208b7b1b9c2f78bd3098516ee36392068aff2d1c2acc389141d14ce7ff901b058e3f4203ec53300f9101e299840687ff14cc1ff43f78a660fda27ec53309f9140e299850289ff14cc27f45018a6614021f5c53307d5148629985208aa7154c612454f8a9e309203ac0751849155e2e48c248aab16f4612454d8a9a30922a5c54b184915262ab8c248a8f197461245438a8e30922a0c543184914fe2a08c248a7b14fc612453b8a7a309229cc53b184914de29c8c248a6b14dc61244f78a6a3092278c5591849137e2aa8c24899344bc26444c38cf213da238c4d30c450d6e257857e864b11641ad41a383460c92014c6ed00510df61be966888d7152c32f443f804211aa0cac1f122a906260c48194866703ac199441b82964b5a146c76f0519101609a818286c3004c1b042558e460952201c2412d190f163a08470873b13c40e1438784825b721b7c0eb217d0d76267927682ef10fc21c8b2e82e321ac2e58a248217152461240098012106c1c383c4818f318c34381aa8103198c6124043982610e40638bb70db6304c0fa8c4b0dba21540638bb702162b2c413804317a207c40408171114205da040cbb703861ba460983f3010211942dd919116c505de455918482e3312c36181c32d8603140ee90ba818f07d4625810b15961b0c60988270dba21540218bd103861ba424a8439036e130c1a884d70536204c3729187123a5c4c45588ad210e30ec0b7817702e222844bd88eb10de23ecb618403080a137c062839d018e277485640c798261b0cb6181c30d8a12545cf97ab071a031c41893450fde42343808c410ca60dba085cc1303ea312c41386dd10aa010c5e881c30dd2125421c81b7098608fc11b86cb095a042c5db84d70536204c3729187115a421c47588fb0806137c1ce92390916073418b8a0f02be061462087050c661b5a085c4390386042c50794cf0db5010e021835d176d1b7624a86e512191b6e9118b9e86bb070c14d881306b91b6642c81c2849309248134357865a1cd41ab839711ae23544b1813116691b5e3d486ae85cb0b94772407380e630922e2c5c518491b4e6b7881b2332567c2c281e280d7070c3a7804100d61dec29885cd8e161732368c77b00d61b9c29841edb01607b21c4c39307122ea2367c093010e005a366c38717611b2602d93df2552079a35fc22d03da29a235dcc8f038505368878589017e053235bd4f303851ad6bb18c248d67003c00980aa8d4f54e48c181528d4702fc0a94697ab5a14b2328c65104111a562b9973118491a4e3bd876f01991a46330908e8d0f005400981328447088c0ab457b8386217c3844209841215ec6124681984a1e5c1044661987605ec565464d95de06e4605462f8c862d8a316cbd1087e304a315c145186518a62c78c328b473d2c2db8e688b3b39945db45798e8e46c2264d20125d60dd2247c0710349110e238851b01e2055a21dce41087638e41968e5088770cac1978fd887c34f341a443a187c2168c1d08a5087c31674517407780ee30921eec597257d0f460348fba873f16842c78e46819b15d4066438b900630921b7c62f0d2618b2021c39f097e10fc247804286a742d46eb42ef8bee331212fc8c908ba3662129c6e910ba2a1a114c1f714d1079621d8bba83a7074c221844107b9074e1c5843f07a1057625f815c837b397c2db8efa8333533c0c140c3a92e030a0c7c5172e6a145208cc36f082a019c37681d3031e0d4ca068118831f1bb40339125122605a40f241198452105403384d703a61324919911d03ca0054916818f02aa04640cc80fd191e481c6aa86c714d21f344ea92ac82330054256825f2dae04620c7c4d70452074c20a80670992079491681690476005488e911f24660dbc376835305820bbc1629167292e0d9c8b58b11163e19141eb818f0af20f840ab81052a82590494a82530379132620a836f22ce4e0ca4b8d250c8a0f960c7857918490f8626b848b215a12bc25681c32a821f345348103255a35544ea42298452098613081c28453074c20a846083a70dbc3769167082a019c14c81b5085e085426483530582116c22c81d30c8a45aca4b822886cb27a44f889f7134225a44f2422982aa1fd4507419982aa06620e9c18f0af208a442a870903a508a6aba83652ae6489c64786cb14e62ff4857822886cb0f941f095bf06c9132637682990c9a0b0c886891308b61164acd8775303a063c2f783e106ca2154adf83e486df) (q (ReplayFast.packedGroup 6 0x46ca5d847704e2606a33cc2d904de4d4c57984e88bfb0f340ca41a3a2ae17f40d145a78b52169c2c18ae5233e1ed406646638cc6016c59194272485198e375935304da016423b943e835f0f340d7465b8ed2184e3cb82f90f1d167e2cf8bca8c1f007c16e807c8aaf155c61946098eca1f6c38745f58d8a070a2eac3311ad5173e38c8b0e8aab21649c5441baaae070a17cc78d05f2155461942f98f1a0be41d6c5c5141d0d5e6cd853f1eb50c4e0dd820a85f31d0439e85a90b161d0c3c68719026a5c8cb8c8313161e0be47ad853f1b3616dc20d8e6a85f30b1421f84f71b3a3c4479c82f908363c941ab8e6c86271cf43a0878d0e322c3c7b084f71edd0a260d083151da9078607684ab13ba055c0a98fc700b20c4c0f08a830265078625589dd1f8e0c4c0ab815300b2134c37483490b9e0eb40f08289006a024c04a89ad0505173e25589dd1f8e0c4c0ab815300b203b409945cb8d06612c2b944438ae60f943a084428b5b119cb2a45a18b7216d47364011a542182438c8385002214b22bfc5cf08cd143e287854f9b36152c6d0450f89e2143a2a3cd850a7a360a29cc5390a9a152c6f3449d893a366229ccde109e240c224ec54d1e9101de5bf8b47180a2abc317849d00ed14be70284f10a9a14fc8329047251a4152287c54d1ebd14363658114886b10d4701450b9dfa14fc6c644b79d52196c7b544358a7e414a1f4c3e909ee14fc6fa43e99bfe153482143278a4a45b411283270795030606086ae87c3183414143df88960fb21c8c3910dd65504268872b29ee09b434481d7069d0ef66a1986d02090e7e2d08593073d0e4637584d1253609b40eb83e8870b1c6c2878588832f2dfc0cb8c3286c31574a1d818f0a5d0c96278906685eb0bd4825854d1c0d0bd608585491be90bc67b484f71eed0abe7b4854b1f190a7ea3097eb02ad07b60a581ec8537153c37d42798d361a7413c428385063d7c27b8f6c8507152c29e8f5a84f73d3c7a48cc31c4509e68f7864684eb1a1c8f2420b8a8e01cc10542698b0a238212bc723293a495210bc25710ce0a220f2d2a702a9067611d9642830311dc95741718b6a16dc74a41439e76187c79c4141829210fa092c3e10b5103f60b880fd167610d459840fda41e079204dc7970a69025e16f866a8047008c02ac6830385008e0e18055298604d433c802300aa001c110885d012d008e0118c40810b0bdc17e8b6a80ab022c02a809b08b203f40928b6f0502277c51a808481fb070c33c80fd0282022c04d8459080a19fc02a8135028621646aa87f5077a542c05b91ff06c253f4b414143a9160a6cbde847f16de1da484c8cac8283353c86c40fd8116026c22c805513be073204dc08b00aa026c07e812588a60aacae0827b0ed61da4ac440fd838619e462084050cfe001c5e88c3b17ea2b2cb3c8b08812f1ba409a8d550fea1c1c363896a81172d8c1c98c1280ab022c04b815b00aa12ac09a84d719f1025e0e1867f0116001c09a8097101a03f40a090c31ced03f6027839314a5025e04580550386022c2ea815a8117070c092809b026a022c24c8d57080a19e433f80970442085c10e8ad309ae55e407e837505e2050c40681810d5202ec4db801681fb0c5c18880fc8303135c374880d1f4e0a6c37f86af2332178c916932682870fb418a81411ced049633c867f012e022c00381352256126409590f523ce46dc18b86e92af2049485d81430d5e178c38e89710a3216ac3154143aaf21b1cbf587cd0c55049640683152379035e22c854080a30f7c0d84007800e014404dcaf51825015609a8c990afd014600386b7176e0e145cf400783861354ad280510622132406b80070506025c162983d024a1bac136892b29ee08e40c0868312ce026c1928c73117209a40a18055101a0c547b98e2f009a602c01d8eb10b5a3d9412d8f7e80ab1a0c362819d0a16183c02a861284d331046ce8d9f0c3e0014ac691fd0b12369c3f386c50629060626a95a500a20c4426480d7000e0a0c04b86eb29ee06046a790d9010a0c1c94282f48303014426a88b92b4a0c4426480d7000e0a0c04b86eb04da60f4a7b8d25292e6134b308307250a08443cc86630c260c542e54051800e014442e94de80a3035c00380970dd6101409a805112ce14e2028c26912561354ad2828901ae1bac0c0805084d31354ad280d7307a53dc11c82af06e20d9c0838d252276209414f87e90916216425b4051812e0c1c028966118ea4a1429a418189aa1bac13695a501ae60f4a7b823928e61e3c38e8d4f0e7e0a6c692829f10b20dac0c0400781ae003cc1e812509aa569449586eb0512001c341981104d25094286857284d309a4a7b84d52b4a001c341983d024a035c007981112560a242bb803b007e08b422f81390399001e134800702b7225458d8391168d001e3cb892b09aa569413494f7051260f413c81250dd609b406b8405062222e40038139289200ec06640078f2e04d4620845f0e72194c33f80070e6e5b2413a85d3009e2ce42fa815b15011ce629a803f12dd09a606b800f307a04943758405026a09a44b3981129e614e60818d5484d31354ad286eb04d21e5c29c90d30a824a141f24539912a2d8a13acd9900de09d47a5803b0a723d220c0c18125651cde602839316b51cc629d85491ba5101e4878937080d1c5e97c852089ff) (ReplayFast.packedGroup 6 0x47943e64457a152275a193c445016e055205cc2110dce087c2f786490a4a497c0c5819b08ae1e3412086a109861efc10d81bf10860f2c19391e5017a02e40aa8d5513c2275481685b91d19042e0858f5d09ee3daa3efc6230e090f8e3768b0e83870f8c0e145558aaa070a1b0c36103850e461c881c28fbb43fc0e141e183c2070a07ac0f50385143628681c28b97172c0e140f781ee070a040c08103851f6e7d881c284bb09740e1465f8cbe070a096c12d03851b7e36f81c28b7716ec0e146d18da2070a1a5c34b03851b2636481c28b7b16f40e147d9a6fe070a2c6c58d0385094e12981c2831f063c0e1460b8c16070a176c2ed0385138e27181c2803300640e144c38986070a1d8c3b1038515f62be81c28faf55440e145958b2a070a240c481038517362e681c28fab58e40e145458a8a070a0eec1dd038517be2f781c2889f113c0e1451f8a3e070a272c4e503851f4ea8181c289cf139c0e144ef89de070a131c26303850ed61da81c286430c840e1425984b2070a121c24303851f4667681c28f8b259c0e147c3917e070a3e0d7bd0385156e2ad81c28c9f193c0e143c18782070a3dfd541038501fe03f81c28f73522c0e147b7aa02070a3dad83503851ece99981c28f6360540e147afafa2070a3d4d83f03851e9e54381c28f4360f40e1479da6da070a3cdd72903851e6664281c28f2b2ebc0e14793a302070a3c6d57303851e2e64081c28f1343c40e1478791f2070a3c2d20703851e0ea7581c28eff533c0e14761a486070a3aad33903851d4691381c28e9b498c0e1470b8e16070a137c26f03851ce68f681c28e6f20440e14715a2f2070a387d10103851b9e37381c28dfb1bf40e1467f8cfe070a33ec67d038519de33b81c28dd71bac0e147078e0e070a381c70303851c0638081c28dff1bfc0e146cb8d96070a363c6c703851c160e187052a82027c3878f6b12c20a7c27b8f5c8e1f070c3829541013e070c4b0829f021714ec0858f5a8e0b4ef40e19541013e258414f829a8df7089c112809d0a811bc629d84df1ed91bb60fa8cfa829b1e840a646e98c1a094612881548c4b18940e146d783861ba473c91750b8d18de0e187750d8e58b431b87248d8b070c37486c48dab04d47858f371b2e439478f46c589ae06921fcc3f92a5d16ae0e192270d8e01fc88085ab093a54ba361cdd31b7e1a7602b876705511a6e0e186c70ed22a1483887d88c57315c1bc45ff8386055c2b7856d090105860e1803730160584364922700fe1b2c8c645f983863d840b785f91ef617bc2f68fb1187517e60e18f61005605bc79f8f850e5a152c0f886770bf216fc6d180cd204a4bfc79545f98e5a152c2b28f6f0b6e39cc0a582d9141e0b142ff8cc6884716a431543f588462f42093c6af0bf2049a0cac19507e91a66a8e81c2831b06340e1457780be3eea1c5c57707151a364c681c28d074804066467b99f64e3a33cc15701e63572331cfaf2c26502a31fcdb905a23ea22fed74b060d16b63b68b0e8b4f08246418dae8b0f1cc46ea853f203d155e2da85b7202e4eb47434537860e44341f2450b9fca0b2c6e844e9893a0a0a258d6bd093b00d4346448f8e0a3de21a2c2d90689110ea6e81c2885301bc37681f90b0d0f8e05f80b722010efe07887d111c10e063a38f8a865f19ec31f425f8aae283a0e9c15b141d072e92b83e2838b448c214852c83831e5c17c90d881fb06943cb82f909ae436407e884a835f599417c8304834b1a6417c879683470cbc6b441999dc23b9429b8ede83230814285853f01b237920c4c15701d2055411283bf00ca110a0bbc065019903f63b494a681ef1b1433e86030bee18044d940ef87da342c35f40c181821b5a072c6f10d5d00260e1800901ea060c00480f520f61b541e680f7127252ec46484e901ca60e4232838101dd03de00480f50cc61bac36a83cd08ee11ec13784b5095a511413680fd01ee1f7445f962b03b20e542cc845d099203341d087972c1a263418a8f5481fb12b4004935d08ee1bac1368161034612d4137847b01ea198c83d86d5079a169cad7834b08ba0e8424e40f581e227ec38a81cb1f7a055c23b87d10062606a004c0090386066437586cb038a062492184e901d2037492681908013070c277800881df0e8479a400994d20f34004808b01de11740ca8f3481df29a400480ef026a198c1e6808b09a224ccc01869a81df0f34004868314d2074c077845d034a01c46cc82d9270503be53483cd03a6002409a868301de03d42478d9881eb0b64ad1942681df0f342334009801229a41e684670bfa3cd2004c68301fa00240e089c7018a0f3416e82e701de03d42d640ef85ce0b7445f845d0f165854786400981fa01bc34183cd01de03a490980090d9622fc22e817701d222fcbd386c301ba1b2c37580ef14d211dc25a824b2346234c887866b092105de3c984e880135e9c00440fd8d0629a412f80ef2f4e03f4004c009035d03f6077921301d25e9c1e686cb117e19e422e8d990d8605dc07e425f94d20f340e086630d3a12c4499825f137603f234ec1c10cc60f341c089870f9a27546d146838d3a1a0c452827121c229a41e687cd13aa119c0ca8f508d3b1a0c45282710cc6438453483cd01161a6e3e68d971e7e01c43354683879a29a40e982710382022cc0042718386490c36586eb3012))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc08481350cb6184c3cb876f058a064417e833301aa0d441118731040a00042a4853b1b6622346fd42238216055c14d831b07ca1e5c16286130ede196c297815702160a6c18d9297026a161c21a832f065a223400082228667042c0ab829b06360f943cb82c50c261dbc32d87030dce4a5c09a8d89040a14bc2c3843504460cb4197cdb50a7e3f52111c99f0b6a4002102c1350e62152429d83991bfa36ccbed8dfa8323042c0ab829b0636088c53481ed040a14ec0c8429b8bea1b1ca30410b853616b4085431b8e061b9c37c42f786f21672171c23708fa1224ae983472df10b2632e818d8cfe19f43c3818c858f01bc278864a824f181402a944b101a06b41dd82412aaa08dc37e95b50b12049a064c0c906c10b067c2853d1edd0aee2ed8688850b1b243ab81588063324c4c7803103af13440eb8848845708ac7b2424da03614f480c42319e9e152c7a4422b8a963e22114c6f90505086e46088c3227a23640d983971e6d02c612f821b029e02c41414227a21e1a8cacc421b87c6097a108c5f50f0906be35494c7078d064e37d8228829f127495f40b18dda184a023c09b0a3a06a437386c70f8a011c2eb8dc12a0e064c3d940478352011c0a7809b0a3a02c20c9c6e71346190405a409b80a2026c0518751029f5fac363878c81a7053c5cf40b1835214d204dc0510352028c14d81a9008f17bc02340518162014404d854b0352147c00387d90a82034c3148f5081a706a43be851f000e1f642a0861903e2034c7bd858f2ece2d62069c3ff1236257cb0b82e90c523cfa04dc051016215040d4861903e2026c7a48f5d07fe246c4af961705d23cda028c0b100a23d7c0d485ef0dce034c9de81930c8d034e9de81a90dce1c0c12085ef01621d442a086470c9240bc7e791213066083c7fe904107da0b24027405183521b9c38182410162001c2f787510c3207c404d80d30ace191cc198f6b1ede01447b941938e864ada069c0070352147c3ec8c330b1e3e1204dc1a90162026c9de829a81631d4401a80b10e9e1732058c6e703521c140678f1101621b9c0d48705019e15047a540b1878a1b9c0d48705019e3db40c983c50dce06a438280cf006a150430c81f10e5e0b8c0d7924b2866089c1ff85ef123602c44af80d30eb64f0a0d7c6e703521c1406781ae83271b9c0d48705019e064c76481af841e17bc7d941938dce06a438280cf078a414417180350a8205bc8cb924b227a2564b0b40d3a0063aec7d19197227e0ffa067c03500be158405440c38dce1a7cacf88410e010146108973a805b035c0c985670a4a1db49f48751000e04340d4878d0cba1a840168fa1051a1d0c322879108b241cc1428281133a4a4c23a87ab06362114028402d8dce06a42d881930f7e147c06b85250eda4fa4003810d005a443416084d708b20cbc27180cf133a191483f8103062e030caa3402d8326035c2b3855f0eda06bc162879122be1c9c01640b99b363c8c1658f0e805b1b9c0d487bf0cba001c30c81f11e423e9427080b929de034c785850b005a17ac203850281a70b1406981d2835f064c06b85670abe1db4599878d04821b9c0d487bf0cba001c0f8879122be06bc3358a35017253ba0d7cda31ec23cac7bd81af1f21084687583fe835f012ca4240d3839e066c0d780d2839f1b5479b858f1e7d06c61fb935526e906be16e82c7065a5f746e1419b8c7e0b741638dca81b70d2406d419381ae048e3b6861281ff05cc7448e93086235d206bc751000e06a437385ef0f1a191c12086c73066035c1e2945b0196127401d8a631aaa115a06bc1a901fe048cac982f901ae15cc34041238dce06a42f786470cba4fa40038231008e60442b940ff83521b9c0cd85ef0c92083c34a80cb8e82173205ac6c7047a431a023c6e70c2607047cd400783521e3432e82410d8e032c0038cfb0c26011c05c8122808f06a432e878d04821b1c00382110ea2032c0d88cfb0c2615cc39e8651032602d43e683230bde147c086822b008e07240d486e730160dbc01b824d068203fc0d796db2b664432023c1570315001e3c68751019606c40b781a90cba17bc3d686e7041200c4382821b041e130c32492830eee017c12b81cf213626c44e185fb065e001c4fa89c713de0aec4f14007800e011a12bc1a904c1073e0d4865d10aa1e3436382410d62073c14d832f0b82300461a8aff16b212fc1c9952a844b12fc45841cf8dce06a410487050cba21543c68241021a269cb768a128197032c0d4865d0ea21e3436380b48197073c0d4878d0d8e1d441c086e70e0a1eb4086865d10aa1b1c12087510c662b046158c3f0196281a108ccfb271e028c30941cf835208940e782110ea21e348a3849d2cd21d446a2821f9ace283a108c1a9045a10bc112811903aa073c0e485ef0dce270432e88550f1a1b1c12086b10ea20434104873d06461d8c3e68cfb0f221f1c3c7902308b6116417e87230c8a0d34aa38477097233c40629539025e1fd409783650c663ed47328a9c82471e3412086e703521efc09187cc836300fc8a341238352048c10884c3196221043c68751021a19c473c926b102e210c22f81b1066600dc0c541b188be1a840d8914704121cf426082f7069a095c343834302aa062e6aa8a0e81730844373821f0bde1924292878d04821a8426187bf0336062c42180b90796) (ReplayFast.packedGroup 6 0x180c2fb86010cfe19f44749765252a03cc1f6808f032a32cc68e8d3919ea0d941e1832d16e10e3e28883430bee19fc33e95e305da4a5405a88e102ae0e3c055436589b619fc233849f0cfa1e5c1e0849d0df20d9427b854b20710f0633f849f0cfa0f0405586f900b2168a1e0c2c90dfa19f429c81570bee336494a43bb9e9213dc7a540db8b52036a1ccc49d0a310d96818853d205d087633f8055093a425c14f9443035208747de83ed049d0d863fb8b0884e7153427b8d9c84971b2c383423f81820554a0e80c1096208fc27b8356847f12c41ab854d1b3905fe2299570818309f401e80a117a203042208b62818319f432980550cee00f4050827d02be1e2c18a880d0ad60224060823f08c6092c619817f0efe06b40d0827282ff30cc2638315101a2f445c9817f0ce2442c0d682738b1e3b1a125c13d098e1b1c2d493ed0fb241c477f96af0f4e1b9435683ab09d508fe09a90350512163c7e68c3327da09ca0afc467032a057c116cc3b00121124565415f9876304c5e8817f16123b0c620412785ba007a01ec05514d2030433b867d02ae05540af822d047e06b401b824b275e1b2c620877f01e200f402a867d035a002409383c1062a19ac25981b91df20b74778423f845a057c02a8a69018219dc33e8135072606845b18361087e08fa1b0ca6905ba07d44068399062a57e478c423f826a3afc2ae85692bf23ce47608ca71e1508b602a8a69018219dc33e823f02be05540ab805514d2030433b867d035a00dc12593af18821dfc0788009024e0f0418a84b3037236420afc15702be0304116805514d219dc33e823f872606846be422d80aa29a406086770cfa08fc08e836506c208b42b4958303ea1dfc1cc422d80aa19f433b823f023a0d941b08a6901820e4c1dd822d01990eee02a8a69018219f42ae81f507330684406831502823b1a1b2c15502ae06b43bf80f12b060a5c21e83b486c3015453480c10cee19f41b2423f80aa29a406086770cfa08fc1b0836587260684751436182be055a11fc361058a055c1b2815f80aa19f40d680f10efe19dc620823f049629a4060813502be049c1e08443032d0d9602a8a69018219f41b281f50cfa04d44068f19087e007c763804d0aba3b321c9c135047e31043ce95770efe3ef40af819686cb2f440d0817f2aee1dfc7de8b9286c319f40fa8314803f007cb9c88b50c1d0bbe05c8d930513163c0d8422d876a549c63a407b826a158c03d40c18cfa015411681ad0d96030413bc6230e0d030611680550cfa264c0d6827702ae4aac0b18165049603c43658ce30dfa19c4144846109a60302144c67104fa18b47a8422d84fa09dc0ab8289045a19f40fa880d04ee338c33b805502aa12442df80b708ce1184b3580610816005c20887c30cde05a43dc86ff0dfa1abc42987a51f762cf42609295019908b613b86770cfa0154338822d0b7e00640f2428981d219f40fa880d051109f602a8a6884ef07d433e856f0ad609f42b2880d062a09da13ec14b101a0c5409a906b209e11ac72b4277a0c216dc74d422d8f1620343d783cd0511061e1658f0a80f73dbc0c3816f00f608b424882fd0cf108b6008867914d20bf402a822c831f357464185a880f701ec2c5818f002229a40d9c0550b75063e43b90fd0022063c2b48f6126ea3c5a03dc04d003a05bc008807d04ee01ea0c3cf6f009a00740b78011030e29a40d9807d04ef3cfc2df849105a2459c79541b3802229a40c785690cee05bc43b8875227a04c40ab81551e7e3d842df849122ce16d47958f8f05a2327c59e927506a20fcc95386eb04ca234c36586ff077a0c7cb1781b3303211841408f16831f05bc95641878022015422285730e8200ec2274011802214fc6d1401180223dba09fc03b26e65af41779294804b1bf42588157093a17dc94a9372804700440118dfb0a7a3822011c4f10a7e416a00dca690046283a008c0110246368c2a98f8480230044012818722463d840c7900700360b44814401ba246401c671836106de5d049108f031f260ff413b88c1118a44f444b813f0c321b9c318849f253e4a54a218ecf1ca63f74646801b0e4e1c6413e852d0766264a09fc36124423e4c89190072e823c0c13b88c7247e0d94bfe86031d323b3c09f8b7286c31524831418f9ec25c1c89a800b0ea25af2008cce31ec2186c3738011031e0034005852d2d2a1c6428986070c15061e0128df31c121db49148d7b197a0e4a012c4f11be6009426f8e02804b0e6431d8025287616fc1b040258732127ca218db90e5e18ec6c786391f2618c437386190efa338c94a8d6d224600946e5818704ee230489e827d0766182470892670d2d0e66bfe8d7b26760e4e2dc8e0e802300448b843658a560d94294436f835219fc3c9852b06cb1c64384436194d219fc0d485e8868f15acbf540c980be00d406441018bea08dc5aa92bd252a04021a1c6fd05910d0632d81c10f8108a60d482288447188c3d3410ba0be13c46ff40018002088c9a6810b0de20004111934d0216123a094c12925921182199c49509262b22197c3ab08e10c6e2338a3d08c9042e08580010b7631e2111c00102161b9c3a887bf2fd500060008154840b0c1c5af8c0b2d2e2eca0c8c1910a9214ec6ff41919c0e14fc82c41098476176c94a40018216055c14d87030dce0c6c1f28739252e)) (q (ReplayFast.packedGroup 6 0x91a016c0550d75001e02a821100aa034437d87df0002062422280070b76040a003c00700aa1f7c00080d10df6111401b815501e6612c5e2400780aa000422280d10df600dc3ef8189064e19740aa83b504ae55d41a58007098600fc0168105104221040328133010a117a068c0550fbe00041938155076a111412b980b0232018406883830f1a0d2c00381d50392043401689a30d620904a9c845f093a047440682c501c6294c0cb8e111fc241a4827900b1daa012c39d825a81c7203402a865d10aa0ed42178001088a031407189a90fee0fd2071c0550cba21541da842f0002111406280e30fee12a47c840e380aa2c042599069209e17b476a40d180aa06a406886bb090d034602a87df02aa0004222821d01a20e1c6a285ca81a301541da821d089a038c0d48001088a1f7c0aa980b0f0a1b1c135867b25820344a778bc50e86474a10ec1a900aa1f7c0aa8061076a0004193825708be071c00b849d0b9506a602a8001088a1f7c0aa85bb309635c204fc47908fe1ec202ac1a900aa1e5c17c821d0cfe027c1cc836e8353015410e825e83074804b64409d845206cc04e8257030608a4051926b035221545b18c13141e30cc5848225159508a6114851d01364d32114c21d0b7a08a40e0847c845308742de82218492310210ec09d013f01541d6409d8fbe088404f809d0f2e08741144347819631020d4c27708a206a432e86c70bea01541a383e088a311440d4c1a901361f4c28e8eb288a31974051860d08a20d0414144518cfe088c1a3425784ae19ca1f0c36f0f2e0f821b7c2730246143a12fc36f0489095e12f845104ae139a12fc25305da098402a825e890f116c39f83c1101111f69a686b488eb12743ab445b8e3a56e222cc74d0ce9108685881d2878317d433f8784876b138c00043b18bba176434442bb8bbe0aea184c56f0f7d0ad69d6815485671a2400042819fea403c1688de284c70304344406d856a1c4c98d403b8076015433f83c0807700ec33b849f2d8a01b201dc101050200ec0f492730ad21a24039860107bd04066a2867d252d01b633b849f020100ee14081e900765a6c039403b850200ec344806d0e96141c131980b02a9098e0f482630bca0a1e08296f922a50a0601d82390dd6055405b806130161d5c2868169252a04142e194ee80db07a48409231036a19f4143851b01e603c414086fd03ca01b411d816925290a0632987dd14d22b2c61d862f17065cba033c1f103d20a0433e80730686112c1848c7700ce0acc21080cd03ce5a9c1d881090d710a060ab81f10d1248c414080cd076a0a1c0798292850307c40f483a5246201a469d850d23ee005422c810503ea0a0419b807908225a94b43853088b303cc14992010587112c1844287820219dc06082870076146c3858599058607a4225830905560792161c6eb0722055413288d2850f1c641438d09060e112c03381e92f4e0b0a080c6890c760334080946088631b2c078807f0861115e5c18f9e88a71e543dc84652db511262cb851a8887388c7a7846b1e9111061c091471a8a34aa21ec677240110d673f91471a7d09ae22280550fbe0c9c3da826b07ff1274ad540cb87fe001201fc3e50ae600fc0654103820600dc193810488632eac975436f80aa06a41b797070a1d102e2e08a0e86cb417c2a59042848b0d9429f84f11ed905ee2e9817b048a1af42f944079bea13c482643ffa9063b6a1fec8f1127d09b637597b283af13440eb826c87df178c94a43c39dc214f4772429b899607a213fd50b02ad0866376879084274dd4876827e83c71b9c33b87008317018c09540a78a8e029c29f8eca816301cc34440a789e2151a027c0a70c46134c027863b25b61b74429404f814e188c1e180b1263201cc02786350316078c05a8514831700ec0c5404f878602c498c807328861a2410c8213009e189c0c5404f83ea0fb490b804f0dea3dcc2a18da6814f02c405383c32632062a0c6c9ed2705029e1e180b100e60a6c01d94610c4e166428c871d23aa0fbc0c680732632510c11c848708fa574c0f480a72f1a019c10c8db1009e339a1f7c073288606a492e848708fa5744ae980a707de019c23186590cbe339a1e1c0b1263201cc0ab83c18076146438e91d528c2055403095d3031b188c94a41018b321b9c0aa80610b3d02c6ba0828280eb01ccbf6846480e701cc0588a0e80e719f43cb867f0cfa02c4056810100e601d42a741018cfe29a203ac67d0162097c058867f0cfa0404507807300ea28ba080c0b10cfa1e5c33f80ad1b42063437e80b10cfa19fc0568a0f0bee180c05a85110202127c33e8c53078214f46b397fd1b390f062fb85f50d5e36ec9b143659b4214f46ce43578c461aba085c10b06ae14fc70643578a7a042a058c67d07820f0c058834302a60d946dd835687c73c8c27b8f24878f3ce427b8f3686cb0f0c0a9867f016203cc164847d0d5a023c04087ad0b4a5bd430083650ce215fa1e1c0b10cfe0f0c11d86ad011e04dc3d696f5069e018424d43c3816219f41e0867f0f2e0f0c27488e887870d0c0a58dbb01990f0633e838f893e1be2058c49f0cfa1be405842e382aa054c02f9162816319f43cb82830cfa02c433f849d11d245042fa83430bee145c38d82e329261aba1abc797050509ce1398356849b093427b854b20410d961a1838f0a22) (q (ReplayFast.packedGroup 6 0x154003802b007e1ce401685710d2a1d0c2e480ab27ca011c8d68378805b015401f802b00360b1402095f9190612ac04c81a7005a0f9404685c921c6020c023c00704ae011a016c01b04ae0154003802b0e9e01041628c83007e141401681112bf2035c620876b0ed2188ca398625090615641338db725fa1122016c03f0a0a00ac16295f90e9e1b1c02a800704ae006c2cc809d0ab200b41f280ff0906188c06b86af18824adc2f181691b6d03fe02a801b058a00ac3a7800704ae02742ac802d07ca03be3119424813b00ac1628c83066e1d3c04c84d71a420dea04cc03f00560b1464195f90d8e015439c8007003646dc0978117062202640e884d700aa0b1473183768133001c1628257005a01460458a0e808f1564016403f805600fc1e09442807f006c015800700aa0b143cb838b0066027401f924a80570b140158797000e011c01580ef2e8e47d4162805d277202ac04c876f239e133c01f802d00a20c443de81a7140a0dec662911681df011c015800700aa095c36382c5005a156402883110f2e17242b68739015606041ba847f010502ae0e1908a808f006c023802b00aa1a543a0800704ae0b1495b8e63015618942ac40ab80aa1a543a082c5185e1e4473186c70e72001c0f88fa51e4202ac09780fe8157001c02a825706f246dc055845f01ae31046db837303dd02ae1bc84cf06ee121418b90c1132101460038257058a0bea023c02b058a1e5a015c05500360f94015800700aa1b1c023809d0e725494333975d005900ae00d802b013a001c016805101560b6c0778e3a8157001c0778e4880a3001c17482df141e051c71a402b80aa0f9200dc103003615742dd401b858a040c02880ab00561c3c0ad801b0a3d05fe2e3846480371dec2b281570035056e0818051058a02ac015815b0902159433b92eb02a2006a0adc34b2401050e1628533141e056c78580f9859a3f92055c76d0abe4e3c2d44051815600ac081817f00a219dc0c14051820600ac055817f0d8e08246b1859900a20384092818280a3040c055802b00a2050c0bf80f903130b140e98dae82ff15943df86d12351050e05580510206050c2b085650af61efc1a584cd1dfd050e08180ab0056050c33886772402006c07081550f52006465c4143815600ac3df86d11e5102ae081876d058a02ac3c840f98da21efa055c5630abe1cf40a14051820602ac028876d0f7a158c0a1405181e600ac28e82c501f2017ca13809d00a248047d741439dfe1efa07cc0ab0056040c1048677028502ae16280ab0056040c2af86c701f2039c2cc81250287480479441258dce14948a441118d8e1c943de972080570b140158103022202ac03596c880570b1408181110056049438c85230a4e50ac0a187ad14ba318438786a90b0a05fc104809d00660294a588c5f2c2609641d3816d28a610440f4417f8ef61594b64416b8942305a0a1d42b0d8e16a477f87d9198a00e4381886d0b0a0a541498055002e0f24223816d0257104414d8464824b0b140818081022200ac36387250e9216a477f87d9067a1ab438180550aca19dc29892eb024a480409584372366494a095c7490b520b1419e812a824b040c16286c7022200ac04087250e9216a477f87030cee4bac2988565067a3064092812ba9b20f640aa86992d81049616286c70e9216a477f870300aa03cc14584670f320432040c6c701010446363876d0abe1d0c39280818b0641c452e870e8057040c162817f0056020407981250222158424040818a3e0202092c02b000e05fc08182c501e604943de877b2816147c0a1402b82fe05ac081851d0d8e0b140c4805f0ac2599c0288739240215dc015855906f2070c095418982fe0824035940a82ff05fc081416b820605ac0bfc5650cee4804a05416b84ae0b143df851f0da2502c0a1c08100be158412196668207448c09182c502065b2408ec05f006602a2086c1731315040e091833e8163015405840ef828e283a071c67503a502ae02f80ce815302ac00380a8803736bc5078ceb0035000e11d80032d5e1262068c16902d6109a067c0cf0ac200d400380aa813713b48d440859db607ec79d402d8136021401684df1e79026e0d9809a8147516c077409d842a0272042c0851882011c04dc00706fd0216042861926960c3c79c40858ada028c30c934b000e0dfc02a851f0fb21cf495b8143000900b602a8f3a8057015416282090ae2150428e803f013600b40158ebd1d820b5c9008eb8805b147404d82c50a8201549008d4a8057015416282090a8200fc0f8802d00aa0b14104857103e2021480d802b0bda13fc1f5858f0b2224d48148e4321fa2974281873b1e15021628e809b08da0b5c9008fe4807f083c04e402da01a404c20e8ebc80532f445b28a8b06aa2d6a003c0550fbe05540008445000e0f941048d63078210c419385ef0f0a1b1c01f802d0052093a016c05504ae1e14363803f0fbe001c10483c128b6197400083e510aa0ed422f95d90a6e0a640bf862510262f44016840117e900b612b8055005a1e14363803f07820ed45e880850df605bc32e8855085e301460b828f17ad021612b80550f0a1b1c01f87df000e08241e0945b000211146b1832702aa0f940328017076a04640e38b4c807f015400084450fbe055400383e50412358c1e08431064e0414b78945b1a8a) (ReplayFast.packedGroup 6 0xc4016801b058a0144036809b05720adc001809d185e0a349c785071bd202ac78582e101310276162809c80db00b400d82c500da1dd415b8003013a0b1403693ad1cc64e5c14685691bd20294055c2dd05ce05047e140a59e1639f417085b7201d02760669465242d026e267940b1e420a441bb87430ed64e7a028c031005a00ac00d82c501360274a058f210e861e4438f8051074a11c2028c2c5032a0a042da80510131027604d8031005a006c346802b058a0274617873d19fe004c00580a5032a02643a08559047e1a52052c3a52b265afc25681aa813b01c4018802d003600ac0669217013a055c01f409d858a320cafc833701ce03cc6878ccb0ab2043c507409b805a006c34682c51cc601b48ce86230cee48648d686370026033462c83ee80e300ac038864314d101c6016801b1bc601c42da8dea80e3378c162806d275a16dc6bb406d858a502ca348f20807f29a40388a0e80630b1401583a1005a006c018806d007e026680b85b5201d00fe01f8de305020bac16e9039051a3f12036c02d00361a3401582c51cc601b49cb91ad0ad20304b91873f0e864674b6d9593228a3c84af583712a0901b6016801b058a033490b940b0a0e320c079863680a337ac17582dd05a240ec7e5828d1ff100fe16285b51bd60bac16881712076581c7fc4031858a00ac1d0803100a2006c807803f0b6a405a01fc01b201e00b4162803f1a421d0c2ab8f20807f0b142ab940a80630b1401583a1005a006c2ac900f0b6a405c8ce951f235a502a016c6c700560b1401f8031015a57cc016931100fe1b244ed4031807e1bac01682c50056006c363873900da19dc04a808b002a0e6c69e926b0062106c2324031858a1b1c39c8677012a022c0b386eb006215ac2b78faf01320b64079826f2b8e0a7204cc23902a616a413282a481170a148eb406d8d661e5c02791d7006a0a0a01fc03f0b7501763668c04808f195c61d403f80ba0b14015803f006615ac023806d058a1b1c38385451dfe1c3c0178a5d013501b601f80470dfa0b14039802b2be6178c0ac802d2622017400d86c7141e05cc6ab802f09da2e34045919d2b76106c2f3806c811739c404582d31d0a3a02045ce8f0b6a3a22023c22304a60b14015802d007e00cc2b5808101e601cc1df8a690ca601bc36c8046810309a43874033816200ca02ec2c50f2e15bc2dd403f8d8e1b9c38182c5238200fc16280730cee006c141944300ba00d4054405d80ba46a201fc6e70f7d00ce00080ac805b00fc1298033006a0b1400d802b005a0204474808b2eca19a2045c0350d66000405488e92196460c039926701e2060496f94430afd0206019856b0b75016eafc922d190500fe0198035058a00ac05684ed2942141c690837880671b1c20d803f0066006c162802b005a15c433b86c700b63bfc2d4802f05b2509c3d084ed06f20edc036866510821c1a036c465074201b480785b71d0d01b6620808b110a06f202dc03f0066006c162802b005a0d4404c809d0766029416c8059038602acb33861709aa04e47d7846507e6030c23d84af07ae0ddc2c582c521be074c3938f0b00b64dd4484890f21fa04c44b6895901020b347f88eb90be201b2040c0812041030e00d82c5005600b40198099007e029402c96671f5e11941f982d90e1e070c04e80ab0272185c46d83510b1615fc92982bf289e1d4c0e981431e164dd4484813101860b3415480572041030e7f385b51fdd029601582c5003600b404c809d007e06041bc80c308ca0e9406880a52cea1c32068c2c5005600cc00d802d0132030c2328379013a1b1c1db82ad1082211c38340c381320de400d82c5005600b47d787491a41027616284670cc5026646d803300360b14015802d0ae219dc01f8c4101320274162802b0066006c0168571007e017423386772cce19b204ec05d0c2e599c04e83ed07ce1d14c22926d1c31027698f8465082a42c40e980ca81330b14015803f00ba509c38786a509da003430b9667003600b40c583670132027423282b9142102761f692dd057d0266162802b08ce0654342403f84a60b14015803f003600b401985710742119433b97a703d229a41fe8edc807f0b1401580330112000c1678c5f012a006c016857100e6194c03784cf027a0eac01f82a527da5c8c06094b104fa23bc023408d8db65a3c60b4047858a011a01fc2c50056006c016803f2351020634e8fea80b703e4299403f8066006c162802b005a15c401f867705b2199c02d931f2ebd016e019801b058a00ac0168571011200fc13e867705b2199c07882cf18be0eac267800300e6194c03786c70c4a0da424586231a421ee4246805b0b361abc068842f18763e7c565405b858a340c9a0975e808f18bc02d403f80360b14015802d007e011c312405b9876115c565404786e2054a01fca69263e04f409a82c50c5e110a019c2c50056006c141802d805a15b41e280ad00e60002016c02d0066348401f83792e8e1dbc2678334807f0b6438786a506121e5a019c73d1dfe16a416c803300ba0de43cb805b0e7a1f6477f856f0b1a02240618841188219c40e98db6806700bc18480a8805b00b418880330e7a41fc5f89719170a5972019c02d1a42125c20f831121b60de423b8344805b00cc3a180810e4a1da43b7837905b2528402c85ff015100ae00d86c7058a)))) (q (q (ReplayFast.packedGroup 6 0x1da43b68e130b6a37fa011c0230156048c1f440ab815a01545348eed015a49cc1d140238a9a02b402a8407004629a4a1d82c680471534203810b015a3bb42be8d6102161b9c3c386390c624a54a21906d0b2e39547ef91230156008a056c19105ea02b405c84df0a92383205cc19105ea02b41928e06815b5c1c37387870e021b1c8b440aba0121cd419884fa813f095c534405980b205da04cd35507ed020e0a3846a80db07d4191406b90aa0b24217806b03ea29a442a80af1876188c1258acb1882020c0368b088107188c1598ad1020e5e9c19094790e361e7cac681d70cba2024131809504fd01b611981b90dc6305c21984a109720d4c40987b880d710bc42a9189015e0f3c035808300da1ea43ea829e8107090404f81e306b501ae42a865d10aa01ac56881f500db21545349189085e02bc373824b17ea10e45588bd914a2301c578831d182d01ae33b8855231218e431e926b085e21540578a69068209340cc84dd17b206dc578406984821c1a028c051075a0a0c058868f00aa1a2453483430bea180c2fb8245007e1abc1ee8acb00d201ac5e881791d5a14f4754406b810e180c300805508960f7c07b82d50e9e0d3c2c1832e80d307a41fe83c280a30eb414180b10d1e015434483430bea180c2fb82371f7a4af4357851701ba0e1201fccdd0a7a3382018c2c9056500b6008853f005a0cb42ea402d83463c2a015c3711995000e00d871d058a116c0018055000e0f943288509005600b46d78a0f1b9205244c0402d8d8e1b4490090fb25a61b4a015c01b0e3a0b1400180550ca257e4641845b07ca01ac28480070e42502c9fb825525d646d4162801b08b60f9438e865100d61c84afc825525d60432001c2c50036116c390871d0056000c0188509190657e401f9479005a0af201fc01b075212ac162803f18b2020a01fc46527ee4c3420486ab0fd900c6066843d0ca1000e01582c50036116c90b846708ca10541d48417007e00c415b800300a225c4052835d07ae35bc3f683af24021e8cb5781d3068d014615b96a70e461c843fe839d0806072c25783af24020d7c7ab8016806300c400d403f803600c483f8b4b216100ae162801b08b6502c232802b006351e4016c623101d00ae0158677058a006c22d940b08ca119c267802d063606d4311880f07a215d4018837500c222f4b0c83d300d900c61628311289e320c0aa8188805b206400d402b858a006c22d940b08ca00b440c802a805b006c38e82c50ca2142422d940b08ca1c8c39086c7005a51e436b402d88ce12ac1f284650622494c267835f0d5a0494264402b80361c7416286510a0a142422d83e52816119439085a71906371caf08a69008e00ac9758531040a01a4332402b8d8e1b9c369401b805a00fc00d809907ca1a543a0805100560b143118e630f2200c438f817e81330b143cb801b005a00fc1f24051807e1b1c12e403f803600b401f80cd0056014433b8099058a01cc0558459098e4204ae886c7035a5fbc253878902ca13cc2cc86fd0d5d02ae016803f013202ac05692170172105c33a40b980a219dc22c8098815b0264162807300a219dc2838c832bf25ebc404978f08b102ae016803f2d91026601f802d2d92014401582c50062119c23286770132310400d8415261a02ac06582c508421562055c003056e156466b4099805a00fc00d80511eae00ac16282530062119404c809d8dd6075a04cc02b00a2094c01882c508ce06142178a690cee13e40398653005a02640ab80c501e630ec565864d02f62c2425f8b99071a0c3204cc02b00a2094c01882c508ce00fc016806d2a4e320a036c06d02ad01c661d8acb2f42304a036c03b1b0e0b9476b4051807e00b400d8244807f00fc3be82c500e600b4015861d0f2e19dc129803108ce1194036809914d2061404e805100e21cf495b80ab147a134453482c500e6194c0aa80c70d2102ae8ea80ab0dd60792055c6c70d5e443c0ab40a58c465a6204ec02b058a1e5c12980310132119430e802d082e1a4c207938f1dfe0ad4429409981320b143cb861d04a600ac018846509a603bc39e809d00e229a204ec4170009026616287970cee094c620802b0062119c23283a50c3a01b400d88130c46134ca3988530d365c7c02881d322ce032a01fc099058a1d0c3cb91ad051a187404e802d14ba02940ab870f0b0a3184016803f015601442ac40ab93b204b410f40a5858a29743a187910ed60a3404e80a501c600fa052c02d02ad02763d680998e8600ac162861d0f2e1e441468a690ed619d4038403f805600fc1628073005a00ac6ec87490132510c64185690672502c07d942b1afe026e3308a688133006c0168dd3019a02642da8dda81330b149cb91ad1bb23fb43a1818680e3006c01680cd00da014416280990ab20e249f6818f00e1026636390711dfe006c01680cd00da014434d802b058a00c423383b308ca162c04c8f0b0a16084c18f86e509a6214c1e5841921d102663a185c680db1ab466787d880a30b14015803108ca00b400d84670b1601442d4806d026a0b1426783a5215a03346ae86d500e302e40cd814105dd01b601682c5005600c42338465099e0e94856801b019a01442d48d5d06a20fcc2c581d31e16142c9ba890902621b0c1658f1e80a300ac162803108ca133c016801b019a1cf4077403180e2) (q (ReplayFast.packedGroup 6 0x1bfc0038a690aa219c4006c1550002159405080070c5e044c2d14001804a006400086ff001a021c0498023005a1be431895d30d5e004436780bf0069004600080250032008c587871f0df2003404393250dfe10ac0168015012200440798b4f0c4a2382008c001004a008c5878719001a021c8919741226a024c01f8305052e00443cd93e10d0e0034012808700464c94891859c8023008c0068025010e000437c9741038a001c5349743004a008c0068087226a0044118403f8002009400c86ff00461be40168b0f0e3e02440068087012618c4217804f08aa001cba0801521c605b4225985902de00fc38c81f50f9100fe01f800d004a021c01193252246000400c86f910aa10ac03780110ca6001c2d48387029629a404683032a8e12e4732820d1751013e000802500321bfc01186f9005a2c3c38f8091007e127c0068087226a004400380b32b5a11843e88315045500fe011912300025d040068025010e44d400c86ff08560044003877f022a2394b91812913f50096008850f004650740aa4023804a008c309876f0cb6070400682c5002204d40ab83c707c6001411a82ff07760fec02784f724ea3c3c7128f63065600fa027c011004600940ab82350776003417f806f03820014309876f07c60f1c32d877d058a04d478886151c4e0cac3ae803f86b2086a012c0230c261dbc32d802502960bda01ac0bb02a500ce029832b133d00363cb800c804b0044139402380220a0a006c00714d2000401180190dfe013c0588073002200b4003828305c6017c318811d029604dc05492cf0a5a1abc3b09123001a1c6438f9695235216a43d680330fa20094014403380220a0c2968753000e0b8c000804f016201cc019813307720a841d08465046100ce0088007000202c4ad78075074209ea012c7d10f360df43e440238a1e00460128001002201cc14f4011807e0004012943b000e29a401980350046127c1c98010807f00940a74023804a450400080b92876008c0038033093e00d4183830b007e31dca7786b70692118402880eb013900d600080330bee127c2fa8025004600b401a80c9010e145c4e980510e361abc5519382807f0004019849f004a02e42aa91412876001c5348023060e0c2c0088c770952029c0bc8b75089610340284033853e009627c802d0002194c003849d0f4e00cc01285d10d560ec42fb82bb07f2006c23987a301c203c4367867114d201dc54585b316b50096011802d004a081c02a944308e600fc16092951c3a2e7a02ac02d016a00cc00080730d9e0424301849f040e009401180552f4e014202ac1531f7a01bc01687a710aa1a1c1c8867124d606d40038a690002194c6098acb2e86124c5d395c2806700940118244805b000400386e706860aca012c001071e173c1cc402389621e5c011868f26e5008e00083430046120c0d2402380020d0c94680330bee02d43098031027e008c000865b0f2e07040128153010e349436281328047000432d849f0f2e070400380190f52008c0a880d503d25624b1f8b9f05fa00b421d403390aa03f2018c2070dd9006604b865d000e01a4162803300e61e5c373803100321e9cbf58283023a30648d44031800e025c03482c500661b9c125865d00e629a402a806b00de00c40654069859202bc0038a69012e197402a806b00de1a24373824b00d2032e3298acb18763e7c249816a815f2d8c0038a69012e197405782c92f2e0c0434486e704961f443d381ad0342424418a97eb1da2152c76340318482001c04b87d70061025e04b814b0cba09f433e867701120284329800700aa01ac037938301861c543c180cb09460302061c00702be143406e4097812e19742b580d0812f197433e8677012a0224329800700aa01ac0378a69012e143406180e7013a037661d8acb01ba01c2073c0c301421974003846500aa15ac2b7806b026a110a061cfd7012f0154003865d0ad615bc050806b026a025c2338442812f025c050858b018602ba071cf370b223882061c00708ce118c26384f3220a12943e64097818619742b2856b0cfa0224050805501821f74286809701c638fc2c78e4481c704d423585932039025e003806b073e162c04b80830b26001c07183d901363b12071cfd306920b7c1958b18812f001c04b83b30c5239440718e3d07b2026c70d40e38e5a5d6c16f93f4812f39344158e4f09ea0d2404b8e3681bb214432640c3818619742b7856b0a8a1c3c61980d79ebe164471440d18a8a1c3c61940cb8f3e0064311919d0f4e1f443e340c3829619742b78e710cba15942b785b71ed902b632283d480ab197402a856b0ade02b40a580c31c6502ae05582a681873e347b4813508d502b615880550aca3dda02ac0230196015427c84f7015a0d9202ac0550046032c06190430b6e3a5a065c0070c7600c2061c2c900464ffc00386890a8a16acbf582f0815b13e432e856f05e1010634a83e50e820104385800105fa50b4afc8c8307b618441798bc4815706ec29040238156008c09182ae81570bc4011c023075a015602a86e70f0e1e9cbf54055800e00c2011c0ad1dda008c05584f100a902e6300887c80ab152c6fa877d0216015405c86892886186431c8e17224614b409d8dcf24ce182470a40b98f0e14a2055c0230efa042c3b987770f81008e0118e0d0156008c3098e0c8157) (ReplayFast.packedGroup 6 0x158401c803b0b6a3e3c2c98e2c80773dbc2c98e268073003c9d697571c3e164c79540358296000c3db8c32804f000c3db8e291f0a164c619401d8002159c2b6814b012a022405080030012036c68c805f27de09d4851400f800204d479f800f1e7a00742b685671e6e163c39980351cce052c71080270132140201ac5b71e7100760018f3b02aa055c6cb803f010a0804c058ea2801f000c79d8001000e1df4007815502ae365c05b8d6314d2021410090931d45003e79f80030a3e00040508089001e3ce40678f370fb218a2007cf3f0e52000409a85b70eb2399c0a58e210b260fdc492895f2635000e0008135007200740018d971e7a15ac2b28f371e7211ac2db8e210296399a001c01d0072000409a8075000636842b585651ebe3db42c7873307ee248487e8501004e38a40a585b71ce1000e03a872900720074000827d001201dc0aa8157007a000c007855d0076525c6ce8d871b123654b648cc7006a255a03bc0750e520004060827d026a15ac2b280771eb60a24235858f1e22389c1fb814b1242249487e895f0a0213f40be8ea907b2168c174961680ef000406085650ad601d413e867700ee052c21140778eb216dc3948001026a39ac144858f0cce0fdc490892521fa257c28084fd278605f41748e5907b2168a03ac039003a000409a8da31f0a15ac2b28f611ede11ac2db8e2b029639ca00ec00100de00f42ae815704fa00e4004803b02aa02dc001802b1b125b2424e80c10cfa19dc0038135001e0ff47708ee7197e3b9476d8623003e584476b801d28b63a740c28cd2801f00e40aa8157016e0024001802b2d92000403a80c08007055c000827d0072002401e803b0aba12740aa80b7018219dc03b8ccb00c60db41b391830a1a003c84082ab16c6016c001907d0209003e000827d0cfa19dc32980090e2a003a03bc0092d9201d41fe8ee10b6a3ba203ac2c316c500f60aa8157016e00e400086770012033402c86e9222218940994039800215bc2b185690072614c02b803d1f1e16d47b740579eb616d47b1403d826a10fa01cc0010ade05540ab80b70ac615a413e8009026a00ac01c803d1b4636746cd8d951b2e1ccc1fb81b11242247c6c990fd0262140427e817d1afa602ca168d871fb6366201ec0010ade05540ab80b7001200ac01c85630ad209f433b8007026a00f402b8f5b1e6e3c8c02682d107ee247c098803524ea476476f405782aa055c05b8009005604d40a08733039e3c7cb028743058a46b201ec0010ade055c0aa85690ac609f409a803c807300042b1856f02ae05542b480c104fa19dc09a8073007200f67b08f3f1e563dbc03d802105a2015c757807d301621d401a8ee68073000400381350b1e3d6c79b8f23009a0b4400f8f0f007200f47a4897d03fe3b7c9d78ea6807b336ca1682fd007a3a9c09581f31dbd01ce6d1858f1b3501c623f84cf2d5501ae3148ea6801f5d0c00740698bf23aba027c669023246a2007c3fd00e1002600787a90ce2304c0048acb001e1ea4338800100d2027412c804f10aa139461d97430ee101a600080952539003e00786710cea098460d83212e225632007c00f048201a437f801902ae01ac04e80eb0f9a003c03486ff0032055c035809d00720554935980b0002001c06080732a160f7c20c845280e701a4000806b001e139412086ff0032055404e849d0cee5a1c97580cd30661e52035c00f00d21bfc00c815502ae49ac132811f0236000433b800700125e9c11c83bd03d6059c03580c103ba01e2035d3a9265101a6935806b000e29a400497a7000213949c1811b00d2028404a83a108ca077c8c6821706c615c4051822c80d34e0c26c8001001e0904bd384e500d2055c10b864530160764aa38475233a51e4404800f048200040ab8069042e1bbc3e6800714d213949568633172501ae000872b013a56bc04a83fe802b05540f68156801f1ce4000800f00d60302007c073001e027400a800100fe42dc2c487a523d101ce000807f09ca001c03981f508d249ac9c1818d03d6046c3ab8aa30832206462f871b101209fa039c00100fe1ce4bd384e50dd608e4003846924d603948ea87e503d501ae000807f09ca089c0fa8239035e0392004c6eb00021b2c3aa80f504e2002407480a102aa047c3ab8115072a053406040698d2a00042728259093a2f12033d23103ce1c2c0ce40538cba0004003807f04f2014a02fcc7d19061a5202ac7670e2d014e338846480a30134000813500a100f62238d5c8077000433e8d45007a19dc01d874f00cd0146a379274809f09f4000403f800e29a201ad1ab02621d9c055402f83fa28ba016c10107c900967328b2a80471d1c22740118022001c534800102aa025c42a8153018a02846198023159618bc36093832a7e304c80a8fb48023001c534800102aa025c42a8153018a0284017914d002a022c6198671159618bc360836118250036000867d000e0554006801525be054c06f80bb047a025c37e86ff01421abcaad85e30e3a1c8c3f194b10f960304b498852801b054c0aa802f020a000462f800714d2004419d800d004700040aa8671012d003611d800c8023054c0aa802f020a07d40008c5f0cfa194c0038a690112025c03780c10956438c00885e102d205944ed89c9085e19c406e401182a6055401781050002317c11d80970dfa))) (q (ReplayFast.packedGroup 6 0x3c947b880331c4d00762da8ee90c423df200dcb2516862b5c19984c518f5005e00481551916055a007c00b00060004022808902aa367c007858100ca361c6ca8d9d0c420152009c00b00060024009815502ae02dc080813300b201949cb98528027001c2338001085e022428680110012000413e800b0cfa194c06e400d8006001c009846508ce00540068a5d03c25ab2006c001002a022428681f50ade19f400880030012001c8d491d1239e1c8438c871f2d0e006c3e785e5018e003200ac00b000600240aa81571b2e02dc52e8ccb0029004e0fa80110006000431185bb0e6e1c0c009867b08690056a288d9480271c8400d86ec8023000433b86e70b2a1d440018009000e00440098155001e031c0c940138006000433b85ef0faa028400a86710025005633b873d0ace4adcb8e401380020284008800306961bb48e7875100fe002422082410f9a1f5442a86770dce16543d68007026a30cc00991a914ba054c07180d7018e0174174863309ea110a009cb29168e2a2c56c8b6500521bcc8c240118006000403f82410696531c3e6800714d219dc37385950ea20bb4008800f01420e04009903f06461d24076804f0771004e00080030cee004400780a106961bb4044807f04821f3404a86a703b64f241944011800201fc120834b00061f34176800714d21f5433b8a45108200440c9920b01420074b1e84648023000433b8751000601fc120834b0f9a001c373859501da06b2005c00300120004003806f02aa055c0088015002e1cf400586e70cee0d2c03f87510b2a064c1209225018e4544194400b8006005c0378155003e002c009801130961cf40ab910f0f5a023c000800714d200ac33e81010042188c0fa80230e46178c35786cb0b6a06ac3454021802e01bc0aa984b0006007c0908a8502ae00ac08080570042001c534801500223dc47a08ee91e5a0b4402881bb188100ae001801700de055400f800b30961cf42278694803f005c03780030e7a00540088001003e00acad5849d089d00ae0aa800902ae02dc099802b004f055c080873d221e1e7c013402b899e1cf41bb84850632207c216401f800601bc0aa800902ae02dc0998011003e04040018015002e1cf401587230e3e0d32015c01700de000c39e8157221e009e0fa80238f8e090c3e4401f80de05540048157016e04cc00080072b56351453482ed2dee11842144017802a0044037815702aa02dc00180090002001c01183e50412358c0328d450e8e173400b813314d20bb4b7b9111003e10a42fe845c804701bc0aa800902ae02dc001810100b204cc0008677019a1ba48888624803f133c4bf401580de055c0018001002a007c33b81010d05007e0ab800107ca08246b192010e8e173200ac0110006001c3b78a69002a25542144015800e29a4001873d00de055c0aa80b7001200ac00880010ac6575c37b85b51dc207e47a5401180de055c0aa80b700060024000800701aa003c33b810103d20044349920105564e3c0664011800601bc00780110d8e055c887800702aa018400480010cee079c0b487ad011e0d5a008c157001e0404000867702aa02dc00480d530160044374806d01990046004800703d2133c918837721b611ec34c8286801f05540ab80b700120354c058001001e0d2c03f87510d7e09046a2811904120c8c19487cc801f055400480610002001c91880232b55000e001801102aa055c00a8d9f001e01240258ee31e4e602c08c86be801f0054001800f0022367c7bd8001026a049c78980150006003c0088d9f1ef605047ae849d0e9e113a00ac011001e000c0008135007e00540fb801f03f610a4773802707ca3b84a16804d024e3b5a013c015002200fc00f81fb001e3b9c0a08edf000607dc0ab8155016e002400080650abe04cc77283510e520bac013920125d63b643a987110b5d009e01b8001000e1b9c1a587510b2a04140d6945b20fd007e0088157007e000c00a81f7006e055405b80090002001c6c380d91b32007c0328133002e058c01386e706961d442ca8105035a0f6483f402780ca0024975911113220ff200fc011007e000c00a815703ee00dc00f8694802b00440018015093a009c00fc3e50e82113a00ac011007e000c00a815702aa602c956801f0402147c03987d91865009e008803f0006005408c815702aa602c956801f040236540038009015a00143b2800f016e03541a88001026a157cb648da10e521e044ab895b0262236447a82a3072e0fdc1f9832d0b1607a46c9875128b5007e008815502ae02dc00480d500060464030980b001e147c2f78001000e04d46be8ea102820b440258ea7003e127474f80170e9e17340f4806700e2010464b805b2c7a112c14b401d82324c7c52240118002009c2b380030a3e028404480cf0fb230cc0038a69003a054c2f7865d0c4619c439b85950c5e004401a81bf02c201a4001851f0fb2001c04d806a806b000c32e8671000202840448027019e007400398611cf216e42328e68802315dc008402780060004003802714d200d42db8f6b0c461cdc0238c40806b001c5348027003a054c00080a1000617bc7d9805302c216dc25b4027803a000c7378e6d02a6000405085ef0cba001c53480271f66014c0b08e6904063962013ce6f0b6a39d44208953000900760a58001014200740138035028a) (q (ReplayFast.packedGroup 5 0x228444d8c5b1a0a24540b7809b173e2f4432a87370c5e082a008c623000200346198acb1896004453487c5075900463118007097610e43af90bd11fa23fc61d889b0c9e1cdc1898c408007312c0038acb161249f400180d2801f001c565815d16110036000840a8017304c58481f509de312c2378bd0801319c47eb40078002283a002c2410f75000e84388fb11561de43798bd08003002400380011f0e00342da8f6c800300040058013000e0014001873d0c56052c2ff82188017001c00480110016003a009c0070012004400580010142003e0aa8da51b42612cc2840078022000c000879f001e001c0508013004e13042dd81f5298d001e008800f0012001400580030f5a023c000800709ae29a49cb8da11eda025c3388b630c5e16dc7a78e7108ce0dc41b583d323510026008800b0006002400080070efa003400980970142022453486230ce21cdc3178c3b0186195c620401382ae00b4066400d80220034007c57704a10036002801124020de40ba8624800b000c000800f002a028439e92b7000a001c534856f0bde022467f85670ada004c00680110012005c64992a703d2079c25b87db02a639941d58a5d084a11dc99f86991766068430f8eaa802f000c000800f002a159c050873d256e15bc0088220802b000400780a1001a005400c8561002e16d47a540178002003c0508015003215ac2b080070012004400b92a7003616d47b68f6b1dc20ba4017401b8b6a3ce200cc00f026a005c00c814b1e6e3cf42358e208033000c00780110012005c0a5808100321bb49754019801e005c0a580150b6a389c7b680831eb5005e00a85a10002003c050800d0006054c52e8669002600449008024802b000c0078013002204d47a08f87002a3d8c2358e2d029639d42db8cc11ee2480479640158002003c050800d0006004c7a98f4105d2004400480070ad615847be8f710b6e1d64b0b8e7512ae4a9c8d58ca91dd1004e0008009250e188c0fa84bd0dda1cdc3df80f30af20202007c00b000605540ab801700ca36742da8da5150a00b402c400d801a136c338800b000604d400c865d02aa055c6cb8015002e018c08080451b2a016495893971b4900360fa80130bde003400880030002001c23283f3001e005c00d8577150a4a1c2b886230061006e00187ad001a004c32e8855000e119c23283f3001e143400d8153018a0074052930b1cc90076596927114f9006e0048011085e0034009865d10aa001c233846507e6003c286801b003a3eec88880a4803b0fcc0078009026602f40038011254e005c0a5865d00061eb4047813504924c2c420841307a64d4400e8f391dc2) (ReplayFast.packedGroup 3 0x34363800110aa09da000c0011826094c0064001800e00140008003001e2c2461986df01a50016003822f0002002c25a84db080a29a458480430ab62fd2000c0070012000436c8005039a3d1a004c0010016304a000c09f079a00040048257035a2f440cf86711d69000631180010e6e0eb2006c00d1865002e00080070006136c0068c3320f6034c1d680070c4610145348737001630ea001c0070c46136c006969d1896000c6198acb00222fd48fa95af04da29a462081b50dc2004c68f91c5176e2d8c00a87bf0e6e194c61d83f106a646fc5e840158b8a001a009c623000e29a456588fd11fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38550 : (runProg 6 (evenMask 217) (s38550,get4 s38550 0) p38550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h80 h88 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have good : Claims4 f s38550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2989,Z7598,(R u1 Z3 1)⟩,⟨Z580,Z4869,Z580,Z580⟩,⟨Z1382,(R (R Z5722 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2176,Z6863,Z2176,Z2176⟩⟩,⟨⟨Z166,Z3366,Z166,Z166⟩,⟨Z920,Z5077,Z920,Z920⟩,⟨(R u93 Z1490 93),Z6078,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2283,Z7098,Z2283,Z2283⟩⟩,⟨⟨Z296,Z3617,Z296,Z296⟩,⟨Z1035,(R (R Z5295 u60 60) u124 124),Z1035,Z1035⟩,⟨(R Z1735 u33 33),Z6386,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2482 u104 104),Z7382,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,⟨Z1202,(R (R Z5461 u60 60) u124 124),Z1202,Z1202⟩,⟨(R u45 Z1880 45),Z6754,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7472 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3044 127),(R Z7654 u88 88),(R u1 Z39 1)⟩,⟨Z611,Z4939,Z611,Z611⟩,⟨Z1406,(R (R Z5776 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2198,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2198,Z2198⟩⟩,⟨⟨Z186,Z3452,Z186,Z186⟩,⟨(R Z957 u17 17),(R (R Z5112 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1510 29),Z6146,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z332,Z3690,Z332,Z332⟩,⟨Z1096,Z5330,Z1096,Z1096⟩,⟨(R Z1789 u33 33),(R Z6458 u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2512 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z502,Z4757,Z502,Z502⟩,⟨(R u29 Z1266 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1969,(R (R Z6787 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7490,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3242 127),Z7738,(R u65 Z71 65)⟩,⟨Z689,Z4980,Z689,Z689⟩,⟨Z1427,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1427,Z1427⟩,⟨Z2231,(R Z6973 u88 88),Z2231,Z2231⟩⟩,⟨⟨(R u65 Z239 65),Z3500,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z986 u81 81),(R (R Z5175 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u29 Z1564 29),Z6238,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z7232 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u40 Z363 40),Z3739,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1140,(R (R Z5360 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u40 Z1825 40),Z6546,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2551 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z531,Z4790,Z531,Z531⟩,⟨Z1323,(R (R Z5605 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6807,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2778,(R Z7511 u88 88),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3316 u120 120) u124 124),Z7788,(R u65 Z125 65)⟩,⟨(R Z747 u16 16),(R (R Z5039 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1462 u124 124),Z6002,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2255,Z7061,Z2255,Z2255⟩⟩,⟨⟨Z277,Z3564,Z277,Z277⟩,⟨Z1003,Z5230,Z1003,Z1003⟩,⟨Z1628,(R (R Z6326 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7298 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1169,(R (R Z5409 u60 60) u124 124),Z1169,Z1169⟩,⟨Z1848,Z6670,Z1848,Z1848⟩,⟨(R u49 Z2588 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z557,(R (R Z4822 u56 56) u120 120),Z557,Z557⟩,⟨Z1351,(R (R Z5668 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u109 Z2128 109),Z6829,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z2993 u124 124),Z7622,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z588 u16 16),Z4887,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1388,Z5736,Z1388,Z1388⟩,⟨Z2180,Z6869,Z2180,Z2180⟩⟩,⟨⟨Z174,Z3382,Z174,Z174⟩,⟨Z926,Z5082,Z926,Z926⟩,⟨(R u93 Z1496 93),Z6094,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2292 u124 124),(R Z7109 u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z300,Z3632,Z300,Z300⟩,⟨(R Z1040 u88 88),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1751,(R Z6402 u88 88),Z1751,Z1751⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7398 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z486,Z4734,Z486,Z486⟩,⟨Z1207,Z5467,Z1207,Z1207⟩,⟨(R (R Z1920 u97 97) u103 103),Z6766,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7476 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3158,(R Z7673 u88 88),(R u1 Z43 1)⟩,⟨Z615,Z4943,Z615,Z615⟩,⟨Z1410,(R (R Z5798 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2211,(R (R Z6940 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z190,Z3460,Z190,Z190⟩,⟨(R Z962 u17 17),Z5136,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1530 93),Z6170,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z347,Z3710,Z347,Z347⟩,⟨Z1106,(R (R Z5336 u56 56) u120 120),Z1106,Z1106⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6482 u88 88),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2523 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z506,Z4768,Z506,Z506⟩,⟨(R u93 Z1287 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1973 u104 104),(R (R Z6791 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2726 113),Z7496,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3257 127),Z7751,(R u1 Z90 1)⟩,⟨(R Z695 u16 16),Z4995,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,(R (R Z5866 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2237,Z6986,Z2237,Z2237⟩⟩,⟨⟨Z261,Z3506,Z261,Z261⟩,⟨Z991,Z5181,Z991,Z991⟩,⟨(R u93 Z1581 93),Z6258,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z7258,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u40 Z372 40),Z3759,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R Z1144 u88 88),(R (R Z5370 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1829 40),Z6566,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2555 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z542,Z4799,Z542,Z542⟩,⟨Z1335,Z5612,Z1335,Z1335⟩,⟨(R u40 Z2043 40),Z6812,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2782 u120 120),Z7517,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3323,Z7824,(R u65 Z129 65)⟩,⟨(R Z771 u80 80),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1468 29),Z6022,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2264,(R (R Z7071 u16 16) u80 80),Z2264,Z2264⟩⟩,⟨⟨Z284,Z3574,Z284,Z284⟩,⟨Z1007,Z5248,Z1007,Z1007⟩,⟨(R Z1632 u16 16),(R (R Z6341 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7303 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨Z1858,Z6717,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z561,Z4838,Z561,Z561⟩,⟨Z1355,(R (R Z5689 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2144,Z6834,Z2144,Z2144⟩,⟨(R u113 Z2934 113),(R Z7571 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2998 u124 124),(R Z7636 u88 88),(R u65 Z24 65)⟩,⟨Z594,(R (R Z4899 u56 56) u120 120),Z594,Z594⟩,⟨Z1392,(R (R Z5744 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2185,Z6875,Z2185,Z2185⟩⟩,⟨⟨Z178,Z3417,Z178,Z178⟩,⟨(R Z931 u81 81),Z5092,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1502 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),(R Z7115 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z314,Z3639,Z314,Z314⟩,⟨(R u93 Z1070 93),Z5316,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,Z6422,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z492,Z4738,Z492,Z492⟩,⟨Z1215,(R (R Z5478 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u40 Z1937 40),Z6776,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7480 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3183,Z7691,(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4954,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,(R (R Z5808 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2217,(R (R Z6944 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z194,Z3465,Z194,Z194⟩,⟨Z970,(R (R Z5145 u60 60) u124 124),Z970,Z970⟩,⟨(R u93 Z1534 93),(R Z6186 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,(R (R Z7199 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z351 u103 103),Z3719,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1114,Z5341,Z1114,Z1114⟩,⟨(R (R Z1817 u97 97) u103 103),Z6506,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z510,Z4774,Z510,Z510⟩,⟨(R Z1304 u81 81),(R (R Z5568 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u40 (R u39 Z1978 39) 40),Z6795,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨Z2754,(R Z7502 u88 88),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 (R Z3261 u125 125) 127),Z7776,(R u1 Z100 1)⟩,⟨(R Z719 u80 80),(R (R Z5009 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1445,Z5962,Z1445,Z1445⟩,⟨Z2241,Z7004,Z2241,Z2241⟩⟩,⟨⟨Z266,Z3540,Z266,Z266⟩,⟨Z995,Z5193,Z995,Z995⟩,⟨(R u93 Z1591 93),Z6282,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z7280,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3764,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1148,(R (R Z5379 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1833,Z6590,Z1833,Z1833⟩,⟨Z2574,(R (R Z7439 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z546,Z4803,Z546,Z546⟩,⟨Z1342,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z1342,Z1342⟩,⟨Z2083,(R Z6819 u88 88),Z2083,Z2083⟩,⟨(R Z2786 u120 120),Z7525,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨Z158,Z3337,Z158,Z158⟩,⟨Z776,Z5062,Z776,Z776⟩,⟨(R u29 Z1474 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,(R (R Z7076 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z288,Z3585,Z288,Z288⟩,⟨Z1018,(R (R Z5265 u60 60) u124 124),Z1018,Z1018⟩,⟨(R Z1655 u80 80),Z6350,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7317,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z460,Z3857,Z460,Z460⟩,⟨Z1193,Z5432,Z1193,Z1193⟩,⟨(R Z1865 u104 104),(R (R Z6733 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2612 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z4852,Z565,Z565⟩,⟨Z1359,(R (R Z5695 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2156,Z6842,Z2156,Z2156⟩,⟨Z2952,(R Z7575 u88 88),Z2952,Z2952⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u127 Z3038 127),(R Z7643 u88 88),Z35⟩,⟨Z601,(R (R Z4917 u56 56) u120 120),Z601,Z601⟩,⟨Z1396,(R (R Z5757 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2189,(R (R Z6886 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨Z182,Z3433,Z182,Z182⟩,⟨Z936,(R (R Z5099 u60 60) u124 124),Z936,Z936⟩,⟨(R u29 Z1506 29),Z6126,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z7158,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z321,Z3647,Z321,Z321⟩,⟨(R u93 Z1083 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1762 u97 97),Z6442,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2506 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z498,(R (R Z4747 u56 56) u120 120),Z498,Z498⟩,⟨(R Z1226 u56 56),(R (R Z5495 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1957,(R (R Z6782 u16 16) u80 80),Z1957,Z1957⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7485 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3206 u125 125),Z7699,(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4963 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1419,(R (R Z5844 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2223,Z6950,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z226 65),Z3493,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z980,(R (R Z5154 u60 60) u124 124),Z980,Z980⟩,⟨Z1553,Z6206,Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R Z7215 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z356,Z3730,Z356,Z356⟩,⟨Z1128,(R (R Z5349 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1821,Z6522,Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z519,Z4785,Z519,Z519⟩,⟨Z1311,(R (R Z5584 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6801,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2768,(R Z7507 u88 88),Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3293 127),Z7781,(R u65 Z115 65)⟩,⟨Z741,Z5019,Z741,Z741⟩,⟨Z1453,(R Z5982 u88 88),Z1453,Z1453⟩,⟨Z2247,(R (R Z7038 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z270,Z3547,Z270,Z270⟩,⟨Z999,(R (R Z5204 u56 56) u120 120),Z999,Z999⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6306 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2382,(R (R Z7294 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,⟨Z1155,(R (R Z5387 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u40 Z1837 40),Z6638,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2578 49),(R (R Z7443 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z551,Z4815,Z551,Z551⟩,⟨Z1347,(R (R Z5660 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R Z6824 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7534,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨Z162,Z3353,Z162,Z162⟩,⟨(R Z905 u17 17),(R (R Z5070 u60 60) u124 124),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1485 93),Z6058,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,(R (R Z7080 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z292,Z3613,Z292,Z292⟩,⟨Z1025,(R (R Z5274 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨(R u40 Z2452 40),(R Z7340 u88 88),(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨(R Z1197 u88 88),(R (R Z5450 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1869 u104 104),Z6742,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2616 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z573,Z4859,Z573,Z573⟩,⟨Z1368,Z5712,Z1368,Z1368⟩,⟨Z2166,Z6850,Z2166,Z2166⟩,⟨(R Z2972 u60 60),Z7584,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2990,Z7599,(R u1 Z8 1)⟩,⟨Z581,(R (R Z4872 u56 56) u120 120),Z581,Z581⟩,⟨Z1383,Z5733,Z1383,Z1383⟩,⟨Z2177,Z6864,Z2177,Z2177⟩⟩,⟨⟨Z167,Z3370,Z167,Z167⟩,⟨Z921,Z5078,Z921,Z921⟩,⟨(R u93 Z1491 93),Z6082,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2286,Z7101,Z2286,Z2286⟩⟩,⟨⟨Z297,Z3618,Z297,Z297⟩,⟨(R Z1036 u88 88),Z5296,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1736 u33 33),Z6390,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7383,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,⟨Z1203,Z5462,Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z6755,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u56 56),(R (R Z7473 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3045,(R Z7655 u88 88),(R u1 Z40 1)⟩,⟨(R Z612 u80 80),Z4940,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1407,(R (R Z5780 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2199,(R (R Z6935 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z187,Z3454,Z187,Z187⟩,⟨(R Z958 u17 17),Z5117,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1527 93),Z6154,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨Z1098,Z5331,Z1098,Z1098⟩,⟨Z1799,(R Z6466 u88 88),Z1799,Z1799⟩,⟨(R u113 Z2515 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z503,Z4758,Z503,Z503⟩,⟨(R Z1278 u17 17),(R (R Z5506 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1970,(R (R Z6788 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z7492,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z87,(R u127 Z3244 127),Z7740,Z87⟩,⟨(R Z692 u16 16),Z4981,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1430,(R (R Z5858 u56 56) u120 120),Z1430,Z1430⟩,⟨Z2233,(R Z6976 u88 88),Z2233,Z2233⟩⟩,⟨⟨Z244,Z3501,Z244,Z244⟩,⟨(R Z988 u81 81),Z5176,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1565 29),Z6242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),Z7248,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z365,Z3741,Z365,Z365⟩,⟨Z1141,Z5367,Z1141,Z1141⟩,⟨Z1826,Z6554,Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z536,Z4793,Z536,Z536⟩,⟨Z1327,Z5608,Z1327,Z1327⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6808,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2779,Z7512,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,Z7818,(R u65 Z126 65)⟩,⟨(R Z748 u16 16),(R (R Z5044 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1463 u124 124),Z6006,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2257,(R (R Z7068 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z281,Z3566,Z281,Z281⟩,⟨Z1004,(R (R Z5231 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1629 u16 16),(R (R Z6330 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2395 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1170,(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),Z1170,Z1170⟩,⟨Z1852,Z6690,Z1852,Z1852⟩,⟨(R u49 Z2589 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z558,(R (R Z4823 u60 60) u124 124),Z558,Z558⟩,⟨Z1352,(R (R Z5669 u60 60) u124 124),Z1352,Z1352⟩,⟨(R Z2133 u97 97),Z6830,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2927 113),(R Z7567 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2994 u124 124),Z7624,(R u65 Z19 65)⟩,⟨(R Z590 u16 16),(R (R Z4891 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1389,(R (R Z5739 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2182,Z6871,Z2182,Z2182⟩⟩,⟨⟨Z175,Z3408,Z175,Z175⟩,⟨Z927,(R (R Z5084 u56 56) u120 120),Z927,Z927⟩,⟨(R (R u93 Z1499 93) u125 125),Z6098,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2293 u124 124),(R Z7112 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z308,Z3633,Z308,Z308⟩,⟨(R Z1041 u88 88),(R (R Z5308 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1753,Z6406,Z1753,Z1753⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z488,Z4735,Z488,Z488⟩,⟨Z1209,(R (R Z5470 u60 60) u124 124),Z1209,Z1209⟩,⟨Z1924,Z6770,Z1924,Z1924⟩,⟨Z2664,(R (R Z7477 u16 16) u80 80),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3169,(R Z7677 u88 88),(R u1 Z44 1)⟩,⟨(R Z616 u80 80),Z4946,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1411,(R (R Z5799 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2212,(R (R Z6941 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z191,Z3462,Z191,Z191⟩,⟨Z967,Z5141,Z967,Z967⟩,⟨(R u93 Z1531 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3713,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1107,(R (R Z5337 u60 60) u124 124),Z1107,Z1107⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6486 u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2524 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z507,Z4769,Z507,Z507⟩,⟨(R u93 Z1292 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1974 u104 104),(R (R Z6792 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2731 u125 125),Z7498,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R Z3258 u125 125) 127),Z7753,(R u1 Z91 1)⟩,⟨Z714,(R (R Z4998 u56 56) u120 120),Z714,Z714⟩,⟨Z1441,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1441,Z1441⟩,⟨Z2238,Z6987,Z2238,Z2238⟩⟩,⟨⟨Z262,Z3528,Z262,Z262⟩,⟨Z992,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z992,Z992⟩,⟨(R u93 Z1582 93),Z6266,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z7259,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z380,Z3760,Z380,Z380⟩,⟨(R Z1145 u88 88),Z5373,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1830 40),Z6574,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2556 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z543,Z4800,Z543,Z543⟩,⟨Z1336,(R (R Z5614 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u40 Z2045 40),Z6813,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2783 u120 120),Z7518,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3325,Z7834,(R u65 Z130 65)⟩,⟨(R Z772 u80 80),(R (R Z5052 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1469 29),Z6030,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2266 u60 60),(R (R Z7072 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z285,Z3575,Z285,Z285⟩,⟨Z1008,(R (R Z5255 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1645,(R (R Z6342 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u109 Z2412 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1190,Z5421,Z1190,Z1190⟩,⟨Z1859,(R Z6719 u88 88),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,Z4839,Z562,Z562⟩,⟨Z1356,(R (R Z5690 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2150,Z6835,Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R Z7572 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2999,(R Z7637 u88 88),(R u65 Z25 65)⟩,⟨Z595,(R (R Z4901 u60 60) u124 124),Z595,Z595⟩,⟨Z1393,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1393,Z1393⟩,⟨Z2186,Z6880,Z2186,Z2186⟩⟩,⟨⟨Z179,Z3422,Z179,Z179⟩,⟨(R Z932 u81 81),Z5093,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1503 29),Z6114,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),(R Z7116 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u39 Z316 39),Z3641,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1076 93),Z5317,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1759 u97 97),Z6426,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2496 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z495,Z4739,Z495,Z495⟩,⟨Z1218,(R (R Z5490 u56 56) u120 120),Z1218,Z1218⟩,⟨(R u40 Z1940 40),(R (R Z6779 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2677 u120 120),(R (R Z7481 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3195,Z7692,(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4956,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1415,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1415,Z1415⟩,⟨Z2218,(R (R Z6945 u16 16) u80 80),Z2218,Z2218⟩⟩,⟨⟨(R u1 Z195 1),Z3488,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z971,Z5146,Z971,Z971⟩,⟨(R u93 Z1535 93),Z6190,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3725,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1117,Z5343,Z1117,Z1117⟩,⟨Z1818,Z6510,Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z511,Z4775,Z511,Z511⟩,⟨Z1307,(R (R Z5573 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u40 (R u39 Z1982 39) 40),Z6797,(R u40 (R u39 Z1982 39) 40),(R u40 (R u39 Z1982 39) 40)⟩,⟨(R Z2755 u56 56),(R Z7503 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 (R Z3263 u125 125) 127),Z7777,(R u1 Z102 1)⟩,⟨(R Z720 u80 80),Z5014,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1447,(R (R Z5970 u16 16) u80 80),Z1447,Z1447⟩,⟨Z2242,Z7022,Z2242,Z2242⟩⟩,⟨⟨Z267,Z3542,Z267,Z267⟩,⟨Z996,Z5198,Z996,Z996⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6294 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2363 109),Z7282,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3767,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1149,Z5383,Z1149,Z1149⟩,⟨Z1834,Z6594,Z1834,Z1834⟩,⟨Z2575,(R (R Z7440 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z547,Z4804,Z547,Z547⟩,⟨Z1344,(R (R Z5648 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u45 Z2084 45),(R Z6820 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z7526,Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z159,Z3339,Z159,Z159⟩,⟨Z883,Z5063,Z883,Z883⟩,⟨(R u29 Z1477 29),Z6046,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,(R (R Z7077 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨Z289,Z3589,Z289,Z289⟩,⟨Z1019,Z5270,Z1019,Z1019⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6354 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2435,Z7323,Z2435,Z2435⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨Z1194,Z5434,Z1194,Z1194⟩,⟨(R Z1866 u104 104),Z6735,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2613 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z567,(R (R Z4855 u56 56) u120 120),Z567,Z567⟩,⟨Z1360,(R (R Z5699 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2158,Z6843,Z2158,Z2158⟩,⟨Z2965,(R Z7577 u88 88),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3041,(R Z7646 u88 88),(R u1 Z36 1)⟩,⟨Z605,(R (R Z4918 u60 60) u124 124),Z605,Z605⟩,⟨Z1400,Z5768,Z1400,Z1400⟩,⟨Z2191,Z6912,Z2191,Z2191⟩⟩,⟨⟨Z183,Z3434,Z183,Z183⟩,⟨Z941,Z5100,Z941,Z941⟩,⟨(R u29 Z1507 29),Z6130,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z7164,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z328,Z3649,Z328,Z328⟩,⟨(R u93 Z1088 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1763 u97 97),Z6446,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2507 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z499,Z4751,Z499,Z499⟩,⟨(R Z1227 u56 56),(R (R Z5496 u60 60) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1960,(R (R Z6783 u16 16) u80 80),Z1960,Z1960⟩,⟨Z2681,(R (R Z7486 u16 16) u80 80),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3207 u125 125),Z7719,(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4964,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1421,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z1421,Z1421⟩,⟨Z2224,Z6953,Z2224,Z2224⟩⟩,⟨⟨(R u65 Z227 65),Z3495,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z983 u81 81),Z5155,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u29 Z1554 29),Z6210,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z7218,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u40 Z357 40),Z3733,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1131,Z5352,Z1131,Z1131⟩,⟨Z1822,Z6530,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z522,Z4787,Z522,Z522⟩,⟨Z1316,Z5587,Z1316,Z1316⟩,⟨(R u39 Z1996 39),Z6803,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2769,(R Z7508 u88 88),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3294 127),Z7782,(R u65 Z116 65)⟩,⟨Z742,(R (R Z5025 u56 56) u120 120),Z742,Z742⟩,⟨Z1456,Z5986,Z1456,Z1456⟩,⟨Z2249,Z7039,Z2249,Z2249⟩⟩,⟨⟨Z273,Z3550,Z273,Z273⟩,⟨Z1000,(R (R Z5218 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1606,(R (R Z6310 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u45 Z2383 45),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1158,(R (R Z5399 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1838,Z6658,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z554,Z4816,Z554,Z554⟩,⟨Z1348,Z5661,Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z6825 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z163,Z3355,Z163,Z163⟩,⟨(R Z906 u17 17),Z5071,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1486 93),Z6062,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2277,(R (R Z7081 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z293,Z3614,Z293,Z293⟩,⟨Z1029,Z5275,Z1029,Z1029⟩,⟨Z1729,Z6374,Z1729,Z1729⟩,⟨(R Z2458 u16 16),Z7344,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R Z1198 u88 88),(R (R Z5451 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1870 u104 104),Z6743,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2617 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z574,Z4862,Z574,Z574⟩,⟨Z1369,(R (R Z5713 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2170,Z6851,Z2170,Z2170⟩,⟨Z2978,Z7587,Z2978,Z2978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2991,Z7612,(R u1 Z9 1)⟩,⟨Z585,(R (R Z4885 u56 56) u120 120),Z585,Z585⟩,⟨Z1384,(R (R Z5734 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2178,Z6865,Z2178,Z2178⟩⟩,⟨⟨Z172,Z3373,Z172,Z172⟩,⟨Z923,Z5079,Z923,Z923⟩,⟨(R u93 Z1493 93),Z6086,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2289 u124 124),Z7103,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z298,Z3619,Z298,Z298⟩,⟨(R Z1037 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1749,Z6394,Z1749,Z1749⟩,⟨(R Z2484 u80 80),Z7387,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z483,Z3879,Z483,Z483⟩,⟨Z1204,Z5464,Z1204,Z1204⟩,⟨(R u109 Z1906 109),Z6758,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2652 u60 60),(R (R Z7474 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3049 u124 124),(R Z7667 u88 88),(R u1 Z41 1)⟩,⟨(R Z613 u80 80),Z4941,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1408,(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),Z1408,Z1408⟩,⟨Z2209,(R (R Z6936 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z188,Z3456,Z188,Z188⟩,⟨(R Z959 u17 17),Z5127,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1528 93),Z6158,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z340,Z3694,Z340,Z340⟩,⟨Z1099,Z5334,Z1099,Z1099⟩,⟨Z1800,(R Z6470 u88 88),Z1800,Z1800⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7414 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z504,(R (R Z4764 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1281 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1971 u104 104),(R (R Z6789 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2719 113),Z7494,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3246 127),Z7748,Z88⟩,⟨(R Z693 u16 16),(R (R Z4988 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1437 u60 60),(R (R Z5860 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2235,(R Z6977 u88 88),Z2235,Z2235⟩⟩,⟨⟨Z247,Z3503,Z247,Z247⟩,⟨Z989,(R (R Z5179 u56 56) u120 120),Z989,Z989⟩,⟨(R u29 Z1567 29),(R Z6246 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z7252,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u40 Z366 40),Z3756,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1142 u88 88),Z5368,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1827,Z6558,Z1827,Z1827⟩,⟨(R u113 Z2553 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z539,(R (R Z4795 u56 56) u120 120),Z539,Z539⟩,⟨Z1328,Z5610,Z1328,Z1328⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6809,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨Z2780,Z7513,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,Z7819,(R u65 Z127 65)⟩,⟨Z767,(R (R Z5047 u56 56) u120 120),Z767,Z767⟩,⟨(R Z1464 u124 124),Z6014,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2260,(R (R Z7069 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z282,Z3569,Z282,Z282⟩,⟨Z1005,Z5237,Z1005,Z1005⟩,⟨(R Z1630 u16 16),(R (R Z6334 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7301 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1172,(R (R Z5413 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1853,Z6694,Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z559,Z4827,Z559,Z559⟩,⟨Z1353,(R (R Z5676 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R Z7568 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2995 u124 124),(R Z7633 u88 88),(R u65 Z20 65)⟩,⟨(R Z591 u16 16),(R (R Z4895 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1390,(R (R Z5740 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2183,Z6873,Z2183,Z2183⟩⟩,⟨⟨Z176,Z3410,Z176,Z176⟩,⟨Z928,(R (R Z5085 u60 60) u124 124),Z928,Z928⟩,⟨Z1500,Z6102,Z1500,Z1500⟩,⟨(R Z2294 u124 124),(R Z7113 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u39 Z309 39),Z3635,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1042,(R (R Z5310 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1754,Z6410,Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z489,Z4736,Z489,Z489⟩,⟨Z1212,Z5474,Z1212,Z1212⟩,⟨(R u40 Z1925 40),Z6772,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2670,(R (R Z7478 u16 16) u80 80),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3181,(R Z7678 u88 88),(R u1 Z45 1)⟩,⟨(R Z617 u80 80),(R (R Z4948 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1412,(R (R Z5803 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2213,(R (R Z6942 u16 16) u80 80),Z2213,Z2213⟩⟩,⟨⟨Z192,Z3463,Z192,Z192⟩,⟨Z968,Z5142,Z968,Z968⟩,⟨(R u93 Z1532 93),Z6178,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3715,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1108,Z5338,Z1108,Z1108⟩,⟨(R (R Z1814 u97 97) u103 103),Z6494,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z508,Z4770,Z508,Z508⟩,⟨(R u93 Z1293 93),Z5552,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6793,Z1975,Z1975⟩,⟨Z2734,Z7500,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 (R Z3259 u125 125) 127),Z7758,(R u1 Z92 1)⟩,⟨Z715,(R (R Z4999 u60 60) u124 124),Z715,Z715⟩,⟨Z1442,Z5954,Z1442,Z1442⟩,⟨Z2239,Z6996,Z2239,Z2239⟩⟩,⟨⟨Z263,Z3531,Z263,Z263⟩,⟨Z993,(R (R Z5188 u56 56) u120 120),Z993,Z993⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6270,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2360 109),Z7262,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3762,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1146,Z5376,Z1146,Z1146⟩,⟨(R u40 Z1831 40),Z6578,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2557 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z544,Z4801,Z544,Z544⟩,⟨Z1337,(R (R Z5621 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u40 Z2048 40),Z6815,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2784 u120 120),Z7519,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z3328,Z7842,Z139⟩,⟨(R Z773 u80 80),(R (R Z5054 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1470 29),Z6034,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2267 u60 60),(R (R Z7073 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z286,Z3581,Z286,Z286⟩,⟨Z1009,Z5261,Z1009,Z1009⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6343 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7306 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1191,Z5426,Z1191,Z1191⟩,⟨Z1860,Z6726,Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z563,Z4840,Z563,Z563⟩,⟨Z1357,Z5691,Z1357,Z1357⟩,⟨Z2151,Z6839,Z2151,Z2151⟩,⟨(R Z2942 u125 125),(R Z7573 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3023 u60 60),(R Z7638 u88 88),(R u65 Z28 65)⟩,⟨Z599,Z4909,Z599,Z599⟩,⟨Z1394,(R (R Z5748 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2187,Z6882,Z2187,Z2187⟩⟩,⟨⟨Z180,Z3424,Z180,Z180⟩,⟨(R Z933 u81 81),Z5095,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1504 29),Z6118,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2304 45),Z7124,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z317,Z3642,Z317,Z317⟩,⟨(R u93 Z1077 93),Z5318,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1760 u97 97),Z6434,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2499 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z496,Z4741,Z496,Z496⟩,⟨Z1222,(R (R Z5491 u60 60) u124 124),Z1222,Z1222⟩,⟨Z1943,(R (R Z6780 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R (R Z7482 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3202,Z7694,(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4957,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1416,(R (R Z5814 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2219,Z6948,Z2219,Z2219⟩⟩,⟨⟨Z218,Z3489,Z218,Z218⟩,⟨Z972,Z5148,Z972,Z972⟩,⟨(R u93 Z1536 93),Z6194,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),(R (R Z7201 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z353,Z3726,Z353,Z353⟩,⟨Z1119,Z5345,Z1119,Z1119⟩,⟨(R u40 Z1819 40),Z6515,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2529 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z512,(R (R Z4781 u60 60) u124 124),Z512,Z512⟩,⟨Z1309,(R (R Z5578 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6799,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R Z2757 u56 56),(R Z7505 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3264,Z7778,(R u1 Z103 1)⟩,⟨(R Z721 u80 80),(R (R Z5017 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1450,Z5974,Z1450,Z1450⟩,⟨Z2243,Z7026,Z2243,Z2243⟩⟩,⟨⟨Z268,Z3545,Z268,Z268⟩,⟨Z997,Z5201,Z997,Z997⟩,⟨(R u93 Z1593 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z7284,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3773,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1151,Z5384,Z1151,Z1151⟩,⟨(R u40 Z1835 40),Z6598,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2576 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z548,(R (R Z4809 u56 56) u120 120),Z548,Z548⟩,⟨Z1345,Z5654,Z1345,Z1345⟩,⟨(R u45 Z2090 45),(R Z6822 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 Z2828 127),Z7532,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨Z160,Z3351,Z160,Z160⟩,⟨Z894,Z5066,Z894,Z894⟩,⟨(R u29 Z1483 29),Z6050,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2272,(R (R Z7078 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z290,Z3591,Z290,Z290⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨(R (R Z1657 u80 80) u88 88),Z6358,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u40 Z2440 40),Z7325,(R u40 Z2440 40),(R u40 Z2440 40)⟩⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,⟨(R Z1195 u88 88),(R (R Z5439 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1867 u104 104),(R Z6736 u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2614 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z568,(R (R Z4856 u60 60) u124 124),Z568,Z568⟩,⟨Z1362,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z1362,Z1362⟩,⟨Z2159,Z6847,Z2159,Z2159⟩,⟨(R Z2969 u60 60),Z7579,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u127 Z3042 127),(R Z7647 u88 88),(R u1 Z37 1)⟩,⟨Z606,(R (R Z4933 u56 56) u120 120),Z606,Z606⟩,⟨Z1401,(R (R Z5771 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2194,(R (R Z6932 u16 16) u80 80),Z2194,Z2194⟩⟩,⟨⟨Z184,Z3437,Z184,Z184⟩,⟨Z953,Z5108,Z953,Z953⟩,⟨(R u29 Z1508 29),Z6134,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z329,Z3651,Z329,Z329⟩,⟨(R Z1091 u81 81),Z5325,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1765,(R Z6450 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z500,Z4752,Z500,Z500⟩,⟨Z1254,(R (R Z5500 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1967,(R (R Z6784 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R (R Z7488 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3208 u125 125),Z7734,(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4967,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1424,(R (R Z5848 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2225,Z6954,Z2225,Z2225⟩⟩,⟨⟨(R u65 Z232 65),Z3496,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z984 u81 81),(R (R Z5161 u56 56) u120 120),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1555 29),Z6218,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R Z7227 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z359,Z3737,Z359,Z359⟩,⟨Z1138,Z5357,Z1138,Z1138⟩,⟨(R u40 Z1823 40),Z6534,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2549 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z524,Z4788,Z524,Z524⟩,⟨Z1321,(R (R Z5595 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6805,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2770,(R Z7509 u88 88),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3300 127),Z7784,(R u65 Z117 65)⟩,⟨(R Z745 u16 16),Z5036,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1460,Z5990,Z1460,Z1460⟩,⟨Z2251,Z7050,Z2251,Z2251⟩⟩,⟨⟨Z275,Z3555,Z275,Z275⟩,⟨Z1001,(R (R Z5219 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1624,(R (R Z6314 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3797,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1160,(R (R Z5400 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1846,Z6662,Z1846,Z1846⟩,⟨(R u49 Z2586 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z555,Z4817,Z555,Z555⟩,⟨Z1349,Z5666,Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R Z6826 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z7552,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨Z164,Z3357,Z164,Z164⟩,⟨(R Z907 u17 17),Z5074,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1487 93),Z6066,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2279,(R Z7083 u88 88),Z2279,Z2279⟩⟩,⟨⟨Z294,Z3615,Z294,Z294⟩,⟨Z1030,(R (R Z5281 u56 56) u120 120),Z1030,Z1030⟩,⟨(R Z1733 u33 33),Z6378,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2467,Z7363,Z2467,Z2467⟩⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,⟨(R Z1199 u88 88),Z5452,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1871,(R (R Z6749 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2628,(R (R Z7470 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z575,(R (R Z4864 u56 56) u120 120),Z575,Z575⟩,⟨Z1380,(R (R Z5714 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2171,Z6852,Z2171,Z2171⟩,⟨Z2979,Z7588,Z2979,Z2979⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z2992,Z7618,(R u1 Z12 1)⟩,⟨(R Z587 u16 16),(R (R Z4886 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R (R Z5735 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2179,Z6868,Z2179,Z2179⟩⟩,⟨⟨Z173,Z3375,Z173,Z173⟩,⟨Z924,Z5081,Z924,Z924⟩,⟨(R u93 Z1494 93),Z6090,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2291 u124 124),(R Z7107 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z299,Z3620,Z299,Z299⟩,⟨(R Z1038 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1750,Z6398,Z1750,Z1750⟩,⟨(R (R Z2485 u80 80) u104 104),Z7391,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨Z1206,Z5466,Z1206,Z1206⟩,⟨(R u109 Z1917 109),(R (R Z6764 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7475 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 (R u29 Z3115 29) 45),(R Z7671 u88 88),(R u1 Z42 1)⟩,⟨(R Z614 u80 80),Z4942,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1409,(R (R Z5784 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2210,(R (R Z6937 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z189,Z3458,Z189,Z189⟩,⟨(R Z960 u17 17),(R (R Z5135 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1529 93),Z6162,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,⟨Z1101,Z5335,Z1101,Z1101⟩,⟨Z1801,(R Z6478 u88 88),Z1801,Z1801⟩,⟨Z2522,(R (R Z7416 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z505,(R (R Z4765 u60 60) u124 124),Z505,Z505⟩,⟨(R u93 Z1286 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1972 u104 104),(R (R Z6790 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2720 113),Z7495,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3254 127),Z7750,(R u1 Z89 1)⟩,⟨(R Z694 u16 16),Z4991,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1439 u60 60),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2236,Z6982,Z2236,Z2236⟩⟩,⟨⟨Z255,Z3505,Z255,Z255⟩,⟨Z990,(R (R Z5180 u60 60) u124 124),Z990,Z990⟩,⟨(R u93 Z1580 93),Z6254,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z7254,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u40 Z369 40),Z3758,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1143 u88 88),(R (R Z5369 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1828,Z6562,Z1828,Z1828⟩,⟨(R u113 Z2554 113),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z541,(R (R Z4796 u60 60) u124 124),Z541,Z541⟩,⟨Z1330,Z5611,Z1330,Z1330⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6811,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R Z2781 u120 120),Z7516,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3320,Z7822,(R u65 Z128 65)⟩,⟨Z768,(R (R Z5048 u60 60) u124 124),Z768,Z768⟩,⟨(R Z1465 u124 124),Z6018,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2263 u60 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z283,Z3572,Z283,Z283⟩,⟨Z1006,(R (R Z5244 u60 60) u124 124),Z1006,Z1006⟩,⟨(R Z1631 u16 16),(R (R Z6338 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 Z2409 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1186,(R (R Z5415 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1854,(R (R Z6716 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,(R (R Z4835 u60 60) u124 124),Z560,Z560⟩,⟨Z1354,(R (R Z5677 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2138,Z6833,Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R Z7569 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2996 u124 124),(R Z7634 u88 88),(R u65 Z21 65)⟩,⟨Z593,(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),Z593,Z593⟩,⟨Z1391,(R (R Z5743 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2184,Z6874,Z2184,Z2184⟩⟩,⟨⟨Z177,Z3413,Z177,Z177⟩,⟨(R Z930 u81 81),Z5090,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1501 29),Z6106,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),(R Z7114 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3637,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1044 29),Z5313,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z6414,Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z491,Z4737,Z491,Z491⟩,⟨Z1213,(R (R Z5477 u56 56) u120 120),Z1213,Z1213⟩,⟨(R u40 Z1936 40),Z6774,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7479 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3182,Z7688,(R u65 Z62 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4949 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,(R (R Z5807 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2214,(R (R Z6943 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z193,Z3464,Z193,Z193⟩,⟨Z969,(R (R Z5144 u56 56) u120 120),Z969,Z969⟩,⟨(R u93 Z1533 93),Z6182,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7197 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z350 u103 103),Z3716,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1111,Z5340,Z1111,Z1111⟩,⟨(R Z1815 u97 97),Z6498,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2526 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z509,Z4773,Z509,Z509⟩,⟨(R u93 Z1299 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1976 u104 104),(R Z6794 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2743,(R Z7501 u88 88),Z2743,Z2743⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 (R Z3260 u125 125) 127),Z7760,(R u1 Z99 1)⟩,⟨(R Z718 u80 80),(R (R Z5008 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1444,Z5958,Z1444,Z1444⟩,⟨Z2240,Z6998,Z2240,Z2240⟩⟩,⟨⟨Z264,Z3536,Z264,Z264⟩,⟨Z994,(R (R Z5190 u60 60) u124 124),Z994,Z994⟩,⟨(R u93 Z1590 93),Z6278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z7278,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3763,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1147 u88 88),(R (R Z5378 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1832,Z6586,Z1832,Z1832⟩,⟨(R u113 Z2558 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z545,Z4802,Z545,Z545⟩,⟨Z1341,(R (R Z5644 u60 60) u124 124),Z1341,Z1341⟩,⟨(R (R u40 Z2056 40) u56 56),Z6817,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨Z2785,Z7522,Z2785,Z2785⟩⟩⟩,⟨⟨⟨Z141,Z3333,Z141,Z141⟩,⟨(R Z774 u80 80),Z5057,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),Z6038,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2268 u60 60),(R (R Z7075 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z287,Z3582,Z287,Z287⟩,⟨Z1017,(R (R Z5264 u56 56) u120 120),Z1017,Z1017⟩,⟨(R Z1654 u88 88),(R (R Z6346 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2421 109),(R Z7308 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1192,(R (R Z5428 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1864,Z6729,Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z564,(R (R Z4846 u60 60) u124 124),Z564,Z564⟩,⟨Z1358,(R (R Z5694 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2152,Z6841,Z2152,Z2152⟩,⟨Z2946,(R Z7574 u88 88),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u127 Z3037 127),(R Z7639 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z600,Z4911,Z600,Z600⟩,⟨Z1395,(R (R Z5750 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2188,Z6883,Z2188,Z2188⟩⟩,⟨⟨Z181,Z3427,Z181,Z181⟩,⟨(R Z934 u81 81),(R (R Z5098 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1505 29),(R Z6122 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2308 45),Z7136,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3644,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1082 93),Z5322,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1761 u97 97),Z6438,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7406 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z497,Z4745,Z497,Z497⟩,⟨(R Z1224 u56 56),Z5492,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1956,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1956,Z1956⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7484 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3205 u125 125),Z7698,(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4962 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1418,(R (R Z5840 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2222,Z6949,Z2222,Z2222⟩⟩,⟨⟨(R u65 Z221 65),Z3491,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z979,Z5150,Z979,Z979⟩,⟨Z1552,Z6198,Z1552,Z1552⟩,⟨(R u45 Z2333 45),(R Z7203 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z354,Z3729,Z354,Z354⟩,⟨Z1127,Z5347,Z1127,Z1127⟩,⟨Z1820,Z6518,Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z518,Z4784,Z518,Z518⟩,⟨Z1310,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1310,Z1310⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6800,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2759,(R Z7506 u88 88),Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3280,Z7779,(R u1 Z104 1)⟩,⟨Z722,(R (R Z5018 u60 60) u124 124),Z722,Z722⟩,⟨Z1451,Z5978,Z1451,Z1451⟩,⟨Z2246,Z7028,Z2246,Z2246⟩⟩,⟨⟨Z269,Z3546,Z269,Z269⟩,⟨Z998,Z5202,Z998,Z998⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2365 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3793,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1154,(R (R Z5386 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u40 Z1836 40),Z6630,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2577 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z550,(R (R Z4810 u60 60) u124 124),Z550,Z550⟩,⟨Z1346,(R (R Z5659 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u109 Z2110 109),(R Z6823 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2831 127),Z7533,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨Z161,Z3352,Z161,Z161⟩,⟨(R Z904 u17 17),(R (R Z5069 u56 56) u120 120),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1484 93),(R Z6054 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,(R (R Z7079 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z291,Z3595,Z291,Z291⟩,⟨Z1024,(R (R Z5273 u56 56) u120 120),Z1024,Z1024⟩,⟨(R (R Z1658 u80 80) u88 88),Z6362,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u40 Z2446 40),(R Z7336 u88 88),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z470,Z3868,Z470,Z470⟩,⟨(R Z1196 u88 88),Z5443,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1868,Z6737,Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z569,Z4857,Z569,Z569⟩,⟨Z1365,(R (R Z5705 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2164,Z6849,Z2164,Z2164⟩,⟨(R Z2970 u60 60),Z7582,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u127 Z3043 127),(R Z7653 u88 88),(R u1 Z38 1)⟩,⟨Z607,(R (R Z4934 u60 60) u124 124),Z607,Z607⟩,⟨Z1404,(R (R Z5775 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2197,(R (R Z6933 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z185,Z3451,Z185,Z185⟩,⟨Z954,(R (R Z5111 u56 56) u120 120),Z954,Z954⟩,⟨(R u29 Z1509 29),Z6142,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z331,Z3689,Z331,Z331⟩,⟨Z1095,Z5329,Z1095,Z1095⟩,⟨(R u39 Z1770 39),(R Z6454 u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2511 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z501,Z4753,Z501,Z501⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R (R Z6786 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u113 Z2708 113),(R Z7489 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3209 u125 125),Z7735,(R u65 Z70 65)⟩,⟨Z671,Z4979,Z671,Z671⟩,⟨Z1425,(R (R Z5850 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2230,(R Z6972 u88 88),Z2230,Z2230⟩⟩,⟨⟨(R u65 Z233 65),Z3498,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z985 u81 81),(R (R Z5174 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u29 Z1556 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z7228 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u40 Z360 40),Z3738,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1139,(R (R Z5359 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u40 Z1824 40),Z6542,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2550 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z525,Z4789,Z525,Z525⟩,⟨Z1322,Z5603,Z1322,Z1322⟩,⟨(R u40 (R u39 Z2032 39) 40),(R Z6806 u88 88),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2777,(R Z7510 u88 88),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3306,Z7786,(R u65 Z118 65)⟩,⟨(R Z746 u16 16),(R (R Z5038 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1461 u124 124),Z5994,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2253,Z7057,Z2253,Z2253⟩⟩,⟨⟨Z276,Z3563,Z276,Z276⟩,⟨Z1002,Z5220,Z1002,Z1002⟩,⟨(R Z1627 u16 16),(R (R Z6322 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2386 45),(R (R Z7297 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z429,Z3799,Z429,Z429⟩,⟨Z1167,(R (R Z5404 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1847,Z6666,Z1847,Z1847⟩,⟨(R u49 Z2587 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z556,Z4820,Z556,Z556⟩,⟨Z1350,Z5667,Z1350,Z1350⟩,⟨(R u109 Z2122 109),(R Z6828 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2902 49),Z7556,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z165,Z3359,Z165,Z165⟩,⟨(R Z908 u17 17),Z5075,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1489 93),Z6074,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2281,(R Z7095 u88 88),Z2281,Z2281⟩⟩,⟨⟨Z295,Z3616,Z295,Z295⟩,⟨Z1031,(R (R Z5282 u60 60) u124 124),Z1031,Z1031⟩,⟨(R Z1734 u33 33),Z6382,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2473,Z7379,Z2473,Z2473⟩⟩,⟨⟨Z475,Z3876,Z475,Z475⟩,⟨Z1200,(R (R Z5460 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6752 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7471 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z579,(R (R Z4865 u60 60) u124 124),Z579,Z579⟩,⟨Z1381,(R (R Z5721 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2175,Z6855,Z2175,Z2175⟩,⟨Z2982,Z7591,Z2982,Z2982⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38550 ok38550)
