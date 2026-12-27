import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 1080980466318344220) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 1130504672680280102) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 1153002877057794068) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 92918464454791) (lf 131954482479132) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125901) (lf 105564391079976) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716473473078755400) (lf 127550328799259) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084186217) (lf 9003083047152732979222) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5435957263) (lf 1080976071694614604) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866671304) (lf 74772159954952) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056435) (lf 16509747268) (lf 2056435) (lf 2056435))) (node (node (lf 172041) (lf 9298077826646756917264) (lf 172041) (lf 172041)) (node (lf 12685058221) (lf 10402988040) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 8707836057283482812428) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 1098987168514752580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 92369580261406) (lf 127005875314855) (lf 127005875314855)) (node (lf 127557845983430) (lf 2056260) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943819) (lf 9003056024455457079316) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 1008913529518686238) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 139649252048936) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 81372987424776) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 7305739405685070168100) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 117660629778496) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 1062924286098538504) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023792239) (lf 129756868477016) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1946329101) (lf 918821190502694940) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 10403020812) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 127552879132686) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 1153055653616320580) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 8855301933377975222302) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 16846340214) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 101165136543766) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552868493) (lf 1008913530458210348) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 8855392013067104190508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 675614716265152520) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 127554489745446) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 116560313360516) (lf 7379409277394614468624) (lf 116560313360516) (lf 116560313360516)) (node (lf 499755) (lf 8265096220299510841420) (lf 499755) (lf 499755)) (node (lf 1135030266232471756) (lf 7305577262904345001996) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70927023611969) (lf 140753998184566) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 794655) (lf 1080958476085461020) (lf 794655) (lf 794655)) (node (lf 565315) (lf 698140415546802196) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 6789140490831622602772) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1098997064119550032) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 138549069316126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040648847) (lf 127553751547972) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 1062931982679834646) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 1008913531800387648) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 108860778528776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 12348588088) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003734659206) (lf 7822230214356251344912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1400987) (lf 138552693194836) (lf 1400987) (lf 1400987)) (node (lf 6510288977) (lf 127552744914956) (lf 6510288977) (lf 6510288977)) (node (lf 1157564758318907584) (lf 1071957873766563896) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1351843) (lf 12214255644) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 137998776172566) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 135249863294996) (lf 16040911047) (lf 16040911047)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 15033171996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745221) (lf 91269867634726) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789159081) (lf 9002902902068126203924) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110510650499205) (lf 138549404860444) (lf 110510650499205) (lf 110510650499205)) (node (lf 846771849111306380) (lf 109962437656616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553901350691461164236816) (lf 1130531064315183192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111225898279995991999184976) (lf 8707610890496253411364) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5435957257) (lf 13691805772) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 9371909859828724056118) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 1098953083654275080) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658419804) (lf 127556637229126) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5972860937) (lf 117657408552976) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 137997836648456) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 81373390077966) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 127550328799300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 8264916051025648255006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127557845983368) (lf 2056272) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129722466349) (lf 9003083046053221351444) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 7527082324569524437036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 666607517010395144) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662515) (lf 8781478931584518651940) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 138551351017536) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 8560262102494514708488) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953199) (lf 130857453863016) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105014031999119) (lf 10603446300) (lf 105014031999119) (lf 105014031999119)) (node (lf 9371810785588483047582) (lf 891797947766325260) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852630117) (lf 891790796914212878) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 1071965570347958342) (lf 3359031) (lf 3359031)))) (node (node (node (lf 738671712145571973) (lf 878288798419763216) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 101716168335525) (lf 7896125284738862252062) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 1130512370469748792) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 127553416003606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046280383705464964) (lf 1144021519279570988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864341) (lf 9298167914032467279916) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 9002686722688942260232) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 140748629475366) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691241495) (lf 7895963147455695224848) (lf 3691241495) (lf 3691241495)) (node (lf 1564861) (lf 8855446073854818779212) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 82472767504396) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002337) (lf 1044936275599589432) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 237585) (lf 954858784151683100) (lf 237585) (lf 237585)) (node (lf 1728707) (lf 16845537300) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 1108013059601662032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134610055) (lf 107212987154460) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 9297933724652820332584) (lf 3154485291) (lf 3154485291)) (node (lf 130855441318030) (lf 140754333728836) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194287) (lf 8560181045397803286550) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480971) (lf 13087801408) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 9298077846437966217268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 129751499767816) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 129754720993336) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386419851398) (lf 7379562399781945344016) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 141302345474265) (lf 828739301813977100) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227907) (lf 8560262128882793775160) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 963875879145439260) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777927) (lf 1044920335768289302) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 8560117993903508357140) (lf 15503777959) (lf 15503777959)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1144046255204073500) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 1071947981182058534) (lf 48933703852041) (lf 48933703852041)) (node (lf 1049465172316979368) (lf 1062930883168305172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900799099506311300) (lf 878296495940796446) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 112161460944936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1130534363923857512) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 11006509092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724123619464) (lf 1144026468625399884) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 7969885227341442498568) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 14496235600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 729145) (lf 131951059927056) (lf 729145) (lf 729145)) (node (lf 8523341871) (lf 137997836746760) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 90169483231246) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 135247849717828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 7822230222052832739358) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 16846225512) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 738672806824542230) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42333143965709) (lf 774711505823563816) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716114) (lf 9002677715489687502856) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9224480056519836713138) (lf 1044925280483311652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 783705503086903312) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974313) (lf 9371864833728054919240) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241755165) (lf 9003056017858387312648) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 130857722298476) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459918) (lf 918826688060915740) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744825) (lf 1130522263121756172) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 675621312529612820) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 8560262136579375169606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 878307490117713936) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 116558836432926) (lf 128105521160359) (lf 128105521160359)) (node (lf 129756131049612) (lf 1130537659237564472) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298226494919463764140) (lf 135249997512726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 1080962877555081268) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 9372080991117006307372) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 8707601867903835865096) (lf 122610110881991) (lf 122610110881991)) (node (lf 9298262528114529304756) (lf 972868784883269670) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84023517546408279781031942) (lf 8264916043329066860560) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056381) (lf 9372026965513663807564) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 90169349013516) (lf 1827031) (lf 1827031)) (node (lf 141304358772929) (lf 1153022668267094072) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6509797393) (lf 900818886352863260) (lf 6509797393) (lf 6509797393)) (node (lf 97926681079912863791333380) (lf 1130512368053829652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 101165002326036) (lf 7986798663) (lf 7986798663)) (node (lf 3424585) (lf 1099009158747635792) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 98966985670684) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 7822230227550390878248) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395977) (lf 1044943975603830854) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 1044917583902015510) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745353871) (lf 1080973874818842696) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565960) (lf 140746616209416) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280234678) (lf 140749837434936) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3825393685) (lf 9371810759746200797200) (lf 3825393685) (lf 3825393685)) (node (lf 4094074909) (lf 138554572243056) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 9445561705045130936332) (lf 140752589668572) (lf 140752589668572)) (node (lf 3514795) (lf 9003056044246666379320) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608610) (lf 918844280247222300) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964805) (lf 11007123492) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 9076626827968315326484) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3162487) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 7084306415907579953182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 1153059504457252902) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 8560262109091584475156) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294115631236) (lf 900806791724818462) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11142328842320922066958) (lf 123156577386536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8929188018558074372242) (lf 76974940848136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124990184) (lf 130852890460196) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 9076689871766028861448) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 16375513168) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253979) (lf 756691601501437980) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1130537656016338952) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 7969732108252646506510) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 1108004263508508740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 8855256897381701435422) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 16846274670) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823949) (lf 8781388851895389683734) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95117487743115) (lf 11275624488) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 8855337969871575646252) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 82472499068936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798452) (lf 101166210285606) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 116558232961156) (lf 1008885487810871312) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717040857256) (lf 131954818023496) (lf 101717040857256) (lf 101717040857256)) (node (lf 16980386013) (lf 78074720927756) (lf 16980386013) (lf 16980386013)) (node (lf 70927023841393) (lf 134156391448686) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 4362330141) (lf 1144006672784883740) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620231151800) (lf 10403037198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 9002686729286012026900) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 9076843028238220197958) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 1008895936393117712) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 123155906297886) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040681671) (lf 10402529348) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 891795194289618966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 900827140072210486) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 747672310303211528) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086116386390102) (lf 1044926379995037734) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615985488007) (lf 9371720687753653223440) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 8265105231896812109908) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 9395798028) (lf 1826975) (lf 1826975)) (node (lf 141303419248833) (lf 9445624779629170049080) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 794689) (lf 12080021532) (lf 794689) (lf 794689)) (node (lf 12027736542807803314182) (lf 1130494776001740822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3178833))) (node (node (node (lf 2751602697) (lf 116559171977244) (lf 2751602697) (lf 2751602697)) (node (lf 59926403915789) (lf 8264961092519480180776) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 1130537660177088582) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 8707836062781040951318) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140973581) (lf 1144024269602144328) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 8265006136212335362102) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 8560117987306438590472) (lf 123709622493385) (lf 123709622493385)) (node (lf 1024123) (lf 15570108484) (lf 1024123) (lf 1024123))) (node (node (lf 729111) (lf 7822338300747308433424) (lf 729111) (lf 729111)) (node (lf 8389107741) (lf 698139315229851656) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 972854491232206860) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 108857020432452) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552453) (lf 1080976068271767580) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874311) (lf 90170355908644) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960348811304) (lf 972858889278619668) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 14227767324) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 137999849914406) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388489) (lf 891794095449096212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110510650499207) (lf 1335324) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884133) (lf 7527172394363048755240) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396644407632368042000) (lf 127553751547984) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722695761) (lf 91270471270436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957193) (lf 1080976073842098252) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608356753915930) (lf 972852292208853000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 17180917828) (lf 2056427) (lf 2056427))) (node (node (lf 466965) (lf 9371864802941729341456) (lf 466965) (lf 466965)) (node (lf 16980091061) (lf 9127813128) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 8707908114877520871436) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 1107994367903711300) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 9371702681051725103134) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303624) (lf 13288824902) (lf 118760746303624) (lf 118760746303624)) (node (lf 1941613) (lf 9445777882225291624468) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 1080971123556745246) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 7379481350381815316524) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135043605) (lf 6789068426640514777096) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 7969822192339821985828) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 9371909865326282195008) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1071931485487497224) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 134154915053656) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663780156267462668) (lf 963857187447488540) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 16845471756) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 129751902421006) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 972886377069412422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 89619861569552) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 105563719991326) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 17181139072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 10066886678) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 1080971124496269356) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 7969669054559328321544) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 130853024677926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 86871082516496) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 8855392030659290234956) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 666609716033650700) (lf 8523620447) (lf 8523620447)) (node (lf 70926889525345) (lf 891813885987291192) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 4362330129) (lf 11543085084) (lf 4362330129) (lf 4362330129)) (node (lf 581699) (lf 1130493676355878932) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 7969732111551181389844) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 1108004263508508752) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 1135014318145765392) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 139648580960286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040845455) (lf 138004279394372) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 1098960780235669526) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938927759) (lf 1080971125838446656) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 7822338320538517733428) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 9127460872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 108863999754296) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191810515078) (lf 98965710602256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056363) (lf 123159664394326) (lf 2056363) (lf 2056363)) (node (lf 8657838161) (lf 129751768203276) (lf 8657838161) (lf 8657838161)) (node (lf 1157563658807279808) (lf 1098979471933440056) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1368227) (lf 900825483422728220) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 137998776270870) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 140747421515796) (lf 16040911015) (lf 16040911015)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1135030259721961500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 137999850012710) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 9445624759837960749076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110512261111941) (lf 138551552344092) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 9298059825442386935848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1130533263338471512) (lf 5839167571) (lf 5839167571)) (node (lf 13577380161132323242088) (lf 101166076067876) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79724190736521) (lf 1135019267223158860) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 1107960283043233800) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658288700) (lf 129755660517446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5973155861) (lf 8855446040869469945872) (lf 5973155861) (lf 5973155861)) (node (lf 8523358271) (lf 891797947497889800) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 6051207674188580175886) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 129749620490308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 8855211861385427648542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 14496784472) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 6125057705276382412822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 1134996726899245086) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 7822230229749414133804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 7969660047360073564168) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880275) (lf 9002839860469435924516) (lf 16577880275) (lf 16577880275))) (node (node (lf 3557007381) (lf 16913031292) (lf 3557007381) (lf 3557007381)) (node (lf 3825639465) (lf 139650862661696) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 8707836055084459556872) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887647) (lf 134155988795496) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 855771350710796430) (lf 1134993975837704220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1130512367516958732) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 6051207677487115059220) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 1098987168514834502) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 878296495001272336) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 8855355976573503766558) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 138001057972280) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 129752439291926) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891648401546) (lf 11678277678) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987297813) (lf 9372026947921477763116) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 9076473698983914684424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 8707691956389057855526) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838725143) (lf 92368640737296) (lf 5838725143) (lf 5838725143)) (node (lf 1548467) (lf 123158993305676) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 675616914483101708) (lf 1843423) (lf 1843423)) (node (lf 141304359002305) (lf 1062950674377506872) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 532509) (lf 1008901980485435420) (lf 532509) (lf 532509)) (node (lf 46734412161093) (lf 1130504671472320532) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 747678907372978196) (lf 7986864231) (lf 7986864231)) (node (lf 3260743) (lf 1071986461069115472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 92369915805724) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 7379481348182792060968) (lf 11745468587) (lf 11745468587)) (node (lf 130856783528078) (lf 108862053679174) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040943791) (lf 8707754997987748134934) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1135014321366990912) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 8265096207105371308084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 130851011411976) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 130854232637496) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551422750854) (lf 7527136352371890192400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 131956428636256) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 828739302619283468) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3318163) (lf 9076770962947600744504) (lf 3318163) (lf 3318163))) (node (node (lf 29140078338053) (lf 1008911876090232860) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486466154191170060422) (lf 1130538756467507222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 8707691946493453205524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 16912449564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110232232) (lf 1098959680724140052) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7379454313395251101828) (lf 810737553727979550) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763625100) (lf 9298077839840896450600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 1130537662458789992) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 118758262374436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731948684) (lf 14228414548) (lf 9731948684) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 8560181037701221892104) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 15570108496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5973155849) (lf 9298239956233342550032) (lf 5973155849) (lf 5973155849)) (node (lf 8523341855) (lf 1130522262853320712) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 6789140487533087719438) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1044953867785797700) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 8264952079822667284510) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 15838961772) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 7305649325995941199894) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 918826693899681832) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 9297978762848117375020) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217428) (lf 9076464691784659927048) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2007157) (lf 9002983975657512042532) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 810727101253779472) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719529) (lf 116561655005256) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369885) (lf 9076842994153359736840) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 134156257230956) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140077751713934) (lf 954855485616750620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 1044920335097200652) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 675621313334919188) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 9002983994349209714758) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 918841536031588368) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 8855401012569777553438) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097464460) (lf 1130538758749208632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 140747555733526) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961376916589078724614) (lf 12080930868) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973740181) (lf 8264961095818015064110) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 91268592222216) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041811574325428) (lf 1044926379994939430) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100615985488019) (lf 8855211853688846254096) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 138552156323916) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 91268860657676) (lf 17114587351) (lf 17114587351)) (node (lf 141304224686305) (lf 891813886658396216) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6510092317) (lf 918833285130780700) (lf 6510092317) (lf 6510092317)) (node (lf 97926681115941660810297348) (lf 1098963531162615828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 9932668948) (lf 7986798631) (lf 7986798631)) (node (lf 3440973) (lf 1153055653616320592) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13356032135) (lf 105564055535644) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 98967321215016) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418185) (lf 1130531063107223622) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 1062931982679932950) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6420178585566483398790) (lf 13423108168) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 9298239976024551850036) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 828737102790721544) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 13288128580) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972877333) (lf 7527172381168909221904) (lf 5972877333) (lf 5972877333)) (node (lf 8389107765) (lf 139654083887216) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668568) (lf 972854491232108556) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178761) (lf 9445777902016500924472) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 954873077803057180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 11006861348) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040680) (lf 9445561709443177447444) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3211639) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 7379454321087469649950) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 12349300792) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 8707836061681529323540) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 900806791725080606) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 131952670539816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 78074452492296) (lf 1744981) (lf 1744981)) (node (lf 140753663541484) (lf 134151425392676) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9371864829330008408128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 9445624753240890982408) (lf 1728667) (lf 1728667)) (node (lf 9445872513899808129212) (lf 16509747280) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302683) (lf 774706000279355420) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 1130538755527983112) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 101164599672846) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 1062977062656868420) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 100066161770526) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 16375832692) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 91269531746326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112709673787531) (lf 1134999476013858856) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854716052) (lf 6789077433839769534472) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13724936101522781667380) (lf 11140628518) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 116560313360530) (lf 9663905808) (lf 116560313360530) (lf 116560313360530)) (node (lf 105565532897448) (lf 9298239987019668127816) (lf 105565532897448) (lf 105565532897448)) (node (lf 14832804045) (lf 6051198665889813790732) (lf 14832804045) (lf 14832804045)) (node (lf 70927023841377) (lf 135255903092846) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6509813789) (lf 783720896249823260) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922748) (lf 16845488142) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 9076473705580984451092) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 9445777909713082318918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 1080971122617221136) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 9298167906335885885470) (lf 128105521160329) (lf 128105521160329)) (node (lf 13624729743) (lf 16844980292) (lf 13624729743) (lf 13624729743)) (node (lf 69826438324271) (lf 82468741349398) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731956875) (lf 12215148598) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 8707610875103090622472) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386258998) (lf 1062940778772955174) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118208171532423) (lf 7084333429808762830864) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 108861046964236) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124345056) (lf 972878680488017976) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 6510092305) (lf 1135006070465789980) (lf 6510092305) (lf 6510092305)) (node (lf 98531217821732469624815622) (lf 10403102742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3211601))) (node (node (node (lf 4899086345) (lf 123156241842204) (lf 4899086345) (lf 4899086345)) (node (lf 11068532865973856059404) (lf 100066832859176) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62127843418129) (lf 1130538759688732742) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202601) (lf 9076770944255903072278) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 44531361898509) (lf 954875284275494988) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687700) (lf 8707691939896383438856) (lf 123159866687700) (lf 123159866687700)) (node (lf 1040507) (lf 15838576708) (lf 1040507) (lf 1040507))) (node (node (lf 3825393673) (lf 8265060158517142978576) (lf 3825393673) (lf 3825393673)) (node (lf 12953559221) (lf 698140414741495816) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 1044912086343876620) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 972886377069330500) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 13690830876) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453641) (lf 1130537657895387172) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960214593576) (lf 1044916484390289428) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211625))))) (node (node (node (node (node (lf 548871) (lf 3244399) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 1135023662652096540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 891803996086911014) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 8560181044298291658772) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261111943) (lf 548892) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739076749) (lf 7896107275837910876200) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226405969936) (lf 138004279394384) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 70926084186193) (lf 6789149506826970382372) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 44531361882121) (lf 13690830883) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 8855401025763917086774) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 1044909887320522760) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 13288210502) (lf 2072701) (lf 2072701))) (node (node (lf 729109) (lf 116557896908816) (lf 729109) (lf 729109)) (node (lf 16980091053) (lf 16845438984) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 9445795892225754628108) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1153030364848504900) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 6641602572536254922782) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325832) (lf 16845946950) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930637) (lf 9003074038853966594068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 10940039198) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 666607516205088776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 8560118002699601379364) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 1135039058432458864) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 123158187999296) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1098953083654373384) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186097745982) (lf 140751984918616) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 1008893184392282140) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1130504670935449612) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 140747018862606) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 1044943972181082182) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 107212047613968) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 7896107270340352737310) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 17181925504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 10066984982) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774698310208405636) (lf 11544059948) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 8855446056262632734764) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 8559964864919107715080) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 134151559610406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 6420223621556246741008) (lf 5838659603) (lf 5838659603)) (node (lf 516139) (lf 116561923440716) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 9445399575458545303564) (lf 8523604055) (lf 8523604055)) (node (lf 70926889525313) (lf 101160439021624) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6509813777) (lf 1144008871808172060) (lf 6509813777) (lf 6509813777)) (node (lf 1630403) (lf 1130494775867523092) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 8560027921910960783380) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 1062977062656868432) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 1144021517400522768) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 7527046293573482151976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130856783528134) (lf 138005084799044) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114734831) (lf 1107967979624628246) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671497359) (lf 12886237248) (lf 10671497359) (lf 10671497359)) (node (lf 6936804533563976614036) (lf 8855355988668131672116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 118756383326216) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 12348686392) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386419851410) (lf 7379517363785671557136) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056347) (lf 131955757547606) (lf 2056347) (lf 2056347)) (node (lf 106390194929471084095537232) (lf 134149814779916) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162371) (lf 1107986671322398776) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 918839882200645660) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 972862741730230294) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 828743699860488212) (lf 16577781959) (lf 16577781959)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 16107044892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1130522264866586662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 972858889278717972) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110512261177481) (lf 139648916504604) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 9371846801737359360040) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1130534362850115672) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323242064) (lf 11006410788) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 79724123619464) (lf 1135019269370642508) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669463) (lf 131953610063926) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 1152996279988027400) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672121417788) (lf 130855172161606) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 466953) (lf 123154966773776) (lf 466953) (lf 466953)) (node (lf 4228309039) (lf 1130512367248523272) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 82472901722126) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 130849266335812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 94568603549726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679563) (lf 16846094424) (lf 1679563) (lf 1679563)) (node (lf 139104396091627) (lf 90170020102166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888523) (lf 1135014319085289502) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 8855247897879028072492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 8559955857719852957704) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 9076626836764408348708) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704491029) (lf 17046986878) (lf 5704491029) (lf 5704491029)) (node (lf 4362543145) (lf 7822338331533634011208) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 9076770936559321677832) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887615) (lf 135255500439656) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999886538786652302) (lf 810740295393411100) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575993) (lf 85221547048972) (lf 8657575993) (lf 8657575993)) (node (lf 7315693605) (lf 82473304375316) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1107994367903793222) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 878300893047848976) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 112160789856286) (lf 128104447402149) (lf 128104447402149)) (node (lf 129757137707210) (lf 1130522266074546232) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 130851950936086) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 954862087988478004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 138550008840236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 9445408580458776805384) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 9076626837863919976486) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5838921751) (lf 6420241635954756255760) (lf 5838921751) (lf 5838921751)) (node (lf 1548459) (lf 9298167931624653324364) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 7305586270103599759372) (lf 17114603743) (lf 17114603743)) (node (lf 141304358904033) (lf 1098979471933341752) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 794653) (lf 11677319196) (lf 794653) (lf 794653)) (node (lf 97926681115943860034904130) (lf 85222083821588) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 8707610881700160389140) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 1099008059235991632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 94568939094044) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 7379508369780556333096) (lf 11611234443) (lf 11611234443)) (node (lf 130856783495310) (lf 138001997496390) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718439) (lf 9445624760937472376854) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480967) (lf 918844288233209928) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 9298113875234985246772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 134149546344456) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365782) (lf 134152767569976) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 188437) (lf 7822284257551779889168) (lf 188437) (lf 188437)) (node (lf 8389140541) (lf 9298240000213807661152) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095064) (lf 8560117989505461846028) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 8707908139066776682552) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 1080969471201902620) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1130494776941264932) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8781478922788425629716) (lf 1908841) (lf 1908841)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 17046683676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 1130537658029604902) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992018976014504) (lf 1107966880113098772) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 900812293645844612) (lf 864780749256523806) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1130537662727225452) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 127554355527716) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731948680) (lf 14362632278) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925158) (lf 7822338327135587500096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 8707754990291166740488) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 15838576720) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573028832359645192) (lf 138548129792016) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575607) (lf 1044920334828765192) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 738668408778031118) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1062968266563715140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 16846258284) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 7969732112650693017622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 1008898686447255592) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 9445399573259522048008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300565) (lf 9076770951952484466724) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117110136283269) (lf 900799095143366672) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703145) (lf 117661166649416) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 9445777875628221857800) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 135255768875116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253981) (lf 1008898681950502940) (lf 253981) (lf 253981)) (node (lf 106115624304824) (lf 1130531059214909452) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 7969669061156398088212) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8707908146763358076998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 954870333050617872) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 117658348077086) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472097464460) (lf 108862053597252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 828744800177422358) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879765196806) (lf 1135006073083625524) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 99517816152213) (lf 100067235512366) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 747672309497905160) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 891803991053746214) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 94567664025616) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 139651667968076) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 8560036924712169029644) (lf 14967038111) (lf 14967038111)) (node (lf 141304224686273) (lf 8560181064089500958776) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 532497) (lf 954862082686615580) (lf 532497) (lf 532497)) (node (lf 97926681115943859833552900) (lf 1130537656821645332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 108861583835156) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 9003056061838852423768) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 107215269134364) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7084369471799921393704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388905489) (lf 1130533262130511942) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 1098960780235767830) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 139650057355316) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441764553) (lf 7305739390291907379208) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050110474928310) (lf 655428) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 188425) (lf 7896107262643771342864) (lf 188425) (lf 188425)) (node (lf 4094009373) (lf 9372081028500401651824) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652184) (lf 1044912086343778316) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211529) (lf 8781713129760258621496) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414891845003001860) (lf 13422362652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 16845668388) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 891794094777991188) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 8264898036627138740254) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 16845832248) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 9002983966861419020308) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033287691) (lf 918841536971112478) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 9298239969427482083368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 5534689829625983565832) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541480) (lf 135250937036836) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 1135030262339436640) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8855392024062220468288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 972852292208951304) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 17180917840) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 810734797835190300) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1153059502443986952) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 9530114062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 1099005860212703300) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 7527136360068471586846) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 16846323828) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 747680006079299606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743109) (lf 918828892922937388) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308953267) (lf 112161729380396) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 675614715459846152) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 11140726822) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 954862087049461892) (lf 1143993478645252112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532881064) (lf 138551887888456) (lf 105565532881064) (lf 105565532881064)) (node (lf 16980353237) (lf 81373255860236) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841345) (lf 140753461313646) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 253969) (lf 918828887084204060) (lf 253969) (lf 253969)) (node (lf 140750441922744) (lf 1044920335231418382) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 9445408587055846572052) (lf 15906676901) (lf 15906676901)) (node (lf 3227973) (lf 1044953867785797712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (node (lf 828755251310133384) (lf 131951999451166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040681615) (lf 138003205521476) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 972859988790247446) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87420906365063) (lf 13087719478) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 105565196386356) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 101164197019656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 1098969576328790054) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782210711) (lf 95667175669776) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 131955623329876) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 9395896332) (lf 1843297) (lf 1843297)) (node (lf 1157564759124345024) (lf 1044936275599687736) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 303139) (lf 963870381587218460) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 16845553686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 130851816718356) (lf 15638257831) (lf 15638257831)) (lf 3244369))) (node (node (node (lf 4899282953) (lf 123158389325852) (lf 4899282953) (lf 4899282953)) (node (lf 95119232770189) (lf 8265006128515753967656) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 1153059506604736582) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 8707908120375079010326) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973577) (lf 1008918473160097827) (lf 1140973577) (lf 1140973577)) (node (lf 93696104703966975552176150) (lf 109963377180726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374647496) (lf 9076626821371245559816) (lf 119311374647496) (lf 119311374647496)) (node (lf 2072827) (lf 15972810820) (lf 2072827) (lf 2072827))) (node (node (lf 5972877321) (lf 8855355968876922372112) (lf 5972877321) (lf 5972877321)) (node (lf 12953559213) (lf 1130494775062216712) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 1062926485121794060) (lf 942183) (lf 942183)) (node (lf 3244303) (lf 1044943972181000260) (lf 3244303) (lf 3244303))) (node (node (lf 125906229469349) (lf 1135019264605519900) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 11141341222) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 1062930883168206868) (lf 132506789404873) (lf 132506789404873)) (lf 3228009))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 8412526040113757855906) (lf 14362001436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 8707754996888236507156) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92918464454789) (lf 1597468) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884109) (lf 8855337967672552390696) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396716473473078722576) (lf 138005219033168) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084153425) (lf 7969741127546529169444) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5435957261) (lf 13691543628) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 117659958689846) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 1062924286098440200) (lf 1810643) (lf 1810643)) (node (lf 70926889558125) (lf 118760544075846) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3825377289) (lf 8265105194513416765456) (lf 3825377289) (lf 3825377289)) (node (lf 1564735) (lf 85221278515208) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 6051198666989325418510) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 118753162035268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 7084324430306089467934) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874296258696) (lf 1269840) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930605) (lf 9445795896623801139220) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 7084360466799689891884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 7305577260705321746440) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 8707691955289546227748) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1135039060579942512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 131954281152576) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 1107960283043332104) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 129757942218856) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080563215) (lf 1080950779503951900) (lf 2080563215) (lf 2080563215)) (node (lf 17114325151) (lf 85221546950668) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 9076626824669780443150) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 1062958370958999622) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 734173610343907344) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378424328) (lf 109961766567966) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 100344827939107644646129676) (lf 138001057873976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 118757322850326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 1135014320024813612) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 8707538817509052563464) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664330421) (lf 135251071254566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080563207) (lf 7822176171160722800656) (lf 2080563207) (lf 2080563207)) (node (lf 94905178124558540946620442) (lf 117661435084876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 6051207673089068548108) (lf 8523603999) (lf 8523603999)) (node (lf 70926084087873) (lf 972878680487919672) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6510092319) (lf 864786790262095900) (lf 6510092319) (lf 6510092319)) (node (lf 1663171) (lf 10403086356) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 8707601874500905631764) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 1099005860212703312) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 89620801110044) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 8855211866882985787432) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122059348295822) (lf 138005219033156) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203907735727) (lf 891795194960723990) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 127552476479496) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 127555697705016) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870385950048390) (lf 100065222246416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 138552827412566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 140746884644876) (lf 141302345490649) (lf 141302345490649)) (node (lf 3187075) (lf 1153022668267192376) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 954868679756480540) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 1130522263792844822) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 828743700665794580) (lf 16577781927) (lf 16577781927)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1135039055815114780) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1130533259983028262) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855486620552901755048) (lf 1044916484390387732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 756683911430455428) (lf 756694358199435294) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062952877763674252) (lf 7822338313941447966760) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 1130533264412213352) (lf 16309199059) (lf 16309199059)) (node (lf 13577380161132188991568) (lf 108862657576996) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 79724123619464) (lf 1144026466477916236) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802505322647) (lf 138550679928886) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827027) (lf 891787498379329544) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 140750776959046) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 729097) (lf 9298167898639304491024) (lf 729097) (lf 729097)) (node (lf 8523341879) (lf 85221278613512) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 6125057700878335901710) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 134148203872324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 15570526312) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 6789140491931134230550) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740957921293) (lf 1144003926154002462) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 98967589650476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 8707529810309797806088) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 972867685371641892) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704687637) (lf 17047249022) (lf 5704687637) (lf 5704687637)) (node (lf 106115288719541) (lf 8855355999663247949896) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 8707908112678497615880) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 140753058660456) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 864783491727163420) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601592) (lf 972862741059141644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 6789077440436839301140) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 1153030364848586822) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543577607) (lf 864780748316999696) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335497) (lf 9298077834343338311710) (lf 101716168335497) (lf 101716168335497)) (node (lf 120960038027404) (lf 1130531062167699512) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368015970476) (lf 134150485868566) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891648401540) (lf 1008905283517022260) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 139649520484396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 90169080578056) (lf 119311441748119) (lf 119311441748119)) (node (lf 1103514964915290292) (lf 91264834371622) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 7527046280379342618640) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 131955086458956) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 675616915288408076) (lf 15101321375) (lf 15101321375)) (node (lf 141304358904001) (lf 1107986671322300472) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 4362313745) (lf 1144009971319816220) (lf 4362313745) (lf 4362313745)) (node (lf 97926090784102505085681668) (lf 137998641954836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 9002758786880050085908) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 1153051255569743952) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 107213926793244) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 7527082322370501181480) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770662473870) (lf 1130522267014070342) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 972859988790345750) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 963880284506996808) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 135249057988616) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365750) (lf 135252279214136) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1543675913) (lf 105562780467216) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 138553498501216) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 8707691942095406694412) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3482023) (lf 8781695115361749106744) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 12885426204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 11006148635) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 9002839851673342902292) (lf 62129453998121) (lf 62129453998121)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 6715371534432717832222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527523827993837576) (lf 1130538757541249062) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925227) (lf 1153002877057892372) (lf 1925227) (lf 1925227))) (node (node (lf 900812294115631238) (lf 878307491057238046) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 61026049777679) (lf 117659019165736) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 1153059509154873452) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 129753378816036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731932296) (lf 1144031966183538774) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925142) (lf 7896125303430559924288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 9002902895471056437256) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 15972810832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 237595) (lf 139647641436176) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 1130531058946473992) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 7305649321597894688782) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 1098997064119550020) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 7527091324072197799966) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 15973179502) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 8560027923010472411158) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000833945388945089052676) (lf 1080956280485314600) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 7527172396562072010796) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109332) (lf 6124994647185017716744) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329169461) (lf 9076843009546522525732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966046916740) (lf 954842291477118992) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 123158724870216) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 9445795890026731372552) (lf 15101305037) (lf 15101305037)) (node (lf 2105473) (lf 140753327095916) (lf 2105473) (lf 2105473))) (node (node (lf 2080612369) (lf 11274616860) (lf 2080612369) (lf 2080612369)) (node (lf 1153027620231151800) (lf 1130533258238197772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 8707538824106122330132) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9003056051943247773766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 963877532305375248) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 9298122870339612098590) (lf 128105521160357) (lf 128105521160357)) (node (lf 129757137707148) (lf 138001997414468) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129856929839) (lf 7969822184643240591382) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 87420906365067) (lf 900819991971561526) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 8265006131814288850990) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 7305658325498614562824) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 8781541983078813581350) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 9297933711458680799248) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 9372081008709192351820) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 101164465455116) (lf 2089183) (lf 2089183)) (node (lf 141304224555201) (lf 8707755016679445807160) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 794641) (lf 1008905279020367900) (lf 794641) (lf 794641)) (node (lf 1630279) (lf 1130538756333289492) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 9932767252) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 9445831971600308535400) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1140924421) (lf 112163272884252) (lf 1140924421) (lf 1140924421)) (node (lf 1417261) (lf 7379517376979811090472) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1130534361642156102) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 1107967979624726550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 1135017070347386952) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 7527136373262611120182) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509769) (lf 828737103596027912) (lf 123709622509769) (lf 123709622509769)) (node (lf 9372058511608756486326) (lf 14496235588) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 466967) (lf 109960827043856) (lf 466967) (lf 466967)) (node (lf 8389107757) (lf 139654889193596) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 8560181039900245147660) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 9076870042139403075640) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 954875276826345500) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852103) (lf 1130504672546062372) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 81369229721620) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3342711) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 8855193846986918133790) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906121) (lf 1269828) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 8707908119275567382548) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 1008895937332641822) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 138549740404776) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 6051198663690790535176) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663525096) (lf 140748495257636) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161191059) (lf 1135030264486920288) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 1044909887320621064) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 127557845188696) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 864777994168942620) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 747682759690207244) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 118756785979406) (lf 1876069) (lf 1876069)) (node (lf 3375401) (lf 1108013059601662020) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 7896071241543333707806) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 16510050422) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 7305658333195195957270) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112709673787525) (lf 918841537910636588) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308920467) (lf 9371864818334892130348) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 7305586267904576503816) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101521842143284) (lf 118758396592166) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 954862087049461892) (lf 6198817656675055681552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516157) (lf 139651399532616) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 666609715228344332) (lf 16980353229) (lf 16980353229)) (node (lf 70927023743041) (lf 135256305746036) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 532511) (lf 1008900880973791260) (lf 532511) (lf 532511)) (node (lf 140750441906360) (lf 1130533258372415502) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 90169885884436) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 1062968266563715152) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 9664225296) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 9298239963929923944478) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966907023) (lf 127550328700955) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735787) (lf 1044917583901917206) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387271) (lf 1008911880586788928) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 7822320306140008218676) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 9127362568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086115580952630) (lf 1153012772662542374) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782145159) (lf 7527082309176361648144) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 9298239993616737894484) (lf 2056371) (lf 2056371)) (node (lf 70925010280529) (lf 118756651761676) (lf 70925010280529) (lf 70925010280529)) (node (lf 1157564759124213952) (lf 1062950674377605176) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 319523) (lf 1008906378532012060) (lf 319523) (lf 319523)) (node (lf 14430052551) (lf 1130504671606538262) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 134150351650836) (lf 16577847527) (lf 16577847527)) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 131952334995484) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 8855301938875533361192) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 138003205521488) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084202577) (lf 9003056025554968707094) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 44531361898505) (lf 1008918479804039244) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 7896125297933001785398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687688) (lf 891787497708224520) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 16375513156) (lf 2089211) (lf 2089211))) (node (node (lf 5973155863) (lf 112159850332176) (lf 5973155863) (lf 5973155863)) (node (lf 16980123837) (lf 9127026696) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1098955282677628940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277079) (lf 1062958370958917700) (lf 3277079) (lf 3277079))) (node (node (lf 125905424130181) (lf 1008922871206674460) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166964745) (lf 16845684774) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404841) (lf 1098959680724041748) (lf 132506789404841) (lf 132506789404841)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p29017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eea2bec6df0afa1b6a89fc1df0ba60be410b513d8ba2421a89dc1df0baa085a827c5dd209d44e61e181df0baa085c1ed82f1097a1bca89bc7cd2256085289ac7b30f9e4272899c3c30ba212fc1ed5131874e156c0d7512fa0261f1a896c00b002e12bc170813ca2571fac3cd51258f9a44942f851298a221132860c5df0e524304893c5930ce5134e26984cf0a41448e89185f6a24b1fac4005123a0ea1fe2890c64b223f164c364511d878216bc24e83d2a237127c1e9511981b6044a88bc2f9100d44562e884c907b51dde3f58776a227018c04a431b8bca019c1f5431986320d4c18d475f807a042c3af51118b6e1842832c1dd20c9201e0ef8806a21f1c44324842d089e14dc2558500a21b059c0b2800f01ca0242885c7990efb20743be51098b321634883c4d707d54416007800b02c1440e0058162900f172402d82168eff201c3bf42ef84b6107c04b42eb85de0d2c17551018aa20f7c26e50ff8a6a15242b6501180e6404240dc54b0ae11b662bf86d90fe6209440d50238aae19943974169874a408a0b2c169002e059287ec1e1008a081287dc32d15b943e62168466a1ef1adc50146d38a6a1b3627c856c8ca71b4c2c286cc8c9f194c2c1864ea1eb14e43a98570a1e71be429780b320ae18ac13d882f0f4320443d050f188da119405380f2a1df171c2fb50ed8c3619ca875c09f018943a635286ca83630d3c1a4854f0361439e0748026845f0e7c1d1822ea1cb166c01350e38236058a870c58121bf160c33946779eba3d8433b8f5ea1bb144c2334fed85361bec7f648038f66200a86dc2d7026d43663b387f8a167046c09e50a9a15242cc6ce50d78c36194286ac09f01e5434e2a885208ebf027c06446f58dfe1bf43af46f18de2163437a50d19e2a3c5c33b8f129ff7066c7fd8520a19f179c11750cd8a6e419a1dfc1c9077d409e1cb9026a19706f40e489a8a19314142ba50c78a9615b42bac50908c915ce2ba85050ae51ec61a387b70f61431617d90c390761eae41087aaa183177c39486eea04b0e8c81250bf8dde1bb418884dea17b07240ea89eea1770e5c33950b98a9e15b24cfc1d5037a07244cf50b783ae42d60e48a08a16703e46ae43bd83ae0ef2858c09f018d42be0cf80c6a15b123c35850ab88ba1482854c101020e34e2853c1e504da009a843c053210d42967f08136a1470bd410b50a1872e0ed23e2c0e102291d9e3b387c507b1427e00c859ca13b17541ecc3c307b1426e1e1805f07b542663c78815900e205284bc1e30bc6167284ac7950ee5424e2a58466a123093c2f180650455423e0309060a11b20943ba508b8f2a1fe2844d0750fb1421e1e183d900fe1f144118772a10b104c1fc8b8ca10709ac153508198a20b145ea507f905a1f8641087e09fcb1be47f2507d8ce203cc233507b8b3a1c043558520a0f3175c30643d187820f4283bc033007634fa83ac8230f8941ce286851f089d07ce0ee81f2a0e3018c048506f820604246ae4daf830205d40c68dae96f7018403384668e131be43844b79a0de2dec0b68b78a0df06040ba8bc0a0db175c305506b8782169420283d0a0d309ac1b350678a9615b2832c2c50b4e00dc0fa50638b4a10242fb506184d60294079505f8d8e1c6282ec11b0271033e2ad83a70e65032e065800d019d416e29d844ea0b31bfc2a986eb0e61415e1bb862b0e1906be0cd81ae93d715344f550558a5e18947f249eb8dfe1d4438dc39b0e650efe0de89a6877b07240ea89ea82831bf438c871b0d4a16ec2ce413b8276003c0a04099877e0d241de40978132002c04b505380c6025a3c0c8210f0141461d28734a09f078c1848251045941362d381f2a09713541f5503b8b6e1832002c005000240ea824c53b08a5411e7ee89fb0166270a822c11b02cd1cd637f8734902f09ac144476b8ed6205a821c78d0ff541063f587c08f1b20943c6503f8d4a1bca81ec2c3066d1e4e08d804705c604f23b6c76d0f2502a60cf80a8a07716942fb900907a51f9640387e4a073170c2e28f3aa06f14dc81ac42d089d40ce0fc8026a017171480550318bce08b2817c1e3045d40b60908160a057046c0b050298b261b2a813c26b055940962ac819b01e206c2811c6ff0aae19c4399502183c617a4117501f86fa0eda80ec48d09711dee3de881d0ef5406e1bf83baa03314dc22750178a720e0c80ac6fd0e35404e41287baa02317a411647e38fde1f8a807c7c10fd61e42806c37d1fe1402e00280010b4a0f442fb90098f7620943fd480f901e1a323d3c7a7104220b2803c26b055140162ec860a906b16dc365858d0c1518562c086ee8c27184c2c08614901f20d441b880a8edf1dbc4074ff786ea3fda801cfe3104d40061be83b49fff07940f383669fe309ac14747b58df23fc21d7c7b5075d3ff60fb838105113fee09181ae9ff30f1c1e485209057122c265468f90561a3a7fbc5330c4e1c327fac2b51fe709ac1c083668f6b20a43da49358396075449a4ff18a661c2a7f7c78b0f2b208c3ca47f18ece1fc42bf4fed8e4a20f43d2c8110f493fae14d880b0f4720dc3d14fe98236009a7f3c19b036112d624684b49fcb1a34386882b901a20a641588289fc720dc41a4fe1866a3f7e1bd83b48f0f0e0414547718ee21e1a7eecfdd157a02c44aa4fdd815e02d44bf4fdb885e11327ecc43308c9) (ReplayFast.packedGroup 6 0x45ca904c39f0355481e1799134a40b152c34a8570a4071a5430552018bb245d28ffc2bb024d45b68b68e8a9133128c59640b7816e4782004c0d311321df400451fd8a2e113a3bdc5110ad917ee3ee87bc816f1dec05b45f98bf615dc2fc51fb8a9e06b26d5cd47034236aa8fcc0671fed47de2ad81b2a3eb15640d651f3887a0f428b7d16f07a147c62da86910c1d47be031905ea3db03ec6a8511580c64454007905ea3cb40248f75137a3de169401c87fb20260f4a88ac063012a445489b825b1d15445603191e52226024482f80f5023647a48f684e5222a3a3a8f6ce9107d641548f585c109fe36442ae823123d947be2d285f4a3db3a547418e9900ae19f414b8487042a1e743ef51eb8bc20faa758ce911d623a3a8f4ce911d2a101474651e7a112121a8f2c06320be046c74991e3830a36fa885d12b2275084e8858212a3c310f48354eb187f20fbc75851a9a35242728efc11b20bd4776287851708cd476e30991d98eb202628ebc39f23ab153c7f351a98f9e1e7410a51978d2a184a8b9d09d0f921f7424386750c2545b674a823b1d054556833854b239544e62f1822aa26f018c82f811b030636fa88ace931b7e364474a80590b8e0f643e390131d1a169401c917307a5443629a881aa1e7152c87c50db85e2059285fc559074e3f9a82fc16302ce0e7c82bc5591fcd41562f483eaa09b04046c84ff78bb60faa7fad0670a963fd241bc05f2271208e2f390be904301a4886481d8df24152408c5df23511fde2e691368feb0ddc87947ef87fa465a3f6c05f22a91fae1e191148fd3017c8b647e7823a436a393c1dd20991c3e37c905687ab1bf482f41f58df21c3a0f8c1dd03e107be0ee81ee834707740fa4197832e068a1e6c3c107990f3e1e083ce84330f041ea41df83be0862109c1df04250f6e1e183da842b077c10a46fb8df61c9a391c6fb0e451ede37c8ff68e171be438543dd87860f72386c6f90e191c9637d87248f131edc3c447698fde1da23ebc7ef0fd91ece3f787d68ef31ecc3bc47cd8fd61f323eac8110fa91f4641087d08a0720dc28147a9906e1ea23eec81d0fb91d9641187648aff1fdc2bf47af8fea15fa281c7e70a051da63f48502868f1ebc1a340098ed200223b2c7650011448638885bb2241474e2c9864aa2a301648a850ff89e643fa884c071221144ee02f913a86370f1418d422f83c608ba848c1e3212142b638090aca0471bfc811509d80be427283bc03720ed41961209064a3a30e5c800471b8dfe1c6a093c19d024d1ac638086b084eb079413a472f8dfe1cba398c6ff0e611cce37f87328457078c115422983c608a2106c1e10419082e0f0820a840f0784103420983c20822113c1e3044d1c6637e87188e2f1bf438b43eb878a0faa160c1e7058112661e48498840b078410241ad833606b20d9c19b036506ae0cd81aa8e3b1bf438e47b586f21ed2818c06f206141462ab9050a31717948c5504f80de413a82cc3a120b1033e37f80cea04301cc81051cf86b60d5418a51cd86720dec19d51b381ae009a88dc4092235443e1279010842f17240ef91b3042d0a4e2dd910e851b0a341a68292a397142423551c981ce044a88bc5c52366445a8e3c41b078a135418d51c58c3619228e1c5051feb142423342a3873a3fd2116c24f00ca078c84885e3053e0a8c11651c1858604f28dfc065049e451a3cec7b30f3946f639486f0a2bb08ec8ae422d845a46ee1808366a37310b422951b78bbe467a845d08b0be946d630d8fd8a23700e48319009223546ce84585f6a063078c1889030a363145c27151af83c60c2c2f38228a35b15648d5c42d08c9451e0f19146a2370f042d2911aa3330f0c8cc51a9a24e1bb28d3c1df052e08528c7c5bb231d0f4e1e083d2a34b168c2fb51a383be085a8aec1df0b9245728d0c10300fd44de0ef9151052e44da8cfc7290dd9467607b807ea19f01bc0f18311219d466e2e383d88af315e42fa501183c64042075c0eb004d466626083daa0230c2480851978b4643ba8a3c5e7228d46561408366a327402487751918b76186c8c7c7110c91200e4018778a0a319c4828510780e2441a8c6c4a90a41117e22f8520a3170f1403884db07d511b6216852088d311a4288846ca31316bc25186bc900b20744025187852e2b528c2c03f0129202632e879d0f6620228c1c74d230315342b8517f834e03528bec0e7012d1eb641b87ad068d45ee1cd874f077545e61c082eca2ef152c2b551758d4a1bb28b9c49b09f945c62da861b0d2219328b7c57707b145b6179913aa2d7096c04b5169807e024289ac05f226a44ea8a6c1e3202112ee36e914d0f3912de25b8507097544d689a879ca2cf0df414451658efa1f228a5c5d90c1920961ad82a68f771eec412805f2295458e01e8094a2c30e54189834b0769457e1868166a2bb0bcc10b515b8a2e137216dc4d9061a0592169c2db05a60d9a8acc42d08d5428e0ef90a2a20f176c1e28419220d455e2c78591004d45561e182f9222a44ec895d12b0f99454e26c8166a0970f142ec8419209545462e683d8a29f14e4833514d8f66207a3f9c8250fe615fa3e0c1e304591dae3b587c09033208c40c514b8f8e42728a4c01d0199428e2e990a2a28f0c2c1165145878200c41e95143a23e19228a0c0e70229423613983668dbf118408a46dba11a)) (q (ReplayFast.packedGroup 6 0x366615285e3205d365e08d91b321c5365615291389b0f086c0788164950b479404e49878dee1ab624b86ad024d12b6256918c8fd701748cc4003800636423ecc2810c3e25023bfc395076d09ce01a843d090a1f6c3ec901320ea45ba109c67d1d3103562f3822a80ab09cc2ce40078a1e145c23540039d22040400380d5237e093c1098d8700b2019400183ed0efe107c2ee904f1d6a08ac71a829500a91dfe00380d5237e093c6c38e9100ca000c1f6877f0bc642443e082950612016474e8e2d00ab01548b287ea8fdf42241ec477f9d2a3a3474c85c70b4a19f489291508efb145428f846681ab3a4408082130006035420f8e92834b00f404740d59d2a1dfc6c380591d22001c032800307da171c1ec87c70f9241d4809877d0ff225d474685a50be219d433e86871d2e3a7c74c85e30c3608ac6ca82951b7e015406a8e2d034a438a3bfcd8700b2001c032800307da08c4129808d1d1a15e475289890efe3adc3f781771c6d1fbe18890cf0f9740940b2477f80b215e42648e370306477c6e24213800e361c1eb800309ca10843bf8213209e362a3bfc1011d21084e00380650006361c1eb82130f96139421085dd04560a541f681790efe40c40c88e2e8eff1dfc0c88eac8eff016489987c9032206143be877e8f97094c3e542139b0e3a44003800307da1fbc109800700ca261c2f187c10612362a4c3c3d708d1084e08085c700b20f643e487dd042619f43cf48058b161922109c05907b21f243be8065100a08ac14a80d5034a362c03284e521c6084a402c5e303223aa23f7ce911b0e016400183ed0b8e0f6483a87f909ca0f5c118808d0bf21fbc0808687100a12fc2b089869283028413a47cb849e0644752477f9b8201548ef8e2e80ab01548bf41df813a10f45f74151a01217c2069c39b077502de1cc83ba800f36447418e911b0e02dc00183ed000e107c84e87cf0f3a1f243be81011d263a342b08a8508763a5c6c585d500b2034c14b8d3b1d31001e00183ed1b0e3a440038e8c81a7077c06a40079d2a169484e90750ff21f2c3bf87c90efa1f1c80985d5020217c44ba90ef0cea19f43438e971d323a7c30d8d951b7e001c716806323bd001e33e8e9900b2069c06a80d3052a0844003815109923a742ef89409b2b00e41e883d3086e128c8c78e9a9b2712c409e4d878006361c749841b1d1d363e1cc90569b0f361c6c5c1791c59361e03191df23c5077e0d290db03bd351e29a90669a77175c2da86910c19261e7fa898697e710ec8354bef8bf61212542d09d2112120a53bc5b50c19291629b856a94370e841b347178a721c5a4bac5a10d0617c23ffc06321c50c0e18181668fef016c8ae479985c212c210bc54b0da502de00183ed0462021405b841f083a096c7418e8f1d263a2c90391351c5a0bc40b3811b0317062c6df40b79d2a000c748879904620fb410b8d911d06015474787ed213a1fdc89a8e9d20ea3a6417887f9237a02dc2fc421784620fb420d8d911d0601542e48e931d1a16948319117042e1fe43ff8e9d05e21e543f285e5042a40fc14b8e9b1d3212748de8e9f0abe053427849418cea1a1c33987291d3d1e663cc8002900b19f474c8e9d1d36002474f479984be08c41f687991d061724747909d20ea1fe42fb85a51d191e66042808b04620fb420d87991b16363c6cc8d950b92169488d8d87023641141788331042e04f424d80048f3308c43cc8e828f3f158424347999d263a342e480570b4a446c10b82f11c5a41146df45798b8e0f642d291228a0714dc22642138426370c0c88dc08427060c0c28ea28007000c0328213241d128604a8247807a044a109d115000638b4127920c828b04cc093409d806a4782004c6a5236d000e001800923f2365c6c791151b1647a484e87c90fba027404b80f51d2205e42bc8d98813b08c412d92071b25000e00491f923d2445410980031c5605e474384692386184c90284fe80071e64748911523d20024109809701ea47e403a8805028a42743e4877d0f8e404c02c85ed241a0c7c23491f50bae44445f98bef048e3a6c0d3879f01a62914001809d098e13142818e8d0942226e2d783d2900b42743e487dd012e03d48b985798c2613fc33a85788f3300248fc8e8e842708c412d82131c5a1e6412d8e848f33481c745421384b647e475081771c6500266c8911523d200247168213012e03d40898145007a3a3c8b68095034e05b40bc8e8300aa42743e387c920261df406980031d2a36fc749912d1d36168c27e849b07a63a322bcc55d090d084e00491e9222a38b40d38e8f23ea08c4522814d226a3a0a004d1e9222a3a440338213012e025407a8029007a00fc00441458af2482432e40b78d0e3a7a04dce9309863a72004d1f5016e01540d38a4511360514004809b02da34ea32eca850296286a05bce371c62351c6d5809b087a02da2bcca85029a29da109ce91222a47a403391eb07d6170411885790cba03d418d8e8300aa3a7474c82f9052e069c109465d80ce024401e91ed12ea05340a589408af338dc7158e3900ae0a5c33e82150f321e5440287f90af21972907c095007a044c04b51e9a3d23a441f78e8ca3d347a4747421384260352742c1771d0948360bb8e8a8a2314442b851e980ce3fdc8f449658bb218424a0c94124122592905c399035545ce71a8e2b0ac2) (ReplayFast.packedGroup 6 0x186c96883ed0832107c6118c2720e62e040248053020a10f4326807f040207e43ba8a6f1362404c09883cea59f2f1c60f8ba1186e4b4c0208b81184e101c8ae92cf18454b4e024841f183e11542da8ba1184e41cc21e861112bf2fc45e38361069e0d5c1ae819f0336021c129825b0552306c17280f3058a2ee407d895ea5a316d4348860aa59f441c966c16f17b54b2e0cf819b01ea03dc0798bb8917b06740cd816288ab307c5d08c33117a115413c92c717e14b262038c26a58f011c5e3804103022e0222ac50d0a3e11545d08c3308820d3c1b0828f15794b164de803f03422f1a961c19b24614b065f783d0a57f104c2308c708db70f4436d807ea57b0c2488252bb8bba08aa957c41318b14aae26a8316917b0d3c1b0828f0a3e14346198ba1255e114c5f88279255622f2957cba118660d3c1b0828f0a3e0674286819f03c24ad40138455183e08c41e284410b5600d461188bf10ee02bc42992bb11da0f4404687c317021de495752bb87e60fd4617825917014ae61e28466a56b06740cf92b48ecf0fb43b352b7811a109295ac20903c2161c01348bd833a067c45e88bf004d4ace0468260a5630fd484352af80a601fa5d6d2ab174e10ec5d652ad8f1a1fec2f952ab888210fc62c52a9a196250c0da893a87ab14f41c183d48c5f18bc31c859ca54f1c0c3108520a54b05540ad80268443088413052a384e20ab231bc3c7089918b631b862d0b394a8636086c50b394a7e1cf855502ba06ba367c58d0b021b3a94ec39f02b206aa94dc551236211ba94cc399074e1d8294bcf891a3e0fd47d2529587de101c67a507f81c20f9c23444a58a5a1adc0fa907f09494a4e0408114894b122c27384a4a5230e843d3c5570e610dae1a6870e859f0dac13d42af8f4e0b3a155c2af06aa0aaa387c0e70cd20ab22b2c5250aca1c3a333c74d0cce4a42190cae106422bf2948c3a50e654a3e29c854d0e9215c292bc53924ad4a363ac8572a4ff14e493f456f8a9215ba114c5e704511fd613487f4a5171cdc04c5289892a049a943c3e721f14a161bf9014a5070dfc3ab83ba905b01ac11347e18fc220b2392c3930a8e1c92940c39b0e960ee293bcee90e223bb2909c5bd04110dd61ba92130d6e1e244199276a4ff1d5c80a51278b1a449a111c52f0e19087610e8223067149f6184806f205549ee29c8757103546063a89180a4f316f4103483f8a6a20fa13dc26904f549de315852f03e949d6297870ea4e710b422652718d6e4932937c5490ae1495e3a9881a8fc31f84252463b886a495a318c63b0c621672936c61b0b761922935c0e7054d49a61b986b70e1548c69188a4689971f8c265526786660ed2932c1f7056e0b92931c6650d351f5e1c287d6a4c314dc2b65259817a496292fc26b01ce19c41d282aca4bb07dc172525b8cb21c9292cc0b9004d495e06d80a8a4ab1da441843af875e1c2a929c0c1022d49463a68572a49f15343a4856ea49b0dcc166870a8faf14e43eb524b8bc608a2924c06b0559491e2488126a48b08d476052438446037c15347d78ea61f5a920c7530ae548fe1be9220a47b1c44145523b83ee0b9a91cc37d243948de1f2859ca46b14e440d523380d6009a407c659101d3f7e2c28fde8faf18f480a456590621f5c2b25231836a27d2917c255212148b61708652901f203c392522b86fe4872908c3a324212d9636b8b64859b1e9c166522985da489e1ad828aa44b0ed4911c355051548861cd87510775487e59c84ed16b9283e3158a0ea43b0e5c1dd521b872e0ab290cc4a70a41485e36b8722a42b143c258483f8a9220fa909c36f0a5602d40988196a423038c8ea52078a6a15ba41fc4f30add1f8e3f1883e8f671ecc41852058512480e13786489fbf164c3244e3f872a0cbc7ef4cd78b72081a65bce3f19ae017c02e8cb699af38fc66b805b197d38fe027805100a638fa8fcc5b9008208228f9c41d012947b620e91f89fd300ec8b7900f223936660348fe88f4b175410a438d80d636621a3c555035d0a6e1c6829b0f4a0d1a8f0c47b23c147a62a687309137128c44d4d9580d636528f2c5c90bed043e021810ea3c70b0c09d4e85805a102c74251e18f760f428e0c79b07da1ddc03f518f808e463a6c3c5b31b0d46f62aa8fe68d531aa416051b3808604fa8cec06f06121f028ccc02b009a46728c9c2492021134626884cd0a41117e22d845ea31f095c2dc918d85ba082a8b7c2c722dd45fe2db860aa2e716cc1e8516f8b62068a8b2c5b323e545762e6802b020a421a84ac5cf00a203fc14b807f212a08528a8c5db226b1064308512d8cea1832151c06f05454496183833aa24717a4115511787a240242fa511580c2042c04850db883e010412c9112a1a716fc1054ea980760fcc75481a2a123010404a506387023fc281fc5b9083a176c3084eb78182114275ac06501293ab62dc82089d531e343fd90ee9d4b12348694ea38a1e15b2750c03b0b663a1416287c30eda068a743c25b01293a1624f83d29c7300f40484e378bae480a71ac04105190a8e2ee85b90f8208ac10582a304111e7e1aa828e820304043cf4e3380c6023a717c041040938ae2a884dc8127019c20e80929b8b15640d74dc38216023a6c3c03b07a6068c24d91c088af0c248108d8722991146228850908ad37062f480e7045536ae2d291930139))) (q (q (ReplayFast.packedGroup 6 0xfec95f45a18b4208f42fa50098be2402404e52b5833629f44da81b914394ac629983790e194abe0ce819f033648c4044802703364abc43981d910f54abe0e5927d836a2252891c07322453f767ee893a9767309c2b18c42972b2ff411e8c2e936326c45ca40f9809e2e8408180f9170201845dc4ba98336211442481b910a12e9e5d38bb307e62ea28f1c5870b12009a62ac3f9080a31528d0d2b9004d464e1e28464a31b010495a517d8d2e1832252c12f094944b60cd912ca2af0fbc630512d90d606d4447510190fa06d445050e5883e184284bc1b510e941ce43b81b5113941b61b08357033e066c0798461055140a61eb88b2a01716d4348906c805700ac0188ba6971740a43254b8784a21832555c5b50c9a162c30549b197160fcc5c3495f92be2e3c2028b8692bf1034957494d816a2532487c4252461164e2c986509167147c28a84648e1f014c1ed40ad8c36425a027c04f015a064460d460f846e2fc2056c04f0c1e30bc0ce819b015a058c0b0830d0a3613940cd870f220248c2056c04f17b602b422ac4e508aa1e660ce850d0a3604e43cc81368e1f103c61340ad809e2f6c056803f08ab05cc5e340ad97b605f45c0404f8c1e30bc5d0819b1166013c0568c230b8e11545c08041183e2fc41f98241046e306c5fe8c27237e027495e8c3f0f722f6c83a805d09920f6a22ac243048a08f45f88c1b17fa011c5e3819b257a4b32056c04f1166183c61780ad1702090c4878bf1008e2f1a056c04f046202b44598c2b0c1e30bc22a851f06c20d3c28a83570a1a010420d828917e208dc5fe85e9012e08ac8be870f25a211aa487c243048a08f45f88c1b17fa464c966404f8c1e30bc0278c1f080a309a08cc19d0336135c0b1404f8c1e30bc459890f00522e8428f850d009e010401f8c1f17e22f1c613844f013a10f43e1876d034604ac4d8808b13e1013e3078c2f116600a46158ba11702013c08c91a0921f169460f48138b8a17da3b2c201051104663ba9013183e0274613404f833a066c0298051009e308c5fe8bdb09ae05ac1888c1f184e30fc21e900a815b22cc014860f185e2e8422a8361069e066c2cf85810b7a16ec60f828917e230ec056811917020124206876509360f4c3e187790eda45bc60d810300fe0144027927c8ecb30bc5c0840d17e21d943c891e303451d968209156823330ec5f88c1f069e14341ae851b007e2f1c25c82ed09460b2c53889d51556021c0578960815b2fc40ee8c1f078230ec014834f0a1a0d7428d819b04620904121823718362e045fe803f237e46745e384b905da30fc5ed84a305961a8c08c89d5155628c48c480ad028e1d9440948fb846209141218c1b231a2fc22ccc19d033e166487248b38c1e30bc22a8361033a0d3c0cf88b3004e07840f185890b2e0a245f88bfd0b9208dc6138ba10a3e143460f844f080a2a1433a864c9167309c5d0851f0a1a307c227843d1211183e5d084550a3e0674286819f12be183c01383c5183e308c613844f087a0fbc47688b31856107c5c08105022e214a459cc1f0b2a16d4286851b09ca22cc34b86490e2230ec258849d11f522ce2728c270a2a1434621856b0abe23fa307c60f18560d3c1b081e10512165c22a85b51742147c28a83570a1a309c60f844f087a193434b8691188630dc399890f0e4230fc82584648c1f07841a783610512165c4af897908aa16d430788b30c1241cc32648b38b6a182c61384e50a2a143434b8c430ad6157c48c460f89ca257c4bc84550b6a0d3c28a83570a1a066c4598b81225a308c20e860f0d2e310c2b58c270abe21ec1dd889f0372237a896d12d07ee309a896cba103c22fc4019912d0f72307c8abd165184d44b60f18bfd00be17540f08bf1033a066c3ca90750fd644cc1ed8bdb187e12f40b5830d05e2306c119913a91672e840f08bf103c62ff41a78361051208d4458886b016a41cc4594979833a067c8ab495f983e25e44af823108aa2e846139073087a2a3c2da860d184e30ac28a850d0d2e310c2b5855f169525e64bc8b8112be08c460f8ba108aa147c28a8c27020a101c95884191846014c13985d708c909ce2da912d04e54ac622a895f046216d4547861096631c845984a8f8a3e14542eb85db08c925e622a895f046225e4615841f183e16d40cd8c2722a2308c1f7923094df162c3284979983e010401f8bc7069e0d841448ba10a1a146c272849f0966309c839843d08064b144fb8b2d015e02244bc495f88aa16d428f8361069e14344af86910c3629bc5c0804105124b3a537c95f08aa16d430d869114de01d46158c1f1742143428d8c2720e610f4958864d178e012425981f9093e2a3a4afca6f1856307c5d0895f1702309c95892cb83122f1a958c105081600a40cd804717e245943e1877900fe064c0be8051183649f65ed927d17f9257e60f8a6f185600fc5e3849f0a36143425980411742309c839843d12be2a3a537cc1f00522e841b0835714de17042eb85dd0bb60aa461192b11702010401f841f184e41cc21e83ef12be2a0a958d2cb256129be60f802908aa2e841b0834f14de00fc0238b8105122fc49698c37184e0414203915d22ca308c3e191070ef22f6c027807ea5ab0fb420c8c2322ba309a969c5b50a3e143434892d18c364b3e227864c94df307c01484550b6a2e845e392cf0d22) (ReplayFast.packedGroup 6 0xf8c6198c230f322d6401588a1186e173426148a1869e0d5c286819b1a760a94128891710360edc5d992f311412d666138c2300a6147c28a819b01ea03fc5dc90d508ca0a54152893317f91f3e1f1851f0a2a11940b783e31846014c3cc8c27183e00c44af87cf187e17441399087033603d407f8bb9054a43523e7cc3f0ba206740cd8bfd0fda2f6c45e84bd07b605843e782f10f3a44ea4afcc3f12be03fc5dc806b00d22ff43f68bda92bf44f461f42738056257c60f8031184e30cc1f18c230f32014c2da816f0a3e0d841a7850d009e03e45d0844f0036006403f92d5087a1dd43b98c3720261e5430d85d722e20f442ce8273051216bc12b824d1876306c5fe86a5214630fa4afc3e300ea108a487c51f0a2a245c077846691af0f8c61192c30f330fec61343e387c64b2460f43e38f3201b45dc83c507864b645fe802b02de30cc46b8c2b0832402c61b83e3212a309a46bc79900e2243a3ccc3c507864b64015816f033a067c0138c1f2592235c3cc490f82fa2f6a3cccc2b184e078403a834f0a2a0d5c286879904ba0ed42b6856125691e6661587992595235e5fe835706ba412c8838419187e0c745ed82f911ad0f0e60f92c90016013c0218bc7008a2fc40158c33121e0f0c0c38c1a921f257c611800b009e307c0228bf10b66010c5e38029005605bc619819b17fa309c028890f186e42545dc906d01ea01fc3ba9231202610647428c2a921f176c005804f06c20d5c4878461054d257e005804f00862f1c0228bf1186600ac0b78053030e306c1e18bfd2052175c487829512650f0e2ee82510abe451c1e149338baa46a2487c011002616d41a7850d0c361a442ce867316b21b6632480c30c95012e097812d126500ae03a802b12be00ac6308407190500ae0158c2e805b07840228026805700b4015804303022f1a016c02b005a012c36c890f078a4b640b78bcd173d1b660cf80f5018a1b648078b68973f2e7c03f4bcd8eea404c5b44b9f80a22ff2025c90f078a4b64016802b00ea05bc619819d033e03348578277050a03d41308b9f0e4e1e443bb807f009644b40134b9f9866067c066828517e100b648783c5005601d46198029006200bc01692d917f22f342de860f050a083416e8264921f01d40cd890e970f04bc0d14b69886e309c8358c1e8db305bc6198277050a1c9c5f844c39846421c1f1c031183d00ae0b7804f09860f8c0358b690db200ac5cf8c0518224574604402b89861b64617802b0b9203e40b7908718452da6617816f09860f8c5b480f9170e171c0159086970f130c6114b69a572320c2008c6a96b32d6448b814096b314541ab835d0a361ac43888730951f16941e849178c361ca447dc6930ce51b6636c840107f6320a36ccc71082631aa261c04f00da0f8e0b78bb9185e2e84613841323321dd4809809d183d05be619823107c6130c5ca86d90c1e013c039823107c6130c36c860f009e2e54035816e8db330bc1218bf082df130c28f851502de11ba261c455170105be1f18231172a178c261919d07c608c45ed8c2f04862fc42de860f009e002c47d816f178d130e617824518350f8e54786d9098608c4307804f0b6a115430883e308451b6611885b50a3e145469d861108321192307c0450c1d130e22a8b8108aa46242618bf08abf16d48be44c38bba16d4118823f183634ec261917d0785130e1b08357235e49248a343c386ae145469d8733188630dc8278bdb03ba17740f185b506ba146c61f84c316d2172c3908c2309c630ec35883c309921a8c2d886d9122e185c2ce44c398860d5c28a873116d230fc8278bdb0b6a143428d83c500e6454496c804f185613840218c2725da130c2af856b09622d625b4cc3f209e2f6c2ee85b50a2a146c5c391110d2230dc4598419185613842618b68a3132ff45f8823517012da63908b688ed71dac8c44be9834e2fa28abd157190511565bd84548c1f16f4142820888ab47cc1ab8455069e0ed411883610a2a14341ae804f007a46344bc8599012a023c1f68bc1255e15c42b6841f09ee183c3e0822b062e467c15652afa5e24aba975c19b25d547ce1ab8455069e0ed4118819d033e018c027803d231a47cc30781e32062009c1e28063033a145428d819b02c6025426e84f725e34bc4979c1c1037e23828f9c063009e00f4118851f0a2a023c8f98bc108cd4bc60cd92ef912e21a40e988a0a5db2f1c24f8c1ea5d74bac44b81cf10d14bae0db81c310e94ba643d81b7113d2f9648c8883037622925e0c10b009d115622a8bc100c62f6a5e0c455046206740cd804f007a02544bc918d25d6107c3cc8bc102c6058418692e897832f940c28bc0a5d708c4307919d17b54636142918ca2af455c63852e98a2a146c973c41d083e1372972c5b522a1115622a92e3801600f402751e3833a067c8f152df833a067c2ca8597004d11565bd92df04620254047804f02164b8c307841f08aa30aa971c51f033a14540cf81e323412dee28f851516f5183e617860f17f94b7e118851f0a2a16f4104828525bd4b8628f851525bf2dec0274fef9fde07ca96ec361069e067c06380cb008a0a2a96dc3f507b14b660ce819f03c601cc01352d780860332969c28b259d4b4622680cca59f147c286844d01954b36286819f002618dc06652c5846a01fa95fc5cf0cfa101411b8a84a573)) (q (ReplayFast.packedGroup 6 0x4ad6010801301894abe1c186c70a7a1c725e6c3ed17992d263158b48a53707940f182a88edf1dbc34552938aa61cd2846cee91d1609e46ab46fb8dae1bea337c703211919ae335866f0b394a062c5864a82b305640a98026a3f30b5c3e0806f054d326e021804505d51f068fc82ac81f7178c3e040f781f6326c07b80ff1ab91a9635286150d9149fe24a8520a11715647fc908aa46f11ac2348433246d132e2a286d7175e139c245814d099549a6038816698870ad4621525b84be099c032902ea49f00fc09c524980d205823a7c39b0e9d491621d8bcca4770e647f35233885a402a913c2411d811d3e3a780eea42f156c7fc50d5a1aa002c85851f3a3e63a549228ce6a3e747cc11e82431d0548260308065054d47e633787c1054d47de6788ec9046a3a7a8f9cccf046e334a8f0c381040245628d9c013004a04e28d4c5e30ce546861f08468a33f097c34b8098a3330fcc687519388f611121e1c3c3051134e60d780691fcd326e64d8d39020a3672101c381040546365c28c1d048a30c207dcc9b193203ec671517d8bfe1672896c35b0511430e861912c8407080c2db82e6a2e71764377400d801a03ca8b2c4990a41457624c92a68f57018c0b342fd8f560bf28acc03d051124ce1018932a2af0ab415385e300ca1f02615c5b3007630aa60dc545183520ae273882aa293199434e5143966e13b45ad513d8a5e10fc386513780de4a6a896c14d0dae0bf284cc15b03591af684c86bca1cf0d6c176470b86da1c2a84fc6eb0e6942563328734a11703b47f350878aa21c8a836c3df084503be33280eea0ab079c371502988823d12399c70304de0d9a076c0ed21cd03be2ab873281d703bc0754ff3833a0adc7f944fb89b213ea807c2012161402e29d844c9ff7128c89b42d587020d6c16a82888687178c0f183430b3a09bc1b3829100864b7a754c35b069a0b9a752c1af1ff6059a55dc2b90d611dae3b5889a8dd3189c55d46e3856e009a217c6e90dc509d6217843104e93a16286851f259e114a02acfff00aa0d9a6e0c0451d5936ae03591469b0f01ac3e046f38b0a16043794c83878e464a638c01d02cd1aae355859c98d7155c3974c6180ca089a052c0a504e90b46168836698ab156c1d387348dc71b8c2ce4c43873e0d9a167c7a1059d1a3e312847b0d1e088a61fc5170899088e312822298771984331859c986f1544235480f8722203a615c47d23c10bfe1f982fe8b4317242d04c238b663aa260fc3f91b550a8e12682a2950b1014542457987e615e260dc39124b51f3e0de87ce9823168c409465d8b621972602c05325b512961b984a497fb037c9494bf9870248ea5f4c0731b81151e01991648607048418143938a8e0e4a5d7c38f175d2f6e2a59158948b152c5224bcd807645ca48bc5df122d1e9602f87a4978314b49344bbd86fe4a0244dc03911352ee629c924e97530e648ea42d78ab22ea2106c5bd0419047616b811c97670dfc93f4bb184b247e2391c07320a90e4e1c98722975f151490b4ba9874603c40d94ba197622ebc2904b9f82ba48225bdc35506920a2a323c42d0a7e191c2294b698eaa406a5acc54f0eb215c2547c55912f303947f3495f8ab60e9c39840cf8cca033a4a4cfe7246124fe1ad834b03ee0a2a49cc2a9055a027c91949338702489c173490f874e47da106c045050a08321a1c5bb01590bfe2e385a521de00c43fd87f9202641d41e984e70e1d0bf617f834305f91aa602191492365047608e86a891f7404c3c68d8691af14ec2168ea49167018c82248a18296053451d402d833a067c016489589aa1bc241bc5bb22851f3e0da81c11271197616581a28283404c547411980e20462042d08b042900ae0158b81010a05041f1c061178105061f18141184e307c2018c2a828302141f1816f02824b0c971851f033a14540cf808d225a46820a0c5150a36066c033808300c6020426f865d17b502169718c330f9e0fb40428141009d02163e783ed25c60f8c0b785150a36019c042806309be225441b80f8912b066c49f894902962f6a41bcc33028320dc0a047cfa5c62dec04845998b661662261d2eb17510f8e1f184c325c6019c20d809109860f8c033841b078a4b8c96c819f033a009c0278c3312f20fac26b83570f9e4b7c28f83610a2a042c153846b20162ef45f48894913f03043244895986614340cd8867039a072c44f88951036460447d47cf983e309c0cd863f880a48c2261c02b17010f8e1f184c3033648c462a8c6b07e631621f1c3e30986066c8ab92308987130c97187cf0c7e228241bc19f106d18fe041863f009d2286619819f25c220de14280c48f9f4b841f6863f02811e6602f89328b3300ec2cc414197e2307c01d81408c7f147c28a810b08cd130e21283e380560f8c20f8b8087c730cc80588b2878718fc06342738036427a015c02b11ad05060b78c33033e031c062843704ee0a145f885b30b3100ae61383c307c6308c3cc802b02de307c01881410bb2257c4bc414184e600ac60f803107c6308c3cc851f0a2a1f3c26184650032006c61985b502de0d3c286861b0d22243c2ce81410d4a19243258c3b086e09dc14285af17e216661e8900f03e5130e3e78273183e00c41e183e318461e64029816f0a3e14542cc8b5900fe1dcc3ca9075106e2ff4233819f033a0f0c0f1802702de) (ReplayFast.packedGroup 6 0x45ca364c4af0d9100169c0911d000a09549de840527754ef65f1817718954eee5f08177188d168e2d185f28387070c4f781b712dd070e0dc81c312754ed61928b26a70300141f6825504960d641af8063276a462c18a93bb09ae20848f59380a777001488e93b9a77210242078c5aa77331742028c7ea76b4474002939da73a0fe42028c56a73b31b41f98c5aa23b0964618400584b230c49da8255049608c400247f78ada1bd2002c79506b20d7c5ff8c1d0b921fdc5ee939d0ff6404c9dc831518820bd4851913b00ae30945dd80051043106c26b8820800b30b461080010082446c002911d1792126c61e82e321654ee69ce87fb202641d4381851d06ca144c28581e1277230b484e8c25078a2b242de85bf184230a461a83cd18794ee683a91c7276f427461253b58496096411887f918624e745ff53b3987219f4614539d8b9217dc2d28c20879b16a424e843b0799264e1bf939c92fb4ecc4c9862b12f94ece314862713014ec62d283f321dd4ebe2eb85e304c14eb602e84c907b91dae164876aa3fb14ec8fe84b8810b1724042410f807e043a9d5c53710354ea60d79230a74f153c9d2c399035d4b1619e8316a137018c8c24ecb84663b22753c06101213a2601792c499b7175484d4cd19ebe0eb47e74ac1958218ac5a142398472334467d823319b508e6753823f04723a22753cea7046a3b2a9d1c23f1d2d4e868208218a73f019411552c3802e4b0a534c62914d14e763ab8718896b14d427984b4a18b0acc86247e197821adc3f0539b80d64aea9bad37508d1197601b865ca61b0afc986539986c200ac311834f051d4a6e0178e9092734a6c49c4d9780d2365a985c19d26154d0e9a1939781ca0452499c5b712654e5626b937aa2b715448ad538fa71e0332694cd03080a34a29c9c979038207344d45391838228829c7c01d02714e262ae9388a71b005400580cca717338c11a8ebca7134bcc44b81d310d14e1e44381bb11514e163918468a7074d3430853818a261474235537f8d2a11a29bec55109bd4dee03883eaa6f3005400580c4a6ef17a42ce5375986e0faa818d03109b94dce12182351db14dc61c1871ca6df0d4c1a482e6a6db047c09c536583c24d92807c3810516403c1474c9b993642c29b5c5130a3a11920a2c49102894da60eb81cd10891b0e15c86c2a6cf10347c34c438336310a99cd3391f260fd47d8536583ca0a2a9b1c62300554d169a28f14a6c3338c11c8ebca23f16ec88f8650a6bf16dc2dc82e6a6bb1b5c590535b872a0e5c8105359a16e1f3c4a1535783ae073449d532187064a8438e506f86aa06ba64cd32120de041c64c53558a7e11328b2c2b722c9164e2c28592a58310ec2d592c0a2cb0d7c15c9164a69b07849a646bb8d7603329a9c11500ce128290cc0bf004d051615b8144a15b16242cb865094df160453746c38d8642b2255c4ab24314d462ab8c55074e462c0d75029a0523d7a9a7c08d02294d360f1825c975b2eb46195229870248a28add15b08c94d2e1a9834905d94d2615b82ec85b300fc17642d185b20b4250dc6ff056a286a9a3c5c30be94cd60ec93349d834d1c75c8ec1048a334a9a3d34719ce08ec66e5347847a08e47734b3387d6163424c44eb89d613bc59953459aba110477a534383b2070452146e39ffe1b8c1b3534180ce045299fc58d0b021b2299ec2f91475357e6af82791d254cee78f8ce5267310047835337913a224493a88ac98e30054638533583ae25ba999c5070d61123e2358521091e19aa998c39f151d20f607290be8edf1dbc41e4a5994b22822997c339013149e693c90fd08a14cb60f48e9ea16b06d451446cf8d9e19ca52cd0b512f206d452c50dfa0f2175c86f47c581021f12995ca59036a28224bcc559073225e285ad0b513194ca610d926aa64f400c38653258b7e1b2a347c36d0d1d4c3e1998335058109ce98782730b390036030800d01214c8e3418f1ca64341bc67152d5a5aa1eaa98fc041011d4c7600e801701e51aae7fc86ab0a4109ce139802101e54c6e230842081a70dfc069531986fa02da95cc37b077541ee11e8ec89b8b0e646e24b6d846e347a37dc38f0df527fe09589fe969b0a5c76442cd8b6207ca0fac2cd03e92d2695c8e389593179483d41f586e607d2562c5810b7a496a374c6e9169a2b243148b6c8dd32b1431286e8958b2d245625317870a0d9a98ac1230a4145f6302917ca6270a2430d93118b7a1922987c01f003203ca17dc32305f519b629d84b8885f155c2ce842f0cda1cd28e5c50523954c3624b86b0a6171c0415f8366a613007400780c6a60f0074063524d8d6e14b4097924ca4cf0e5493346fb8a8a1bea982c3df084d27fe09789fea6070dcc111530183c2078c12f52ff807a031a97ec5810ce543160a690c4a5f70df41dd52f98c121a7a84fc3a1213d4bde2ed859ca5eb15641a48fe6a5e30ccc04c50c5871e1b5c8628bae971716ec5c552ed85120a762de829ca5d70114971c5b904150d161218ee6853b01041054299853a0d1414c52e18b720a32938c533026249c296fc03f026d4b6e2c086caa5b316dc36552d5801e005c04752cf851e0a2c02290d28d7f007c00880c68d77011402182e48af71afc2bd86baa597182413352c999c61a1c67352c3801604e2174c38300264a84174804705cd4ae600a800b0191)))) (q (q (q (ReplayFast.packedGroup 6 0x144c1ac841b22264ea21e6c3c518521bdc12687030e02142c28c81e1165e2e141e68c63192210ec2f0859d0b7e324c5a18c890962127464485130a1615b42b08b409687144c1ac8bd8879b30840208005079a22660338974879b07841e685770b7e30f40f083cd0aee16fc28c850b096230a421d86830c461bdc44c8699176a323244cc899093a30b244cc005224619a45a143cd985210ec02083c50dee093400287030e02142c28c81e1187217842ce85bf079a305444c8be11819226660a80670a16146420d9185178a12e444c43cd80ce172461e83cd185a25d620d8094879b25d41e64bd9883611844a44b2f970a30a437b824d180e16fc5974975a02625d2597c6790caa188c285851918421a6461e843b165e106c5ec8c2c980f30a433c86550c460f1437b824d0e061c040f0859d18421a6421d83e1165d25d63fd897497c312c424e8b4497b312c45dac49d16852e763f68f34959318943138abc890b30a461086f70e061c040f08ac9090a16e42eb859d125e30d421d89089727042c0d2492f8e061bf43488648890b30840028485087610f44978c8f0c1e2ed2497cac91842121421e8b9c890b30c437b8bd917422b2461083d7049a00145c98d95125e02743dc87bd20ea1f74083909d090a1a0c6074bd998622b245ec8b9d87ae14742898467125f00146ca8ba317fe24bc002823d170a01845ce4bd9984219d41268c31179f171c2d2900897431c0c37e9310973b042c98f4b938a3a437202cc059233524be4978c2096fb1a549b54ad59916183c5d0492f985224bc21d843d000a2b545d14b09a1364ea256ac60f18692b261eb936a925f1bdc0028a908f031c0437f85e706161bba0cac78103291e4e83a8c0486cb218c3128852849b0d94126876b8ed60fec1fa8c5a8ed72e441f78b88849b0d941268b8d18ae101c63646f7800a1474285844f0c1e1132374d08517221004636436586ca0184289824d0a3a119a1b2c04107da001404a424d87da09341b2800503fd093612681fd18c609346424365971209361268405081a0fb400281ff1721093600281fd17b22e5c1f681ff80ce42420fec1e10b7243620c3c7010dfe179456a413da29a4aac3914005800a04f4126818703fa07fc5ec8b9683ff103458441fd971232146314187985204f40c381e103fa16fc37b41fda23a04f4124824d000a08c40f08365125e2b242bb859f03f607fc0fe86e918621a0c2fa87fb20262c44623817b17c11ba6039823116fa1ba43c9876b189e311c6288bcb0d063fea3b5cc21188230f45e486a30ed51ba628e86230a16113431183510a260d6428586fd076a15b437a869f0dd24d0c99a4b7d878a142c28c811b004e364c289835909ae438c0748fe6959344740c3813d04922b22588c03117e52b260c68c48925f24bc2de8c34925f061c09e81e10def30942bbc7030e020f149bb4365a23a061c09e8249049a1c0c38081e10b8215dc1b28c73191e0f142de859c86cb04f41268249030e44742bb85c5030e1c0c28e83650a26142c0f08c25188230d41e285bd159115de2bb8683186115de1188577188e318c62b85c518ce05ec5f084db0ded15de2bb803108760f4480987fb0bf230c20c3c005170a061c09e824d1861061e09e8249183a014c1188579030d1e4e26c892e830f2c446328193030e05ec62e8bcf17c212bc3c946f78e021bfc2f383110ded2c4611884010b8e014c634492f8e021bfc2f386ec827b04f45ff47ed8e021bfc3f6420d841a045a09ec005027a2e1244dc3f3113523765c8840f17251fb62f284d50dd91c3e2068c5a827b1fb409e8413185104f6118870f0fda172461085a511ba30f42fb85a50ff6404c8a2889b09362f2402382dd027a046c0ba8bdc91bb1c0437e82df26491fb6387825718611c3e387800504c91c3e60e800506a20d641af870f0bfe176430083150fda30041db8afd064a2c4a190c32116251fb60f085b921b20d7c1ac831506a22df46298c01076e2c445ce8c7c8e1f07842dc90d9223a30743f680050e061c042ce8c250e1e0fd446e8c4106be0d6418a8c17180e1bfc49786fd1256248c39c8c011831237638783f504621c0437f86ed0dde12f426c82f111ba064c60648dda216336a387c2310e021bfc60185d511ba319c37686ef097a13641788c6f227644ac38748dd91ba300a88ec005170923761ac835f0daa0bd418a88dca1b31c0c38083c525ed32162098c5a98d343648d24c138bb60992603c60911e92f662038c84961310145c84ad589aa1bda3f6c35f06b20c4c00282310a261464132911d0fda17042ff85d70bb6138c6208cb706b20d7c1898c1d184a0d8c1ac82a90dfe301c5ec8c1305ee132456a8b090cb22c12603d0a30f361f349d68bdc96230bd45884b9d98d20fd45ce4b118dfa1bfc57d8b0f11b31cf458847ed83c20d7c1ac8313000a09942dc911d0e061c042ce83c506be0d6418987ed11b22df46038c53973631ec1fa8c66980f23745efc2f505f22f7a5becb7d180e0fd460147ed878a0d7c1ac831304620fb43f68bff1882305e17a88dc98030d441ac86fd0dfe23be1da875c8fdb30045ef8c490fda314a46cc5130a320f14271835f06b20c4c37f88d911de23e436b8c53182e0bcc5f54c6fa2e62e4c63783f518b945ce8b98b8907fe315a8b9c3f108162e3288ec7010dfe) (ReplayFast.packedGroup 6 0x218447b83c5078e039c233854b18b50a862c785950ce623dc14a88eb078a006c00983c7079211e42a58467054a0a84073884d10ae0fb4212808f0462248c43085870b2a192449583c510b6189423d8fa70f323b6a42dc1bd1139215e47a88610036004c04888c108ea11f4481484d8b0e163c30584f909ee107c42680130042032442acc9910c121362ca85870c92004c858900f1932216c4318857109a21541b284a491ff001414544799236163c2ca867311ee4e1a1e4c5950b1e11e42a5867311ee0f2491585a0879316542c784790a960f2433984630a2a1bf447f8385022a1d84116cc65045a474247fc4790792118c0098021019a044a1e4c4790a960f2223cc6fd0b1e165433983c5078e119c0738c851ff214e41e4c47912350ebe1e383c9095a12ac1d748f9800a0d8c1a8828a91ef0f141e3855901e2119a1dbc335076d23c62ca8587078e4ad422784510a7f14fc32544798b2a163c3399025109111de23b885b08f2240a475c0f312364e1c079891b16624da2451c8e90e8e248a23fc39b0e96406a23bc47708fd21260e081d71091220645181bb1101238e2ab83c500360f1c010907d08c92386603888091830f14460929707e6230e2008d0091830f147bc8bab1f49225e41e88448a53066c44b45258a52149443b48978dfe485a43ec1370971214e19a80988eff0cbc3bf480d804a006c1869152875f14f425c436d86da0eba405c93f17f11a2e2ca85870026008443e868b1016068442980cd0ca236140e6891f0c562302405c80d18b51a2e43e85950b0e202c445868b0ca221bc3158e269017214c0e6880a90fb23fc0e688768d17316c42993190d1621f2432c6710396225a429cc5b039a072c98c88e0901b21f40eb81d9108a25e443a480b9182004c01088ff019a02d46a2468b83b221d223fc47f10a503ce0798c5117b215ca344c861039e221a338c1bf212d03ce628858f0b0e182c644854b18a217b42ca8587078a006c00983c70042419c2118467177e15cc29c85370caa1cdc32480c70d1603cc338880b20e61a2464188629017161c009828d20c609641054689917e202c40688271fc6219446188e30d112196424872510c9238e23d88c29193220423d8844901b4ac493a886e9017202c4068fe31052232439293368d17004c83385370042322406385950b0e14e432485730e6e2efc1e2842318a2163c81286730c1a1d4412c828d11d622fc345880d10524ac4443468b8ae62efc2c785950ce61cdc32a8c8918a217b4471868b10b5238e2b98737177e195462885ed0d16238a475c8eb10c523b647688f10b2a161c1e383c911ee19243128c33165e148463b88f8991331442c78587078a182c306808d0845317629c86fd078e0f2462e4c858036004c857804e91d7222c0e788ea9907222c0db88ac91c722040e788e318fb1d442b9491198663fe2464c91124ea232263bc739192d31760cd8c5c9187228c0db8880917f22fc481862b118522fe3128627117d314662883c5084223d2639d02f04c131be1cc91bc98d30df49124c65872e420a628cc5118d20fdc6328ef498d331941e28ef298cb31441f88403078a3c1262bc25b0c2131466288c5698c7096c04c4c5d8a9e148262dd3872201315e1e28f0698a74dbc7f04c519e220fbc77b4c4f86fa45ea35cc78f102a1ae260cd33907fe10542058f7c982f154c2904c1587e20ff46824c118812344a607c85b10c6189c4254c0788fe2cc44224be187463f9a5ecc695177d2f1629b8636977f152c6414bb78a9614825dac5670ad214825d5c40d23312e861c081f721ce3ff25cec2b5070249725a1c5690ace3fe2598c3c5078e15640728466965f1bfc2a68ff8962346b41394219894608620a8c09d080a0542182c3052375187e30d861f055929c62c0858b0c9926ce097812b136526b6538812d13592b5603291849327013407f841300fd24be2d385f481fb367c07e8ce48fef17bc52e46f78a6a15b22dfcf1304823b922d0d2f325dd15861f787bb2489121630d92fd0c910f3601d83d2849b14e44c9423b97fe08ec60e41fd81ca48c2080c5130a161fda002c3cd03fa30c40f083cd0ac215dc2df859f000a453424281fd020201d461486f7049a1a0c610843b1622404c3fd8c3d0b4246341858c410b8a17c22d0ca83182210a43f68c408ac330846148485049a04041e681fd18621a0c58890130ff616845ff4485986a121461480050c1e308421e8ba2890b30841e681fd186204040188075079a07f4614892f08521bdc12685a520d6404c3fd848515aa2e842b08675268d2b562d28485049a2b548f28c0e95ab12141e6824d03c215dc2df8c9518222e72497c6f7049a00145418485879a07f408081e1186230d411e85bd0aee2ffa080cc290dee12140f081010b7207f462b892f18ea10ec9b587030e02175c484859c925f12140fe8c570b7230a437b824d000a1c0c38086ff03c2183c5d0892f17561a5c63b843d18fa24242ce85d90bfa2cc463d410182020f362428c2482030f346188b85020230d42b0c3c50e061c040f085bd0b3a178461c41019842170c614867d049a16942b085f10ff6404c04e8101000a1474289850b0a322b52080c24d0b8630a433e85a50be21fec809809d0ffa1f740338041000a04043078ba282032edc6e18101177d1586020824d000a)) (q (ReplayFast.packedGroup 6 0x145fa85a7046e17242fb87f920ea212c23093b6909b2374209841518fd12761e0849d0a260d646188c2910aa21344a448558a260d64230838d0fc20c249d4449d878212749d98c30893b0f049b58c391862170c614885103c615dc42a8231184200145fa892f0ff6169c37e803b222e10ec61a85bb093a30f242ac51306b240449d44851986230a4426c40518411f869ce8c308f03302c2078c0c8ed7093c15347638936194a24ec76316790f060098c450e061c0424e81e30bba09443c0859d0c26157c888859f0d2a00146148bf5187230d46108c3d1882077401d861908760f042e586a30f5e41049228219080e2f2456a8b84893b3114381836306b21bfc3b587e10939212e1ac851312911f862ed84610d2a0a9c339449d8bb61474285851910961f842af9111096211346168c29186a308461e843b0806127459647e19096144c28586fd0dfe1f8412d8c2d185230e45c28c35082219e4479884d1671212e883884b04b62f740ba8b84909b181486c484b8fda441c2ed855f0a161474226835f06b20c745ff8c29186a31046108bdd08760be4581476b988a1dac4064849800a2ffc5fa823517091dae5be825b184a1c0c28e85130dfe11942eb86730ed621168129230901b2df430947e18d2e1e662b6875a8eff12e427e47638076404c3c683cd0d6e068a1dcc0050e020d4437e835f0b6e0ee496c474b84be29ea3a1c03f20e11cae2c086ec8e27243c26d8468891b123427984b08d93004c147828b013e40ca345c35b069a0b92344c6fd0dfe1d7231bc013017648622d0cdaf194605b465d410f821e04da2caca7306522a022c7c9b3135900b6009802d009d161e00791028ab7156c2c38d79087635ca2c3c43f08823e1a2adcfbf1b0210f47ca41d7838207344cd40138026075c48d40d38aaa034a2a0c54d0e5d05462d281508a7f142c28985708a7b0de40cb45299b4a2d3479e4525872e401a27dc73b24e9130e77493a319d10f268b683c90466489a245c0e7055511e613c8f1488ef0fcc88b410386c623fa079c3f9082633fa009c013177d00869c58e90803714b4245812f0fc1004e0eb891b002614dc00d8bc50d26206a009c887002611dc0eb891b00361d6497d83990205004e23c84770b2a161c0098021019a1944261801b03ae246c3ac80f301321a7c17788548987006c0eb891b0eb203cc2c78587022e026434f841f18ad11e600d81d7123611dc3ac923488ef23a43448b31110e06e445443c99d7208dc77343c7887a360a116c37d04590f160718b9e87731b2417243af9eba3d141f98f5286cb3c4c77a83f31e090a861bd877e83b70df491192fa83af4da4598938681a7038c5f04025a64e1c9200dc01b0542009494780d3178a075c1d38a8f03b6072443041db919221da0ebc887020706d445440d38b2a161c31186490a6e00ac597402580360a84475802501a6040c37f819b0ab614a41d381af075e1c4c1e44103923611fc9c440d392360f1c9aa8477107a316a012c91b004a1d8c00d8c5b12f21e644704025854223ac42284fb0206168200dc01b07720a841d3852901a6009400d836511d6004c0108103151e14d462e8537018e46cc1e28d7d1c22068423c4103874e156c0d7852903361bfc1e3891b0792228c25683af0a761a2a069c02500360d9415088eb0e56034c2b4891b0b42040c43a883d1099040e0e981db112d034e37f85291ff230cc31b83c50e921682012c2a106ca16542c3864b004a14a400d85a1251e0a8200dc365054216542c385250036034c32540258b2a161c29f864c80370a84292839b2036006c48d810312f214941b284c31102075c7e7401b8a4a006c1b285950b0e00940098021027248d4325881b0a6e033429e410380360d9415085950b0e15043a18bb3020619323a1c8eb054214941b2801b0a82246c1cd8849177a156c4af880d035d150695a93691236238c0098025027216542c3864b0a5214dc29ec3c51afa38440d088868a4b14941b282a10e961bfc00d872b0ea223c42ca85870c9615041e289108a4b25e4150875118b5075e0eb81bb10de189c44541d79122189c456401b8542006c39b87510e96075c27dc97918b5075e1b285950b0e192c48d8655256a21441e2892303ae212c0e8886e83af14940eb83771fc90f1645f8927118e18a4486401b89f60a8437f88eb00360ebc29e93632509040e95a9036803713ec1b282a111d616542c78587078a006c009864b0e864ad44289369123614d427c88ed165e02443058ba7186626c40818c0e90a30f1c824474386ca16542c3864b12f21d0c29a8c5a8e870d9427d82a10dfe3fe41e3900b259a2eb448444fb8aae0a820ebc1d710c5130e26184fb124d0b5619a82d517f113ee3a18922879313ec4af436586ca2cc41e44671a61e0d9a1e4c3c918b5130e3a1892a87930d941508b31247e0ee6338886510d10d9649182a111d621141b2875107360df41dc87510aae0e6c398880d274e238a1b2c8870aae1bfc2ca858709860f245a18b2f0a6e192447183a712be06bc4068851039e0d94668485183922142426c1d103a62142422c88712361e660e8886088f321140ea8874879314e459742a192460a842c785950ce60f141e383c908f2152c29b8bc508ce188c152802b1ff230a400283c5184a2fd46108c2b17fd0f262c785950ce6) (ReplayFast.packedGroup 6 0x21944348175030236d2434c865195605b46614865830a063c0bc8c9c87870df400881e503c2007c1e1936490c704ac43c48619112189c43642fb8dae0bea42dc12d025e21c242bc85710b6380c2038df490b70fd41fd8df690af329c65283ef1951215646a862711a102be44180af11890bee15982fa90a302cc05889c4909b25f44a789530c4a255a2fbcc1519fd0d8e7218ee102fe3bda081c00506c6040c14486930bed212e00a800b018d208e2a883df21f120861cc92829033153c371481381ca47d2406c3971fc11b9e37386e104751f963d5800f20e11f861ef937c8e6315343a8839b0e611efe2a9872e8f330e0c38c4793a09e443c2104781861231823b1c02f046a01447f791a2850709fc141836685ef45bc351878b10321b72179c2f705e63b1a3afce5105ea38ea3a5c3f9090242248cd46db8062101c02886da8e1f027c02180128deb01840859168893f175c8f843cd8b66127c1e646e98c36178411d46e38a6e15c2009c0131b311a2600993208cd7004c82a463180261b8a247c013091d05660098158885f004c217462f802619aa316c013246d17e60098c3a81d7004c07540ed802603b21a1c0130685015600980548bef004c49c40ad802602b22e2c0130c61168e00992a48b3b004c316455d802618ba278c01325410c4e009925885ff004c6cb42638026429a11dc0130b39009e009802683fb101c92241c787f2479c02c41878b8a168a09ec7930ee504060fe8101038e04f4131851d0a260d641af939d030e462c9ca83150bc211ac410870e830f4e741ac835f0626061c11d8c87080a319a11dc2ff17be0d641af8313047617b4002874a85ff302c2028c0284c704f408085ed03fa001412f8262859324d44b481c913c5098e0fe81010d1204f613182ff04c60b2462281fd0202071c09e80050e060d8c28e83510a26142c37f855d23521a4c145846709e246e41e08ab7186a30a421f8ba28abb04f49b544f1807a4452190d29f09f9098e62281fd0202098c0e342c9988a07f408081c7027a0b2437482c905ff04042f681fd000a099c8c68a88859331140fe81c7020204f4002835106b20d7c0328263076a1bd4156916905ca019404b80910462086c01e8321188e31246258c1f17490ab6908923084c717b43f0813d84c617a4391807306be0d649ca813d09aa0c5c81085ed05fe00141a882e705ae0d8c13382ad01ce45a416490cb12c50bfe0f185770b76098c34c8c0084c70d7c39184d506b217a49ca8317204219a460040d581aa0c5c11341c7985a098c0e3810103fa13c42ae8c21183a169c38085130dfe14641208fe90bee17e417f8c790ebe00ec2d387010dfa404c3c683cd0346126c16186d10b7631d45f98c6c8bf3169c37e8b8d1732308c87782c30ff6404c3b183cc8bef09042d387010a261bfc28c85f70bf21d7e3fd8813104631ea2fccea10bf22f422fbc2411d423fa42d3850b0dfa146461190ef05861fec2fc85f717a917e628983592752046c01f88fa8abb00140c88bf689e300145fa81fd183a040412081c703c615dc2cf826303fa31141a883590dfa1bfc610803b09e2068c3c687fb0aba17e2278c10104c607f40e381e30aee1d7c6108723188a0b0c2788c3c8abb19d447744f18076090425e859f0dfa1bfc329849b07a61efc80987e50ff613c42fc855d0cea1d6a3afc00506a20d7c35982c705ce2b82131d3b90201071e08081c7109a04042f681fd000a071c131868984762a221dcd0030725071e0fe8005020217b412f83b90d12071c84d823b0cea1d7c5fa8bff1792169c2e492ad20c9071e1ac8351076a00142f6825f0476144c1af8313035e071c3c0875f8ebe31323c0c78105e62f9c2078be2838f144c2858a75142e071c2b68a788d130d640fe8005020217b412f823b0a262c240fe800506a20d7c1728a6d0d120b223afc40f18951a2628586fd0a3217de259865287730ee4622449d893a17dc5548625155917de315862715c912765748ab10c522bca1dcc5130a161bf437f8798820330c40fe8c450e061c0437e810107724b646008689000a30745fa849d170a30a411f85f68d13004c9a6917c8bef29b42038c208773004c00287030e020d441af935f077243642ce85dd0bee097430945f78bfe20321dcc5912705040661881fd188a00141a8835906be0ed42fb82e7077204022fbcc4503fa30c41ac8351076a1474289875f0bee1a24883869508c91fb62da86488ebf31140fe87ed06b20d441da86890d2e142c28e844d0d2a144c0d78465000a0d8c1a88c450d121a5c14586950a3a176c03393750ebe0f0455381bf14491fb638086fd05864b6424e45f786b20d441da8100893b001460e8bf5058e30f2164c005093a2fdc5fd82c91785127684082c705962f2a1e0c00517ea2e8c13c8c34847b1a5c32541d783ae42d44df41fd800a212c0fe85a717e907f60fe849d078217dc3f6884b047a2ffc42888010eee01440028c2917ea042474448518b924ecc2fa423d800a08f41218bec83fb2e1442587ed078212742fb851d0a2611ac03081fd000a02445ff8c2917ea30e401e8c21257e2e8a425c3c118611fb61e088508e1f1c3c209840517111c3e3878b908bef144c1ac835f18622ffc61485f70fc2103c23085e1185a2eec3f693951fce310418e8bdd034e4cf22fbcc3117fe))) (q (q (ReplayFast.packedGroup 6 0x15ca23bc6f70a6a4852238c2b3249911363a0892c87830a5c75e438783c607941d181ec85e7108c12d8420847b16442c481e3002200640f080910c16098211cc747124105ae6df8d3d04f2376a064c85b10c6233200fc01f072a05ac0648397073200640118239066a05840f188b9114a232c10881491c7508e62cd801f07360e542c886ef02d60e640f18239047a09ec3af8e4084f70be41798eb8847b3bbc1798e508473006401181608383070445241eb925208e448c41c1836a220a0b5c16b003d06660f181e11d3e3b2c778416b872a236a09fc6911d31032600f839511b604fc38280c9003e0e541cd8399029f16442c4859b0dde1b2c79f81e31d8a006401182f902c2393a09fc01f027e0e64452413f827e49ec49440c98d660324126801f07322f9209fc13f1231032600f88c5019242b4494839b072a0e5c1cc88a50332236c1bb80930b36164437786b30032008c469892d119609a40f58239123207040b58915029e1b5c72841c18a761232064c39907360e541cb81c1070e49cc06441eb8df20e1c1ac835705661ec44208baf11ae2452064c1c1019223cc04986b303d6246424689290b36164437789070c563cd449688db0dae24520f5c4ef1252241c11c84710aca150c49641c1812614d45f2413f8376220a064d2730126166c2c886ef12521be41bb89070a5e18ac79a88d3125a229446d88cb03320acc36b82690f5a245441384f50e1a13ec39b856f123100ce27c9176803f00cc37e892900661bf409f85890b361b2c462835107761bfc0f5875b187a024c48c87370a3a078c0f283770a4e007c31190ad0d261c3482d82a9105e02ac46587a104f5007e01988c503d6246428e850b0022007c1e0844d019207044bc88a484731cec49641eb80660d441dd88c5027e162401986fd0a3a142c2cb87370eb2040432581eb089a08f20f5c5890b361bf436585130a1632543668092827f3f840198351076a04fc2c885890c2200cc28986ff0a32078c2cd832f0dde22e4620892d11b61b5c48a92e7109104fe0f5813f006507ae19a9300827f22e4042c1e303c230c45fa823717fd00ce0198011003e00640f281e706fe0d9c02780cd0056188c28f9354806716242cd8033047207ac46286d106f60ecc36586510b22162423b885504b6184420f8573010a04fc0f081e91b92061475948558c461a7c6ef88550256218443f44778ca2188c04984770c4e248434f85910b12096c308841f096d11de44484770a6a06d4455854f0ae11b4601986230022079400c81e7003e0d9c286851f25a2013a328c011004604da0f5c1eb118911de44481cd123908f611e89250c52242a11ec62b0c4e24020f5c0331252189c49091d903d508e60198239047a0dec32884770da1021604288b48da316240f1859b03c21b2c2b188b888ef078c0f0847723ee22e2328c5890022008c2cd90a50d9619446f1818119e1194623b8ddf030233b223bc707125108f61dd8239806607940f3823906ce07840f19189033608f4447886b117622c40dd862712321d6445b423d84720ed40cd80110032008c19990a502c22de211cc2390022007c07a80c5193108e61d9837b0c46078c2cd81e104720f2496c81e103c6158c008801f10ba045c066823d0127024c494423d8022008c29d844d0a2e21f2049c09311a508e61d9934d117100ce0158fff006611dc1d9934d1172165c2c481e303c20f2411e82388ac73a6c762823519d911de441837b03d6008c008813711a611dc9d590ac88ef04ac6ed41ed81c60a9a042c1cd10d500ce0158fff06f616442c48085076600cc12d8611083e15cc0f5c919039a220a09fc1ed10e100ce0158fff06f600cc0f588c50022008c09b88b903d204fc0f08dbe852b078474f41ed839a233a0f5c37b11a500ce0158fff06f600cc04283b310ba00440118231214a07ac43881b512f2224a0f5c5890b2e078446281eb110607b409586511b8d07ae0f582cb1bb642b444181ed836a07344528819123107ae0f581ed0b12166c365859703c63ccc7628f2b0c9642b42e48675086e3c6477f8405222d04fe0958882810b02642cb8589010a0a5409f9300852b026445c85970b12078c0f083c9027f08f4774408583c607840429301079222e2042c0990b2e16242cd823d25b216442c480110046078409b8183010a04fc438841f039a182c8ec88ce827f064470d40af9d16337411a8eb881271adc48940859bd638941638dc6806700ac008801f01ea031405780331ac6041c78a40338022007c07a80c50b2e162432590ad027e041c64c8ef503c23a440198011003e03d406290a9215a10dc2cb85890c9619d40428295012608f4631429583c23a442d9803303c63af407a801100323c4c2e4823710ea445a042c1e11d2216cc0f18ebd086e19d42cb85910b12166c78285d5010a2c443488f13046e11da042c1e31d7a017c0f08e910b6619d40f2829505521a44789823707e6021209fc1e11aa203d47ff837b0b2e16442c481e300220794011859b215235742b182a91622116c6ac844f0a7604fc3688d3d1aca128c16588cc8ac71a4c6b38563039221ea43ac3ed012102be05785970b12192c8568759275502be008801f01ea03140578d6290df07940f3837d26ca4d8c1b3486d87320dfc7ff486990d207640e6887290d321ec0e588de90cb) (ReplayFast.packedGroup 6 0xf7c7fa44f589ea217a287c5070fc113d60e4888489e31d6497d44b7914e06d4442448f85f21d8a231c557212909f613e82bc88ab18cc02d444d86460c9456e444b80da3fda217c5390e390f565778b5b0d6e2dba1e6c23321450f0e0219307027105662a78159035d0e462da8610870f21b4889436381ca11a2189c54b23550bfe17f812b025e27ca17fc9d1025a2b7a14ac30d067109ce16586bd0345092e125886a847b16ec30e805a80230044433423b80221c3a11cc0110dd107ae00886e683cb004436441e3802218da009c01100250786008868883a700442474159802205620e8c011085d0716008862e8383004431641bb802217e20ccc0110edd03ae00880ea81db0044076414f80221712081c0110b450326008859c815f00442ae4093802213c2047c0110625021600882fe80b7004411d40278022009a011c2830411007e02d913e8033004430d85df08c61aaa008c011010a1d02008c5910b12078c04981e1079208c430883ed0046183434a86970022006400f80af1d163ba47728eeb011e03d44378ee0803f024c0f281e1065a0cac47288d30f0e007a042c023012608c42c8801f06fa021401183b10ca1008e06483ab0046040c04982310b2216240f181e503c218341e48295067a0cec32582390706286c29c901508aa4622064c0c90205008e081863d003e23940498231029e040c31e801f0022008c0cc81bb067a0f5409c414f829e040c31e801f03821c7c920844c8383053c081892d11062ee40e9414f820618f400f8093029e070414a823103c607841e4833b03ca0cf41c1869f08aa286c92b844c8383024c11885910b1243920a7c1030c7a024c0a781c1065a02ba0e0c1030dfa18f400f809304620cf41c181e50676310c2a1410382061d0400f837d01264d94311816f0ebe21f411881e3002200640f081c123e6023c04a810b03d615cc40d841b2385070604982310b22162430687410126007c1be93650d22040c311816f0ebe08c42c885890c2207ac2b9854b103610642ba41038e82007c1be936510fa024c11881e3002200640f0829523ee023c1c3810b02061a4429441bb9bc6024c0f181e123ee066414a8ec91d3e08c42c885890032008c30883ed083e10747818f251e1e0f3402f85d50f7241d43f583db2266394c25e915f1e8106de1c88fec82cf101477d409389ea0324049414f803e2392064c1b703a2007c42788690a8621fc0e0409389ea22e42c4801103ca0064011859b03c2053c472801f10fa0df41e1827705161afc225843703760ccc19a823d026e1b2c1f68093096e12e480e84f90a1e059c9d29358812716242cd86cb0022008c09b81e10192024c6e485991bfd06ee45c84f5029e239400f837d03c20794145887d0d7e10dc22582770786165c2c8858903c60064011859b04be09748e883b5072a0e6413981bb0c1605841f686cd083e0d8c2cc80028377071442c88470376210a0a7c4f511ca22e40f181e503c2007c1be828b070e467c45c801f06fa0e1c4448651189e07840f2828b110e078c008801900460ccc19a8161026e0ec439d814f04c21a443b0888b9ca605d467847618b12166c36585910dde222c79f87211c5205b4740414f803e0df41c388890ca20ec419a8333189e096c34e86550ec2236c0a7888b812644340f54761803e0df40f081e50516188c49487610e4a2292444c1e1003e07941be828b03c60d641dd87370d2e4acc08048879172078c0f08741003e21f41cc865106fa4c6428988f9070e48ec34b810b04c1220629a84fc90ff153c87a41c183822a3a43ec1e503c2459c00f444d91ca113448c4239847224622b5c53509f215aa43dcf4d1ee210147b140af83c607840574879a29a40c243bc69d0c361a7a43ac2010cd5151e1f7854690e71c4441b487185764a2202cd12f00b121be21d92450cf22fba16fc2df21a521b6007800b02cd21ae0208eb490cf0674189939890c7218c4cc81cb1431218e0da81bf135d16fe2df8e9088f311e46ae4283800a0a0a10cc039043121861ff8c1490bb10145d5485b8646431242ac39d26510a8e00282a2806714d40194841807e38ca246c5350919203e1278ad480b30fe402c47b18b6e43a22bbc1e30aed1eb60028bf48f4334e4752476f8336422a316c5510c590d761ae9164885f0e8421745658b6a2b12174c01105d10b462da8932857b001416841e7857a1ac20e8c63d03cd040e0088023119648741cb810303a1079e1c2856503cd18f61c2863c83cf07940f381c10eb51d8641c88292562220a3afc1e503ce1bfc1cd83668eb71bf498b474189ea2392368c39b21750e1e2cb858903ca0784144889f26c907060e086d10b2e16443a0875f074e0e1c94c86730eb51d7e0e085428eb714e400c80230ec2419c2a1839f102603940b384d708d11b6e2d986da8e8f042c1444741838248d4434429583c60a5476482371e5d150e3a08543037e219a3a0d27d10e51946437801e838319440e0473b915e06d444646d1836e217231ec63d26c907160e292e883a30e5c43741c583a2071443346cd89ee419a333c545101d06de44181cf036e2394452865183361bf4436464b925a1cfc490456f8ede1c92042d3650abe02120e9c1d3123115969b193648a8706e445245278a6e42e2285c54d0ccd13ee072905e89eb072c44144ef89ee)) (q (ReplayFast.packedGroup 6 0x12de9d084b6927b411c7ee4939a04a257236dc6db13050e2e1c690c887130e241c589ce914b229450a42fd85fa2eba452c6d713c110c64528abe848b4d7c30840bb848a3c4a054c27101b210c405d80a890c3455c08a482381ce208a2fbd33b0bee30644308c10926f0e8c8fc489d9e5e227467845598ab243e216cc04105b124d6678907b1e5d1806300860700b51d9613583810ec914ee29d842d01c2078c227446d8dfe155c23649338cca11a2497c0db002524b632c856e92574cfc8bf492981820a32493c0db08cd24962a892868d5f163496d41b78cb209a40db42c18d5e0b02491c3c91c5e3b02490c6d712cd247e01f8116855f00f4875413197821adc09882ae9233105448c491d80d611a248dccfb030237aa20ac91b082a237a48dc403081e104468249199a52347248ac07102c5224e0038892920728a44818a329057022404180268fc720ac3f186fa922722cc4094911846e3b0a487c0e7038a0aaa486c5db08d123ee07388fa8c8f0304323482b8a8a20aa483c0d92545232e2ff88ca914f155445344f583c611420d5c39f09ea06ac4838112821b43f4717810c920324044bc932a9217039c9a74909943a06d44da490782a6078a480c9011649240e0f48a1c8b2f1b042cb41b3886a06ca480c1cb14112096412831c91ff038401348fb84d63fc4144829d021918ee047810c84db09b431d48f78e621d4426c857291eb18ac01248f38a721d5c2b848f18cb20f2c7c648ef87be43243664439a27a10e492a48ed811e38d408b42cf8c5649d4167882e851f47540d891fb06aa056c0aa828e9153204c072815502b622a20ddc81b266606ea475c759263123a619991d891cf1a6c34e92e521912396047828c81931b0406442b5856a0bb2471c0e50225238627b906c8e3b0e1432185b70e39237e7c48fbd0816347a2fbd33b183217da46ecee11dca10f46ab488d9ea235c421e8f66845b08b4813485990b20d6c44642738b6209ca46dc14d029628da3d4c7a913a604bc4fb47a9825604b457142fb8f520bea46ac043271d20ae0a686d71055234e07291ca91a30e0462148cf95822d7a466d35d15f5232e331869c918f038446348c983d23a5a463c08302292316515862b14bd087e112821f0671230e06c80df004d230631289aa8b2b165445fc32b21f522ee51081e9145922e60898115007a033245bc3b306cd07360e6939326ad22d63148a0e916318ac5ba40b3810e0982058c0b30162270a457c087022d22b61bc88ac87833c5c1e08d9c915b0dcc4ce489fa71a043226fc6250c522aca26ec4df09b9214642880b1016626ea428c94d12611b6e428893d016a25621a0c739068118b6297862c846b08d436d40238b7a008a13dc6d504f515d6893889e89cf145c2ba438f8702499200dc4e700350bee1c782fa8f0301845c945af849e1e0210cc5af04311eee12c903e8ec30cd4329471987e61eea17dc14d05f51c4e1fc8bce88c715443b043a78706024c38c41d9874e0394332871308c507360ec81cc9157044c08b80e1012922a60478112914f040c0d6428f811e0a3a0e6c1cd13dd2296565862515a1228e810902f0cc611a244fd0e104712216015888527311a2e020803f0d16478244ec2431d3d225e1138551224646bc18484e29113222474848478bbe211a449d1cb097122461be9266891f174c247488f8c0a016a446c5bb05d9222675e82371e251f46135837d0fa1221e034902c910b188c96e48838dfe305a0bdc17b1cdd21fe2da92e08a0b1414894426386b6049c131487d87324a7c19c83b48c2b161430a4245848a338a249c1f922b1079e24981e689bf433c26f46e5a0421b92438c3df2385055e0ab88708dcb304c3f041e78dca079a3f0c2650fc20972437c1fb04c121ae2a881af02aa03b23e8d00d0fa20a2a434ce931d7e08dc78f4867a6c23b9242fcec91e5e08dc74f48058b02201242cd205051908a630e8c36844f4084416924b044e08a489b484f89ae470a423d2a70ce5210e2eb858d0381207614785bd0511105620a84091a011fce2838c3e8fa71f4c4af47f1a20a41723f5c6eb06311aae3558a608fc316e430547d389b244c23e8c04521611ebe22c84d08edf067493f404b809624dc09589608ec70a3c146804704c51d868ee84e28ebf3f247e38e0f1f12128c2d786a304e50afe15f92888aeb154c2ba444d8ebe113457d46ab8d5629423afc44d0ebd057e0af8157004d1d7e1948ada8e830c94587473b95ba2ca435b8b1e8e1f26144ca86b712c51ba694b885d11863de2373c26f05211b2624986b08d7f117c27146bd96a62cf41e58b608d571adc51a468d85120a342da920288e30c8c23846898d1648f417546518c8618d402d429984220a6217ec2fd1075192e2c291d28c7b400c5e044b7896e1eba31bc4b70fe515fe25b857e8c6712dc3f8462f88321a72061c0c301d518b631291928bf3281c0e489888b8b1d449d543418cb20cfe312847b103a1a341a0833f1fd50e861d080ef8e9a03ba2d1c149160d167620d846882b30e7c0ac809f23a9166e29b8b5882d31d440b4459981ae3f9a2cbc493157506ce2aa8103036515d6375909f08b2138a06bc0dd01ae009a27ac0dd253912de2ba84b712f213d22bac57511cd164685f846126a116263e887d28aeb072c442455d8a721d722a1c4f70a53) (ReplayFast.packedGroup 6 0x3b642a38ed296b7413c12780f296af432440d4b518ca604ec025870f1bdd2cf659e896e969b208c5478821169742f45a1c96f1683072c49d4b3d839227ba59bc47312fd2aa67a28f5307ea33da505c0cb0276113419b8dd11aae012c05887a8875f04ec1d789f9009626446f4867d1bd927e623e8475039227e24b8c6ff0a2e10cc0f5855092db04b45544823a16e26344bc863b8c76208a4b5c901131925a60e48a0a88ab190422a48f192d225ac4b8895b12da11cc478463b83962822081c26d01ca2a3c409835502aa056c08191e10c7521661c0828d10b20a22598c33117392cbe6ec818119cd2c963a28b528cef19dc5928f750d063dba592c677164a19f47b64b258cf219da0bece5519ee05f47ad47ef809a1fbc5924b2d9d224dcc5b68cd896571bfc50c8100964b0fec2414aeb8a0e3a8a45fc33b067a0ad61c082b490bb14e438e47f790c61fdc91846e98b2a0cf47a4833d10c648c445f83af07de3d52079caeb0dd22174079411982322de2571c32d1601211e580877d837e072c4d4446389fa02541f3907f0efa477442384628fef1fdc0df8ae28407080c8a54b23994a32a42028cac960f2c1c5404b1ba46211cc4d3c9a7039606d45204af795ee2332193c32d064e2bea58bcf4b1ebe10f46b74b1589a22cca524c8db02922922589c067083647aa588c6f115ee37c2585c2cb15e12c2639b923514312c1e196832514f52bde0e589b094fb2c5457b8b1b0fc62c5a4daca7d039626d2580ca4315f306d44f74af383722c62577ca5d0e8a2982575c6e915d6101c1f78d1295d734141fd8f7c95d3035c8fd46e7870a18d437341b9949a06e44fd45118a12144231fcfd31fae18fc7d0477b8a121dea572c43f087635d2571cb270bde218a570c1b514192b7e197816495b706fc52e4a0195e204bc50047998a721e6256bca99164e2b563ab8b7095a7023c43f4ad19e6e4c8c79748cd919a24945914ac7958e072c4fa4ac792f22c4a2aec5730aba15b2562d2b9265d292e4278572947315243ac86e2938327cc0f489e28933134424c49bd8b024a024c5c53724e5252652e8a610c4a2932458c253273510c621888b10c522522458c8b116a125ee4de862713f923164628a4a92a3270445a89f8921321345d9897b12a218a44c540eb833a030c56280ea910b052c0a68a3881f30c8c58640c3818606741a7819b1186037c1f1804f24ce010c9248b78818706741a7819b072e030c46180df07c6013c1da804316f2058c5e39249065e0c24563858f0a1a146c0cd84b309e62422061c19d01f22214061939881f30d840158623069e4de45688bb3159603e401586231d0a2132568c19b26b12b1e8c492c7158d2b2e3ac921c86c3013c0168361069e00ac31192d2958f46249718b9517012b16015862306c20d3c005804f005a4b4a0fac32305661adc0fa4ab39bb60604674491b99de05d472847b3923606340c18cae8c5b18b43d9930290eb1824132463187020d9c3188875017a0f32553d33f222127fe553821115651e76306907923411b7624a928904c7098c1a5828a879b0d2c89642f7880e4b0217ac2f50d460bdc36e8001103e1e741e641cd839a27fa560c1cd265524060e6890087ab07341ea474b839a1d2a0e3c1cd038d120e0e68482931707344c54a0b839a282a55fc1cd169523f60e688fc92f707344bd4489839a1222243c1cd090d2aee0e68ad293bf07344ef4ab7839a2c02559c1cd15f12ac60e68b40955b07345b149a5839a2692554c1cd15d525460e6895094fb073453e49d7839a275a4dac1cd136912060e68480931f07344c749cb839a272a553c1cd15ad2a660e68b6a94b7073452d4a8980e2018c21242439862090c5c249ed9bee383c1f98e02934f27b40df89a694f31cf450a48818276055c27e454d8a9a15cc440857094eb027c08592fe93572ca40df81cb135529b613593131fe1213e2a4881301ca213c2b849bb8dd626ea50ec4f71439297e2da91c494b31c04381805a874b0e948f4479f86921e7a523c06707d528260e68a08947b1c8c51bc45b09a128ce5308a4d06ea2942515c1cd251e2402514c08f022d28960e6914f120128762a492609233194c327870f109a3cca46fc6291479105648c8415143a237c2038f92943b104c9b34903839a240a50dc1cd166d2476810891d205d1ca62a987288c7b18f41c94a199432286c3a2873d16e5286e5938739165528665b88b770e7e2ca250bc1cd1531283e0e68b0a93e7073456349e3839a2bba353c6a70931274e0e68b5a931b07344c649d1839a29624e7c1cd16dd208e0e68b248943039c8a088230d7e12824e2c0c1201926fe3ce91a29377057c27049b38bba0c624d8c8a5140d24864908996935f018c0b149ad87320d1a492c92516552676095812f13cd266e03181148e531ca427048ff84da23fa17ec6d705f9248e118892282630dc40984909a7222422492c4bd119913ae27591428ecb02f43b246bf81c22492160c125058109b605c826c8aa3154435f4689870a1a22139c03704e5266623c8e90882b139420a49838fee291a4bec0e70219254e4a990a092c3357c7904953869a254a4abc8bb12ad256608a823b022d255e0988a5092a7039c90d494f963e0f2c58946cb8b761b2a4a6c6b716a525263138b56927f3f147c484411af5001e003857523b9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47221b4c9d10a9204c41cb92832422038c36a90ff0bfe0c2c31584f115961d641b4834d0dc649bc15485230caa18b45168a33135118b60da89c31426285447a89fa8c570c5450645ff8132476456a8b7314ba18f45ae45df8d5e45d2261c9d101c6039c2a59141219a471c87c43b99e5619f479c42e587720b92098c1311c7e2762098c9d1242238fc158405594b20152086c0e306160ccc4e88e3f072e13c43ac810d040a43fc09885730bbe217c376841f0b0a2592250c9f30c4e2a621e2c333072e0ed41a6885481c7038c480421f836a2982071c0e3072e4a0c9088a61042f06d450941ed8eb244320ebcf270cf23ca2086c39703d9038e0718217021a0ccc0738113022a458c06f899b03ad07b656587590d360d342b9869d0b6a0aa427c821f0c2107a629c8900826324d466b91f681c7043409881e9073a0eec1a68ac1073a038c905830903d907a60988e3f0e0a04340f4813b0666484491c83c5056204ac0da8653145a28cc45d92791b910f1690881e91c7e1c140da86aa875f2a5435b8a72826304340f483af0e6e38fc1d9813b06660c7c3828653073a278c4e9801b02620f1455643af821a07a41b5d21107661cdc71f8333063e0e741b581b514a10dae90887050ca604ec09882b1836a28d2098c12d0d6e04c49388bd517a606d4158906911750c560da8a5c83d328240f487590e6e1cc408683331c7e0e7411342e58c9e2bd4550843111922b3a14fd30317822d12113d211142a27644d48a0d06e6089c07384a1219a43cc8a08b1317b5089e4fd86250a5e009432a890701ce409c45c41e994121cc408683331c7e48e44e181e912fa26dc5068a1513b21ce49964205840a43f410ec041022d086e2c3809483d30e741b583ba83af043471f821d01be089a086c953021a02620d5cee71dc6071c6cd410d853e0bbc1ce8e3f21420d2c1a7835106fa0c5418b821b054a0b9405483af142e04340d58115022600f40af80031206075c0f481b513ad0ebe08981e302460bfe29b842d176d0b9671f839d21420d2c18a82a506fa086c086837f06d21cdc32a82e505fe1d643a883af0bfe130c1a391db083a107c7fa45ffa1420dfc1be82ff0eb248442f5c5eb118a06d44a845eb95922b3423dc62916a50ebe1ce831504360ebc237c46f08f629a4549447b8c4e1894532446f969e299c3158a9c875f48441ce831504360ebc510854b022a044c45c803d0146119c44c90670a46009454f43afa422288c0da89b8868f3ba474b82411e4d0bfe850837d1c7e0e741a58315054a086c0868115142e0bfc4e0800285ff2e7c56042ef873a490a14fc29f239d0b96349864e844f0e7441241e58dfa2caa0d9c5cf234d0296052846882d7256c0e58930814b02941cc862c82bb06040ba8dbc81e332d40b68ccc814b029443580a50aaa06cc23740a581e2029441183130aaa409494f8a8f035e23bc44790c9103605740b58759169505ae39b875d06f60df41d980cb0c9e04ec48c8c990082061c4fc847b05fe05ac55141879dca060c6eb415d951e0d341a5819b10420e0c3ad8a0a82b704ac0978a0281e343fc41140ed95e204ac50040b1866a0b92052c34702b605540ae80b110460c4c2aa8469219211947ec80d101ca03c444780ed08561dec05288ef116a43fc0f28187012e089c07983b50591089e411833b0eae089a0c3c82301620d1c0ae815502b615547ec8469111e1194215877b11de432445a90ff09b2079439b80f1014a09dc18980e501da0d6c0fc82ef075e1a343ab8b591fc21d8409d86c9030e25dc17f85ff020e375a0c3c231104611a42aa84650ef613640aa80ed005223bc0728fd902b60c4c25e8b5b0bd6098402d8e390b3e3ac410c81f30f161e443c6907520821fec0c3836513f22cda346c4690c5b03945a543af83f20ed4133868b05922d443eb83ae85df07e418f83b504ce1a2c22641e5862611a407280f1014a0bbc04b861309e21a5c19d81e50592215c0c1818119e633dc1f78cf485df0c4c39b846901ca03c405280ed219207e417788210fae18b44c88b4111e118b60ea8b3c85df0bbc0ea81c90bfe27bc0558b590d190bbe4bb893b039625bc1da8fe105de04ec02588568bff07540e489fb13de2d647f08a0d142618b44ec41e587861d8a058d36b10460c4c2aa819b06ce2d3454791d5035e34e447780d110d6055444785ff016223ac7ec83b5044e07e40f2930f0512161436c4227904623ac94f902510fa025c1138613040203cc4bb91f3151a2a1c5458a6b06822a0a058d0c910460c4c54780cb0bfe23bc5a683b516b2193c0588b4f12e623bc189897f08fa32648b590d08163208c1898a8f0aaa06bc2ff8b4d16b2193c065888f11de40940588991121225dc2398d5d1f961b6c32c8850916b206c41140b190462a3c5ac80cb0392270c058864f116a358a4f8c1c913f51fd64fd81c912fd11ee32780cb0fea25cc4bb847b016207246be88b5138525ce4b981c913e11fd64c88b4f16761fd455c4b518ca62d4443d81d50e750bd62e982f4911f208c62a84d9218d17fe5478b4a87bb17fc447421984320f747e483ef1f3d0f761fc83f31f2108667d68f83080a3ee20c3c3dd0a8e08640c38e0487bb17441ee42198a8e061c7d28d771efa10f410c45479f6e3eac2028f8087bb0f7402f854707f2061c76e45479aaa) (ReplayFast.packedGroup 6 0x168215cc157066e113436682c91ba21ea42398f631e8a072c25189d4800f188c01584b909be145c47f8006856b1c44480927b070a0ad4176868905720cec328808107d24ebc23444f592021f5c93d84eb941a072c593430fa61a4c2c356830f0de1139e27e856c89bf124425c42b185920ac47fb8856898707042349109057d12ce91a890083a7210c8bf400783a6001a258c90124f61f5c4d3848ba662244c9cb444f891a1c4441f44279a3a05fc66043d58016003c27d816286d707a429c836a879715948e24141a16e25aa000c4810e961f6c0008140878b1d6417743bd924226221d7c6530b1e0c546f743938a8e0e4c1f783f31f8d0e4e7c783f91f39073627585010ca604ec1ea81cd1c390c9e1938b06870f2aa494a8cf307f63d0a03ec07d05910dfe351827286e32c5c6b4843b1ad503ce21280f305910dae85b898c86d30f2c1644323a5ae12e217ed27b12010b2691882c9158e25da164c1c913e90b061a5834925890ac659182b11bee104c6fd42b1881a101c707429b853627b20e6c1cd12da275a14dc29b1c0a0fbc6fd429b87f20a6a156ca3f036a27a214dc4051be9034e069829b209e4c14069904f082a0c2403782ad108a40ba156c29b0bd2179c2f1915a81a70a6c184824f01a621e42aa91050f26444a069c30900de093c14d85af024605843c980d3012d070e0e1894285370a6c18487cb20410a6e82782ad0562109c50d82c105360c2416482fd17520e3486342fd8a9e19d42ae42c9a09e0ac421382ad24610b0682782b1084e0ab450d9231158e31f4164429b8612413c1588427055a083c0a18a1b0ae60c7c14d42b1a09e0c241278421070d0ab6827830907da17dc127838685371cdc59c8a1b166a2bf43a682fd167d09a6134829a855309c415481c914050aa635b82a58392284a138c271054a1aac0da89d884e309c44ec42a592f227640e4896284e3072c39d422d95e22dc435b8b5c844f004431842119d2e1c1c74d413393be08444e540b792d602dc1de40dd8aaa037484c40b782662a6405b875514b625e44b4898e816f273c0998901131a0dfc0e480b7134904ce48087ce823b10d40af84e681bf37643418dda81870bbc3ac839725060df413591d1023a030c14482550492494c53682a88187047417787370186242c08040c3872e038c94182ef0eb20df408e880d23a202a409d80c1018608b42c28623005609ac1b3930f002e450404681328187474408e80bd0152203409d826b06fa0bbc90880e3072e0a2c47c825504920aa4153845d0186037c4618367205a0494113422da422188c324802b0e06187c30e866f110e042c1608227976a219208ec26b054902a6177873701c60e5c054826b23a204741f68101044e0ce47f9876511862182113c0a923a209ac1cb82b0826700448e8826b06fa08b49178746823b02a4135837d072e038c156853509f21b4c57585130a2a0d9c259811d08ed02a66a384f921fe450405480670e4647ac24540a9815209c407390f3117102fe12d8612815302fc054801d01ce22e2054d0ff01c602fc054839725060bbc3ac82a5101a0ac490881650c9e04cc3d985a1093a0c8c58684df160504ce5fe808d010e230c01382a70226028c391909281b32dcc5b28b0c817f038c177875121fe1bc40548759072e4a0c90880d90d8605940a28133017e078c4619209022904ce29a8117241213d422791fd137a08f206cd1c901520bbc3ac8397250602fc06c88c30266045206cd0ff01c6484406c4133a412078c27a8b8b23f903660b280a9033a491c248835f05fd02a629a82ef0eb21cdc1cb928301b202a48a0803f2412009c0ce8133023e48cc5c584b109f2040417f42198de248c410c89b1036a089c52a8a6310b628ea1a6cf351e7619e478d40d9a3920e5c0718043271a033400e80d90f82203409b4315875e2a7a177c39701c60bbc562430b825604b40da8a3085df0e5c1dd834d01320ac6073876b22810a96071839701ce218214fca4911b62bfa113c6f12462086415889b0821b298c39c8a6081c70e5c071810d0e6e02641dd830b053d087e35581b5040f43dc50941ed9b7205d4658416982ea32ba098c13b095a481a086c9d102d227441cb92832422043410f8131021a0dc429981ed040e18b2112c5850e55081e1b481ed078a0e5c0718227040e0ed4185926b04d609c407384c31171081e33a83c51c7e038c1cb89d12506177c098834d06fa0bbc935822506161bb42c2864b0c1a081c18a82a50a96450408986d322c50c5633b90d105ca0b1c79586831e650a7e1a6926a844f07b471f80e3072e2744941836902621b5411391d1076a0d3493582250dda161410384c3053d0b961098e94853f19d4172829e844f04344e880e3072e0c2c935834d06d60eea0f6c131021a0dc407189d124221b540f685ff063e0ccc1b59239036a255a0f6c9d1021a484418a81ed13a1043609889d1072e4a0c90880e30daa284c4d48a15072620e44148bc11406089c50688e923b204344db422793a20e5c9418a131c7e19d41e2822686d304c44e883972506038c36a83690c7a284c50a8393107220a45e090ff140518f60da836986d204c44e883972506484471f8a61135222b4299862d8c7a04ac316463d872e2744941921114c219d43db92b1145a188c4e289488c5b20c43b881970156)) (q (ReplayFast.packedGroup 6 0x13ee287906689eb13d427d8f8f07e23f0227dc3f707de3e5a27acfb31f0205f47d544ed87f20fcc7c744e98a96249a273cf9d02fa3f52112c22512c9130e434888902ba05f477c43ed9d263a440be8e8c80ff0fb403f44b187da17c2244c3ed0be9120e1f68482890f0fb4244448187da121a1e9c3ed07a50f3e1f683ce87a30fb41e843db87da0f6a1ecc3ed07b1105e1f684808593105c164440b88160b2223ec5ef0591103620682c888131024164447588ea0b22209c47d0591101e20382c8880b1014164441188220b22207c4e90591100620082c887ff0ffc16443fd87fa0b221fdc3fb05910fe61fc82c887ef0fdc16443f587ea0b221f9c3f305910fc61f882c887df0fbc16442f588260b220aec40f059100061fc800081e30574078423384660bd2245c3fb0fdd11ee2a989ba83bf10140ef40b186f602c217bc03105ed0abe04688748367042c157405780ae06ca239ca4b1045118e3488a5e874f0dac1d3444fa1ea24020f0c36b03c110e6920890088671e640a0442786d64dc220ac52f0871100e3a6854087532d5439e8b52872705b40c18e54870f096c8a8438584064b7a0bec403059105ee0bd817c86cb3b9477486831dcd0d0e27682c8865309ac1be839706cd0ba6564847a80f701ec16441d7a1a20ba40eb430f99c6339c33e8cea85d3434433e86831e610b8e6d08ce701fe3c4a16cc0f308c21a72165c5db057328dc1f542b792de0ca44b142b58592165419e8097070d0a6e0cd828f933e070a137c0870102009a10dc0630435089e03187ab23ae058a101c00f002e02520c9c67f1dd505ee213819302f508062f485dd01e507a61c382c883a711342d041c592021d5c04c4135882a10a41644007800e02f4457813503a6240493d8595000e002c1c281c52576074c18f8901017a49ec3eb820105120f341938203239d04d600380bd044e04440e9831f1202002c027927b03d203cc2ca8201026a0f3437383e105d1089e0e9831f000e240493d868b0b29087622f8a37094e1a9a0f8ca430e7e298a0e9c007017a247c4808385000e02f43eb927b0c8e07c414683cd11c607a4024808903a60cf416c8711103507c605e821c83a70b2430981d2826b1bf4164800b001e01240798415026a117c51b8b3283a73b840e985bf10c5074e2028d6d087a2bca0e2c0bd0eca23ea0b3c473059104e677386871dc9035620f80be800f001c47180d48207096430940fb887e40a2049cae310c5001e00380e501a9002655980090cf2338c0c08dd6801333ac0c08ddc800f045448081e920ce0e1400390150e9210bc2a5927b0fae002404992cf06aa09ac13791d501f6106c36986cf08d103ee309809500ce1fdc37440938012024c00380d503d20e1480a8115011a040c164890124f61f5c9988337089a3b9c09c80fb030e1a0c0b341399bce10146f2410392021f5c0f4871d07d103ee578812b141900263238115120207a48338385000e40543a4842f0a9649ec3eb86fd0d8e1b0436280090d9a0a3c0e081d30592071407d87c500221ebc4d38af308e60d9207dd11308c500264808385085e1b1c323811503d2419c80a874924f613f4046841b08d2195400480d526620cec19380fb119a29f479a8f6508763d3a07dc1cb13623bba06ac90124f6211a049c90103d20e14003842f24f603ec04980d520ce045424584af027613f417082e3011a107c27340d581f624040f48385000e40543a4842f0216038400886fd11fe047c22f80f32402152c290845d20ce12bc11d80e5012604ec1708319096224040f48385202a1d2493d834d0efa2332049c901070a001c217854b03d21bf406a80e111fe042c008811f20ce148422f84af086603cc2ee80930275035607d890103d20e14003842f20ce045424584af00ca1ffc09d84fd0fce0b841718787011a0d5413580d481f724041c28007085e1f9c08180fb03d224041c2842f0dfa045436690ff00ca092c09d8b7b0d821b141a181c0820707a448080070a961bf407088ff0476042c008811f0ede43fc22f8551086604ec07985d903c103ee48087d703d2240408a86cd21fe04ec961918505c21b1417181d304bd001e480927b04da191c3eb81e9070a09dc37e87050c46190c14282810056001c25987490e2203ec53a90670536113c366813b02724b0c16483e905860adc113918502060b9c1188331101e0ea4155890f0f5e1a841c98eb10b621ae40f8429b920249ec245884681f7240493d9397108d001e48081e910360a1413683850e22001c17693490cd623fc15a40078dfa07a448087d70a96190c3a48711000e0a1427a862300560a0431a927b070a13ec00b82b90536042c83382cb0d9a0c3c32880fb07c226740798601067a16546e842cb859213f44408a37066e11341c3429b85721c44480862300560a14321927b0fae07a437e851305920fa483384fd1102130c19b844d0f5e21ec14d82cb1d61144e15c80170e2224043a48281050a49ec0f483850d9a4d3c187833d0b2a194407d899d1ba113ee47f808f118e0fa408a808100c6019419e8ae909cf0f2443143e99c6e243430542b99202191c93d87490e222b7414082850a9607a41c2801705720c3c32884e701f724043a4864724f607a483380fb26621df207dc337089a2c441f48a75011a107c8d080fb0792163a1f4d39702ca) (ReplayFast.packedGroup 6 0xf3c24d924e803f02ac089808b00023a347488107083a3a540ef931b05c90066748808b00023a4c25e800300320224046810b1aa23a340c28dbf010a38b42608e8f083a2fa42308e951d060b942e481508033000400c8e8b013638b40698e83097a000c00f80511d1e173c1284051897a000c748808b1d1a02746a8801f1d1e107423080511d29007e00c8e8b011600041eb82f3003d027604d8e2d00323a2c25e800300c20004749823b034a36fc118825b22363a5204dc08b00023a4c2608e8f083a3a5474685a500323a2c04d91bf1d06172425e8e9100061184172806102a212c46a887f9034a1e54118814d100d006625e80031d22022c00c8e8f083a118474a8e8d1d320b942d285c302a212c46a887fd013e1f7420b843725fd006604580011d2612fc2608e9d1c5a02dc118809d06220064741879b00be17542a3409d80023a4c04e818a816f000474984c11c5a21040c5409d80023a4c25e84c1116638b200fc0011d2612f4260809d00023a4c25f84c1003e3a7204ed2d51c59022e00083ec80a30b940a8401985e20c4400c401f861a38b200cd13b1d050006000801f003203ca026c17100fd00667488001199e050400f801905ca041427b8461030205d46df8e2d1512477a00cc001199e02dc0828e91003e3a5400c8d9101fe01340e38e8f1d1a1694018805109021f7c3bc8993046240440454051999e041400f8e951d0647cc2e4807f1006122200cc01900a23a3a00cc01f1d2a000400c91f30462365405b8dab2072333c0828e9100a60f6413d87c880a3000400f801923e6333c05b8105028213dc04e40198002333c05b8105028213dc0288e8300323a3c04ec457011705d471640518002333c028801f1d2a17240828e911d1a1694018848910021ddc09e40198002007c1eb80f2800304140a084f71d22007c74a841b00063a3474785a50b8e000400c8a85091235443fd87f90f02404c83a81e6803304140a084f70006018420d8e8f1d1a02dc748801f1d2a1eb45f882e50d0e1a0c74f8e970ace15a4108808d0116093c2fc8e83013a354404f802700323a742648e2d024642aa00cd1b708ba161400c42119d221e046ca8d511d06027638c809c8003007c74a810508363a3c2e3814109ee000c7468e9104621e046a8843d013a1ee483a80011b2a084205bc105028213dc748801f1d2a116420d80031d1a3a3c05b823107921e046ca8d5104261c4a05bc01f1d2a041422c841b1d1e3a340a084f700063a4405b8781183e354205bc01f1d2a041422c8e8d08363a3c0a084f700063a449d887fb202602dc2bc44599d160634667425188c23a62000c21300010846741805f07b1079e1ec80b7813a354402e805f1c5a3a0c11d824f016e36fa082c01f1d2a3a442028e8c816f060c745401f816e333c20f801f1d1e3a341f78e90816f3a4400f8e8f016e04142ea8e8304a20634745413d821201fa082c01f1d1e0fec05b82311d1a00c40298109027a01fa05bc2111aa2041400f8e8f07f63a3421e80b703ce18342e08c05070f422424141e7803e3a3c1fd82111aa20414746843d0062167c1e881e70f7909ee3ee80790901084600f8e8f07f602dc746810902ea06340c08e2d1d1636fc827823b1d0636442ea848b08763a5c2da879c83cf1f7424141718ece1dca05bc01f1d1e3a3408480b6827f17342ea8e991b2a3a0a05bc67505ee02dc74b85cd027d02de33a83fb09024224602401f9d22106425591071c5a176c20c91ed238e12f474e80b722fe184c05f8e9b0462094c3518e8304f6174c25d801e816f441c71680b70b6e0e1c90640b79d223a340338419016e10ec21e8e971aa21a4471c810b02e102de8f680b7220e38b43d68bf103ce11843d786950d22364429c8e9f23f608440d382b283cf2fc405b87ad23da133417f91c71d3a019c20c84031d3205c416585691d3e1c845aa41719d32471c74e8067220e38b420c8d91241e096c1298e83055609ec18c9186816f176c88384191d22079c0b88d9109fe47b403384cd1d1a12dc28080b7239611648888611230a3a6c25c85b51b7e3a5c251843b1561140625b8e9108322a640b38abe896f13fc8f684190f5a2fc425b44ff9d22106425541719d221064255841908962fc43d68171096f235c28041719d1a079c74e841908c23a642e5806d1d22176c0b891110c22461474d859f0b6a36fc3518e97094600e430c843b11fa12da0b8ce8d03ce3a7420c8e91220e38b412d82531d1609ec18c8171156e36fc21e86f51aa1116674c8e9d1c5a034422c825b04a609ec18c8e8305560a5c55d445989563a420f3ce910832471c25540b7883202dc26a84fe816f1a5474f84190d2219d474891070bb6079c22c85e72222084405b45e78832096c255cccf080e3a3222cce9d1c5a3a0c17c8319141d079e20c84610f5a2fc40398723210e19a43308459114644e41ee81e7095614022f1c4d50e6916be18382d286df1784230889f07d50ace9d58a4e84d30acc1b782688b4328bc0da89cc8aab38ec72682971b19114e2298e7b02ea34b2229c18f02f2332a13ac2751282114a1bac99512fe24ec4c2837512a9154e030937e8aa3019c234447b892a11ea1bbc37906ee270a2a3c7cd07b115061a18b1e896b1acc25a83148a1f143c4c8451586aa4bb43cf451393062882287c47d1295))) (q (q (ReplayFast.packedGroup 6 0x17c3f4913b1e22428c72282f11e36136437942cb85963bd201dc03b1dca45bc78c45cb961e2bec3a28b0c83632ea485f81b1085e1d72258c2f909610ffe2e58f871a020ffc7bc45cb8b96102c1fa8fa28b97343c1f88d1c854f0a9c7c545c39d9e0fd476a44ab89563e3201ac25b0322181c77a80351e22338c16591070b5f05d47224539997205b465045339a4a102c7e044a180f6338a165cce307ea3c12153cfa707ea348212ec6251355079e2e985cb0ba23b5a0e6ce7302ea34820dcc7490e2d06462da85b70c0a181c2c085af020206e454c81cd169e11d44c8819102fa10ec20383ef18663c2c0f3825b1a5634dc2b481150f8a0b2a0f3ca9908ea264421d83ef1e160da40f391ed091a2d720f3cc33080e05f40808d2b1a6e1f842b48a3d0229064630381b90c0a07345a78475132206440f3825b022a045c66f83fb030205d46fa823b1cb1079e303819103ce094c66f83fb031a3d0a0f3c1b90c0a181c0e68b4f08ea26442dc825d010e16dc0f385b5022603ec0c181770b6a0a9c21f8d4b125e34fa153cdfd125e39820f3cee1132209740858a99030605dc7218dd30236089c246924e832306e43028607153216e42db82a704b6094c8f6848d243e06448f684a1097a3abc7688f4703ce08cc26d8f98894312f488384d51dc205dc7188e3d046639920c8cf4d032205dc7cb91071cc50a9e30385b719be10441538f97220e05d473142a78c0e18140dc81cd169e11d44c881150c0e054430381b90c0a07345a784751322045c88385b70c0a06e454c8607089612340e68b4f08ea264407093970b5e04041538a370a7215a41168853134d0a9e8f1804316f1073630281b90b9e2a620dcc6070b5e16e42da85b70c0a0a9c38285e703721fcc22889290156170c504853309424ac441887710a7a04a433681cd05d60cd431d45c38b6a262c0dc456f8cf2170a0dcc60702ce179c0dc82a70c4e2af42da85b90add06e630385e7054e16bc2da8605037115be5bd89fb151e06d452641b982ce1c140dc8979149a1f146198167157e04042f68f371df61d440be840707de2d547908ce91e1615bc496856904a6195456c82cb055506e60b38b191e6e1d7441e81b88bcf181c0b3841312fe181c209898d0b9f16d44c542a78c0e059c20985b50b6e173c153898d049a262c4c042a79202181c0b385e70b9e16dc1268b528367152c30285830b02021c12d82530366033404c80a101461d4423586730da20a9a2f3c5b5131624022e7c607082625ac3038167082616d42e7898b12fd173e2da898b0c0e059c5a985b51316059c2db842f06922a3c57945cd8b4a19e477e840719d5170e77e83ef1e1916be30281410b6a16dc39b87170c0e170c5b881411316104c0b389810b5e27f40da8a4e8b87181c2da81411316170c20981670e722d544bf883d0b9329340da89fa8b87181c30285b70b6a170c0a087370e2e1724429910d027603b41168e248b93181430385b50e6e05042db898b169e11d44c887170b5e269a2e1c14113161cdc38b8685169e11d421d89910b5e2dc438385c30d0a269a2e1c1410e6e214c886813b01da37fa2d7c979107a28622d2c5a507de0fec68345a59efe101c68a4579907a15e22becef907de3c222bcd23f108d151e23080f28a03023496542ad855a06fc0e589a287db2bcc31489c3039606d41f644c18a021304203840519f114067a28cf7081a3d7227fca7f037e287a260ccf305ea3d2225fc07501e6135c0ba84bb9ce2101c72f44b788fa347a258c57d0ba626fc40f44ab87ea101c7d4448b87ea399a241c48307de0fec68644839a36101c7c2409b81363eac69283f51f1d1206202840d1a4911667e28457880e34ba210c405081a348220ec4071f91105e1b48a4c87db289c46f8a4087b7101c2088f94879f3a4494d803b1a01026e04d8f8107f6342204dc4070135015e02b8a9686e331c443680cc81f72c5c07d8370875f046c11343a992a2270c314897a82d305a40c0816d198d05a60b48db686cf1cb41b3431195da04b44ed42f3842604ec17981811c1a101c6fc42f38312102c2088df685cb2a7c550873d15010a5e1d48b1884f729440da81bf13cd094658081cb14f1084e71f8211a53e211a069caf3039e079c1b48a51036a06fc06941e79cba05dc7a341cf8efa15020c5c78910661ed438589ee82e3060c0c2816d1cad054601a8ef71e22101c672413f894a17e209ecf031e1e0fd4678413380da0b2a087c537022a045c03481e30a9610b40ce9314820f04043b7410582760eba069c9e706d22792064c34306d2340a05bcd0b07de346204ecf911f5a0fd4693409b9a2e0fbc692408b819210ca02bca7b0dae2a82028c8cd039e26c201ac035082205f466f403599c6102c77a401f8c32015c2e78297101100660008e930032063c66740198116000474987ad17e2007c6a88019010602340858003032205e40c28e8b1c5a36fc069811b1d0620ac08780a1249e16bc87f902b126e31bc4da89ff039604ca00cc01f1aa20064748808b006a413404f92ff0bf2287485b40358032022c4c68989143a1b3453a8870803f3a3400c8e910116041c21e801f131a262450e897e803f0004749808b1d1a06146df80ab0226007c74784211b16022c046813f007e3a4421e80350032046c461939b1d06017c1ed87c72026) (ReplayFast.packedGroup 6 0x5dc0c38ce31c8a00fc04283ae8ba70cf449145d1864e0cec09cc1391de1173e86681408ab7050481b855b021647ac5ed45b7a03205022d2c67d122115ee20d855b828214dc81a810b21e5041e0a08537020e40d220ec55b083a349c2028d32883b103420e455b9f3e342c17a8f9088030fe42008d26844f0504021823b0236089c87f905c8aaf11440c185339bd603ec3d443a9875207244264531866a1d72103c20704e111f603e8b970a1e11f427ac1c9141913760a081010e6e14fa26cd0670281127640d814086f3396c73383f31ce100ee01d837912fd126e0b68e10891b19f479e447b8c2600d4305447786f60bb223ac80514ed10c60329138882f430c37d420d841a0982208c09f0d75103e1f78cbe831f104c333410d821a29720c4c18f1c8d03fe0c48d8901fe375a1c3c38707b10f9e72286871c91041e29b881b0e6e10b42a586bf0d9a041c0f1437982ce00ec4c843759f8e3e3c2048fc0869f0d3c16842fb92c2156c55e429985ca0402111c12b1366182a0a1c41107ee05f467f412b8c2600d480240b5804a1d3c4cb4025816a00944c88379036a26343ac897f0a62250c4b3839911d64ae449e896302560dd40cb883f0f060bec4c440b5816a06d44a140b5931a00944c8875905420de44bf85310a9e4e9c475929f0132050c474895513120c7c05a896312960dd4095856b032e103c03e81950f0900961bc897f0a62189439c8223104e3f8c218802508ea105c4bf853106f21ce431280250446209c3d183e712ce1ce44c6894317520e6406890ff130a11c44b18fe10532252a23ac7391312306c1f344418096384a218c1b50cb20f9a20bd29f12850f9e49c8942878f3d640c6818302ee346c70587431cd90e4e0d7828e87033dcc7a883f31eb10d3e1a7817d08123c4a1a7cef502ba3be2174c1a7082e2942168cef71e3e101478842c785b20452162c49703c50ade24385fb07a10a9e8cb80351c6d0a4689184dc83870dec19a8fe103ee4dbc41b9224837320bc38441b38b4a0a9a0c8c33d02f505fe19e84c082f705ec0c68183194105ee66e81811ba1055e7cd83c71f8905460a881571f6a0fbc7e24157880a0fcc7d341519f363dfc1fc8f8a8077104c23a8b4e806b06442da8f150282064401a8ee50b6a262c0a885b70e2e16e40c88e91006a181c1188f1d1dea3c6401d8707058e1e3c35e8815093615ea0a8c035032216e42db8607046206cc0a081510ad23a440ab817b04a600ec3c58ee50f2a05dc26c91071c8905ee39b8101022a05ec16541578322181c0ab83d70596055c1eb86070b6e064401a85b91d2208c4129803b0f161e5426c41578c0e064401a815102ae3d4c8838e5502ea0e4c67b8de700ce45a20bdc5570266112c23083570bc5055e0a081510366181c2db8191006a16e43a8815702f606348838177198105ee0c68d0e82af094c782910723da019c3f5916905d611320a8c1b3028216dc2da8035032216e43028607058a055c0a8898b1d2206e4129817b107a17ac7e68f5f1f163efc76d83f1081e05fc7d382331ce6462c79a417b909a3c520abc6070c0a16dc2da85b9032200d40d98141058a1d440dc82e905a2055c38782b71ec5055e01a81c305a205ec17486070c0a16dc2da85b9032206cc0a082c50ea220f4040813b02ae073c7ad41c382f606cc01a81910c0a181c1ff83e7038609b492f8ad30dca003c23d41c38c0e16dc0c885330b7200d417486050b6a06cc0a082c513161d440dc870f1d524dbc1c08291193647540e14157889a0adc0ab8ad282f7181c0c880350b020d3c1ff937b02f50d3e2db85b5036605040dc86070c0a16e40c88035058a0ba41a782eb086247b47fa4431832216dc303844b07fe13d4387810b10fd0d3e2da898b0322181c1a7844b07fe29d443f434f8c0e3fd49618ff685d316dc23b8140858b06e416282e908ee3a447ad8fc1058e202c13842e993161d440dc87370bda0ba423b83430a822d843478b4485d303d490f848d081e17e2162c98b037211dc162921f169e3efc7c38369119d0b1607a8e9100f60b142f38f14858b3efc7c38d1d08822d246bc41b3836606442da8f14836700d40c885b90b6a16dc30285d31d2205044c582e9069206cc3ae842710ba0d3c1628431058e17ba218cf45088235aa1a7c0cb151e0fb2162cf8f088235fa0d9c2e90b6a18142db81910282262c2dc8035049a0df40d985f1127a06cc162860702820ba41a785690e6e040408b811304a604cc2e741b38b6a0b1430381910282262c174837d069e15a439b8101019606cc08a813305950ba62da85b9006a18140c881410b6e10bc3ae9225131610c474885d30b0616042e883b5093a0e5c36885f50cb20ba455245f59fa20b1c7b045f18eba3a446bf8d6b058e314c24e45ef955e18a457345e7881e0d0c2fc848d16c218945a242c58c0a16dc2da85b9032200d42f781410be21d744c58e910a961bdc629849d058e0b142f345f1a29e0502220c44104f309e455e449d8eba31a424e45d38ba617be01a81911dc914ce2998f8e8ba718142db85b50b72064401a85d28bcf04ec70945d39d22174457882c71e311746213936f1fc21d72255c4ab1a45173e2dc81911d2200d42db82310b9e1e5c3c6803b80763bd22e7c0350322181c11884d88b87170c66c44d99dca3bd475e8f0507e2)) (q (ReplayFast.packedGroup 6 0x46d410a85bd050a07e432486511d4e03cc64c9005054e11ec2ee8257013a0c6423291b1077908560488567042a0d241be8392842b09dc1188215012229d42b382c914ea423c14442cda2d211948788517014a1dfa164d06f05110856048803b1d22077408e8567236a03cc2da9005054e11ec2ee8649013a119425585c1196e170c32887110a2e026c27186a3057216c43c5876d0afe1e5410a91a30cae0bc406c42b9879e0b34748427f9dea0fcc78241379f5a3f241f98f90802f005c42592c3051e04dc25782d4834f37ec1fc8df4823b02442b385690e6e040408e88050bc617941f2803b034e066c8fa81af08be0e7c27e85ef0ca212a40288e7702da38520d3c11d0bc620142f7828e823b0f5c048856909ca188c39b810108f6047432787050bde09fc409802b0452044c08a80ab00ea291c27984d10f5e10ac15c81a7080a073c56d8ad6839f19f477e41a7839e39246d081a71499073e0b381cf06d214ac1648589088d0ae632785ef15e63bd41b4894f037e29420e7ca51037e2c7208ec11d039e02442b48737020209fe147829b23ea08a603682b8823b073c04885690c461cdc0808813000e00ac3ae822924be044c08a803d148e133444187af023a24741bf827e839f11ec04885690c461cdc08085e70bde37140e780c3005615d41148115148e075444884f3123a070c09d827f052237642028dd2852303b40b387a884ff0f042d04247845a03b4709422981c20ae20eac067148e025451b8246839f073c04b81cf0076371423d809103aa08a428781bd0a2508a625f8d1e83ab073c01d85ef0bce11ec04885670e460fac0368c650aea11ac30e86490b7a2cb41e084a11289073e2f78fdf06fa11ec04885690c461cdc08088910056073c0ea872307d60984132801704fe0ec433841d58c4600ac51b87af0452409c48e886e839f188c015803b0bde02442b487370202019c523916909e628dc71c8873038642a438784408123073c2f885e70bde193c4028fdf08f6075414880910dae04d452380970a96138444886ee812307548c58071039e17c4148803b0bde201423d813507e221cc048429183aa073c2f885ef100a11ec7ef864f0bce030c2ba854b0c5a19dc09a80e1021621cc523837505a225e414881c3043f087c1384291826a1b5c04a909b0522010442c84b485a304d452386d70cee1384377889104260a4414e84c3062907560e785f10bde201423d815c839f073c0ea82d108f620141b58619051d0b460ea81cf02ba0fc443982d100da00ec09a8091063615242ae84a38b220a3a168c1d507e221cc0ae81cf00761b5c36a813500ce024418d84db0a9230dc394855c83ab1a5c1a741cf83aa1a5c34983f109b2234c0e782d083ab0fc42a5855d107a128a0b5c16b039207544e344a395e609ec1bf870288130d2428a437f96362bca1a1ce0307e637da139c31f04be0c9a114c649238a08a2048c097012208c41ba8029008200fc74883431f8638347c386a3094609ca1a1c3430ebe10247c8837f1bed1c2634b85e308f51c0e1b483431f0d05760ae87028a831c2c38443ff868615041fec1cb1405050e1ff814305f70ffc17d8d0307de34421fbd1ed089604521f8c53509b1014602883bc85f70ffc1fd84071ef505f614682fa82bb05f40ae83fc82fb0fc41fb817d1ef90fc61f88f888bf73d1c2028f6887e30fc47d243fd8e060ff42048f7889cf121c2fd8bcc896b130c25a437586ea139c0ae84051f2d0ee61dc8f188e2710f477f470b8e160fdc0be8ef28e173c141f88ef485231c8c8e482908e133c1c78883ef1ded1c0e3818f871ef60fe47c947038e063e8c1f98fbc8e070fbc2028fb08283262c0a041b18362050237dd017028115e62bc81408a87150c0a044fb89f60502294c52902810ace159814089d313a40a0410f821e050225ac4b502811bde50e8140878b0f140a046f594720502281c5030281100e20181408b8b17140a046f3a18e0502061c0c3028104c609881408dd3424c0a042ff85fe0502054c0a902811b9e5ab81408dcb20840a046e3a4de050236dcae9028113be27781408a2314440a046d795d6050236ac77b028115762ae81408da72c240a043a187420502368c84f028115362a681408a4f149c0a043a5874a0502367c8f702811b3647781408d9323840a046c591e605020ddc1bb02811b0e475814081df03bc0a0459b8b360502278c4f1028105660ac81408d7f4a340a0442f885e0502189c31302811af687981408d7749840a046b98d9a0502356d10d028115ae2b581408d4f495c0a0450b8a160502019c03302811a8639881408d1f20640a0468da7560502345c6e3028114fe29f81408d1348fc0a046778dee0502126c24d028119be94181408cdb29140a0466196b2050232cd1d90281194694781408c8f2ecc0a04643a302050231ed183028118ee41f81408c6b49440a04631a4420502316d1550281187e87f81408c3342e40a0460b8da60502303c9eb0281181681b81408a9315240a045678ace0502279c4f3028113e627c814089ef13dc0a0454b8a96050229ac535028117fe3a981408bef1d340a045f58e9205022a7c54f028117c63ac81408bdf1d5c0a045e78ea205022b9c573028115c62b881408adb15b40a045698ad2050229bc5370281178e538800710090ebe0a0831f031a) (ReplayFast.packedGroup 6 0x15a400b87370202018c01f83e302164614013801308be05140eec5eb02a1051609580bf006a138c11184fd028a077410c829f04c60ebc72a42638ade088673583ef1cc108660b383af01f507765a78af101f203ea031c0db25ae045a023c0e501b603842b480170e6e04040088071004e011c031811f08be074e00b80e90c55018e00b80e101ca011c038806301b6009c00885670ad21cdc080809102d6119407985170c2647fc09381f704ae0d4c80081d282d708a41f2845f014f124427e40918dba13f42488263248d011e085828d0f3e040c0eb922f008d01c600788ec80c7038400880e501b615a400b87370202004c013812308be018c038812b0c26029c04880e98b9a0b2a053cb31071e07dc0b2853116f64a4a048c835013612e41164071802e075c3154063a226042c146879f21b609540eb8047a002269a00bc7370202188c04885690ace005c053804700e2178c384802b272a03cc03180a5086a009c09080e9086a188c015845d1172044c003821905020a1c1b3875c81d3005c05380710e12011c04885e3272a03cc39b81010ad2159c311802b014a10d430e851722260d8c234810b00260a4c0d384b901d2193c5d0821e81d3024400b8071014e1c242f1939506c60b22052c52109a6048c10a4071808e029c00b80910ad21cdc08080a5272a135c03891eb100a22f42f78711037e13f426f8893051e03a401340a5808e005c83880a700760b2a023c0170122029c02385ef100a4e5423d804985a215f47894047814e005c04880a5008e178c384939501e5011e052800b014e005c04885690e6e040401d829b0092011c0218e9103ba06fc07985b5200a0a9c555847b0c26027425582770b82201411886510e221c5404d88170b621a8c15c816b0f1618cc32b865b1322072450841bf89ae477c27e84a908bd0126052800b014e005c0488737020206fc02480f30982135c0c182b080930a6c007828f04420124005800f01e64e5426b926914e20c0c1cf82828443032c140828501e64e5426b92690442234419e41bf814e00ec05280170122441c16540b9830632a2052c0a7002e024401e8041017216d480282a70e122aac23d85dd220e02fc14788050e2a0a248e780a50fc902e60208029001e029c00b80910c461cdc05c939509ae24542e08a710bc640942fc859104ee00ec04b816b1d2208c478985a70e4e1e343fd90bd132e199c2f940b9814e005c04881bf09e6161c05c803d11c506fe01e81bf051e09ec579837f010e0da43fb8f88837f238c05cc03b03f1029e05c86930be206fc0534215a3de035c4d741d58ffe22cc01f81b8837f0d8c42341b9873e054c2cc40b9812215a400b80710bfe4e5453784d709fa462c88485f70d2e17c439b8101014e09b41ea82cd2226009c08d84df0d962cc405c8129940e072c59040b980a222940e58924814f17c45a540519e023c6c2028f2c802f014400b85f10bfe1cdc04885690d26029c09480b906c62c020d3c215034e10141f78fb6834f3e041fc8f9c825302e4094414f9dea3be41fc8ef28253072c0df80a5135102e627986230056040426a84d1085610d451b83e5022a07541378813022602ac311827b11722bcc4d583690a56053c223930d0faa1acc0dc40a780a2005c2ff8697012215a439b810109fa029c16680f2814f1cdc08080910ad2005c2f886970bfe1a4c02884fd0c4600ac2b380b9014e1c8c523845f1026036c53784a7092212a447f826f0082218c45f83c8814f1cdc04885670c46005c27e85f10d2e17fc349805101720d8c0858af3055a26ac05381a7025205b46a08d4307de34fa0d3c2e902da069c12fc3431c1d069e21e81a6814f01840158101095a00fc21580a7004e051412f82ab05d30de421e8e5905ab0fe472f42ab8a5e1be40a588ad0e1a20bc41887d50556110c78283f3098e1314640876885571be421e8ef307f2131c2628c5f0829097e2978129029622b4386882f0faa111c22283ef080a35da094cd4b1a9e0fbc6a640b9822606b405c8a6f148e11a205ccaf3270a00f405c82310aa2025205cc2ab135614bc14282ad017202ac27e862310c609bc12f8491028a0cdc8ff81290b4215540a588ad0e1a20c43b8853d13510b36311802b022a038422f8229092228a45374051802e1a5c0488737020215a42b385f10d2617dc2ff80508523330465e8405198908f669884811a110146311802b00a20a3c05291f507ca08a208ec18102da3322028c62300560a3c8fa81af06920d541d1839f0de2014420e809700c23a9c249859314de08a4166823d08c9005e08e82d1002d08660038290802f047400b82d5000e204c174821908d20dfc148c5e70186121210cc017023a024438480f30216039c07082e90ace46d416a80070c9216ec2de8fdf1026178c2b4873706fe179c1be8485103a11941aa8517043212e442c82911bb108661bf80f3230a499c7f086ef09c60862174c0170e123c4a16ac11d002e1c24409864f059317bc16442d184fe0fe42028ef285930dfc0fc4017823a00ec00b8aab03f309fc7894017823a07e42349191012204740fc8567035a11a415382d1059203cc8ee8569097200fc00b916885a300ec7898ef507e6399c1748da88593047423482a7059107e608e81f90c260b2604b80f2842b3f1c2768faa83f300ec08e80910ace)))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c28281e30d1609d428f851d057622da01bc0f51e9a3d8c0fd843b1d562d3c75b8204801313e409d80370072016427c80f5001203b40e34009805e064401b802f022e045404f803900b213dc4bc80df0d0609540048587165e07340a086890199037e323802f022a045c01c8059001211840798d9525d6073401085c50d1211ba01bc02f0072016427c824b006e037c67181150d0a00240d88cf10bce073206fc33d0b2a337201bc0ed045e194c1168cb0805f13e409d84f900b200e401780df046207f4671811501a219e43418019194214e45c18b7f0012339c0bd85ad006e413c2308cd319c2337c21d8bcd0f721f0c3ca876d22761e940f98269034507f627c80f501da32a464f81fb1949037e09d80df036332846718ce70d0603b206fc25702f502e605c8cf6805f13e409d802f00b203d40c0817b1bae095c06f81b0805f08c401c805909f207f400c824b005e03b46ef822f0ca500be2d6802f022a03d400484610446014c03f877520261e340f9862907a206046e9425582ea06046d6424b89f204ea0fec23109f204ec01c805909f200640fe822d045f191c27541fd805e045407a800908c2088c029807f0eea404c3c6865d1bae07f46e9422383023752110c181031a379a10cc15b062107ee21d84e6807313e409d867500b203d401c8ca1038f375c0d8c2f71ba500e633a8059030203d46718cdf087616ac01c82b680b313e402c811719d205d455981fb1c95016604680590c8e0cf42ca8ee880b313e40d8841f0836023427c80f51e4e3c547858da3038e19d4343805915a106c608584510ca63ccc77d8f151ac610f4138894d1689016602c8f330ca617bc19e859524ed016609d86b3036201642f78007067a218c717834680b308b477d8f271e2a3c2c06f8da300b2226a0fdc0432165073607390de836706cc0e681fb084211620e6cce903f6102c2038fbf220e07320fdcd071f160f6c0fd8f9b220e08620fdcd0705ea3e2a031c1dd095213cc27c8535186613740fd815108be018c033916923d6152c24e846b0d32004c21a821d800e22e2031c1cd00c608620fdc4f903f6073410c840719d1086673081751a0d07ee0ee84f309f200fc8f6821d043239840bb81fb1e95087627991ed09f239cc0bb81fb1ebd08660ee84f323da00fc27c83ef1cd605dc7ab81fb81aa3a1c2a986ac83bb05a40fd8db702f2386c27c84f303ba086470f91ed1c0e0fbc6fe4219880a37f20fdc1fb09f213cc0b4816d03ba086473e91ed044108662028e6083f706140b68e7883ef193c09d8e4b02da376a0eec49b1ce507460bb8dac8383019c2ad4197839227820aec15d07f210146fa415d9c0a0fbc6fd413782ba04dc20283f91f05062e0ae84011a320bd47d6417d8ace1ab20aecfb91f920fbc7cf414d8bb619b4216855f0a05027604e80b7816e101c1fd8f828147028c4ee40d389220bfa055c54101560d3c064c5db08f502ae05583f10daa15cc34b85030d2a17c439b843907fe05f417d8117022a0fdc26c88d301ce070457980c906d206040ba82f31bf21fc472e40ab89b214d42b985f107fe04d40ae80670e6e10e431a85230a6e005c34c84610bc219a40698113007a025405581cb0efa204c547815925ea053482e835324b609cc19b82ed0d66284c1c4836c815704d40ae80670ae614dc00b869908c2044c01e809508721cdc2f891eb0cd207041ff80d30bc2148c5808b29022602ac40988a9151e056497a905d06ee0d4c92d833713de0bb409686b30316065a0e0c0ab04f622a458f81cb13ee272450282cf1385034e0ae8067022600f404a83f104aa034c82e8f110bf6060c70c84051bf1034e40980d282fb1b542b986950de6140c03385db0f764dd453a817c82ff175c23d414d845e415a08fcaf304ba269a07ccaef1485028e0a68149134502462a785730ae214d427e4063880a115a023c59502fd007e003836b022e045404f801f008e12a42578322808f007c2798117022a027c328800706d61bf4066938d001e03cc02283eb08c2046439185810b16179405986a7043a0bf41ea864d083a109c0eb842f0582036200fc117022a03cc02384fd0232007a023c09f000e4b5a00fc36b0dfa28da009c013003e184c01a83e8803f004c08a856708d6044c051803d002e0334234811500ce159c2358113014600f401391c7012a007c02381f703f6018c26b82bf0381018e23483eb09fa1abc44940478ace2dec0488fe70e6a135c0b288910eb9007e08a8113007a11a4033809503ae159c23580a3004e471c08d8813003e2dec39a875d11223f8409d84f301b2014200fc23104aa092c0fb831915e204ec27980f9134e179c06c8f351b4e3ddc00f8ecc802703940238063023e011c07285eb002604ac23d85dd0c26036c02380630ace119428b8fd901ca005c0d98f3502162ec405f826f028a04840e884fd125612f417585570a6637346e382331c49074623d858d0c2600d42b484f30972059441a81d101621d7208fc01703b9018e00985690e6e0404031845f07c60462031c013008e15a400b87370202146c09981d702d615a439b81010a3604cc07084cd01ca036c00b80270b0e018c53a85eb02d1018e5a78017022e021c2f5815715c2144a009c0e10ace15a439b81010026145c28d811f09522c542324013808e039406d80e10ace) (ReplayFast.packedGroup 6 0x4de2da85f1026d05461be808d04b2096c91280170131053e02b80d90042158c33c85a91c9a33ac761848f003104de2f1860c8173088405c40a98a96119203ec07d0152444c01e88e30436135c02440e98dfa0a62069c00306420cea05bc15d04bd02a6829807d80fa03ca04ec4d702c901f626b8071800613f2031c2910976103417a8e5a802b103c65e400389f2000c04b806301e6005429a864309f2000c251801480c7005427c85350c7a184a00ac00325520054279809d09f201ec0388003012e018c27c8003012e14d4330807d0c26462c20e409da17a005203ec4f90006025c27980f3044a027200ac01500064aa200ac00309f200540cd84f3000601c427c80970a6a01f406980630152363c05b8069172e06fc07940a989f2000c04b84f301d20894054894b065a25ba074c00309f2025c09b8d3280c7153c6e2806281a701f4254854f033601c427c8003012e13cc29a85ed01d206bc0d68359073e117c378818a80fb153c03884f90006025c27980d300fa03a4031c1af073e0cec193806281d317b427c80e9231603ca074c5ed083901f627c8003012e13cc03e816d030603a41128ccb026f441c04e40e981523312069c07109f2000c04b84f31b8a02dc069850f00fa060c05440d38a6a1982012c93b004a265205bc4f90a6a198430940a99a6633e418686f080fb13e4001809709e632b41128cb280e3000c038893b039625bc001807109e6262495489211b8a054c1ca854f1a721b944a584f9012e14d44cb8995004a166c309847d01e60fac0cc9233206a16042c586d880e3000c03284f9002a025c29a90cb039242f43308613141a104c25b4065839226da031c6f119f9005603e807b1295002e07482ca8007000c0be800b21f2000c27c84dd0a760674069400b89f21374001853526a614ec0ce816a800705f427984f90d5a005c00183f70e464d4c23080e503ae1a6400986c5255e001c2e984fe8007000c27c800b0c2607e2005c00309f21ab400b85f10016045c08988ab0082018403889991386072c55a400b89f2002c00186ad26fe042c165400b800613e40fc400389f21ab400b84f30016191c2f88003002647ac2309340800713e4356800b0be2184c2f381dd002e13cc0a880f30406042c6c791ef000638fc378813701b2059c341829f1c91000e00581dd09f21ab42f8861301e600f404a8015019a0df4032820309e6042c8f780a90bce005c323838502ba060c0fd83390762000c10590e10025000e079800305160d6c18e85df1022069c0eb8b0a8017077427c86ad002e002c05b810b222602540318067029e4dfc309414f812a019c10191130db62bcc21d814e816f13e4356801709e6045405b83f708c2007c0fe40b789f21ab400b81b300160774279853501e6184c31e8225016e07040ca833b02b22bcc580843b03e5070619381590125002e0ee84f909e600f40e084f90d5a005c005807109e603cc00f836f03fb1a6400941dd89f21ab400b84f3022e044c4558061008201c401f820503ba000410b81fd036203941bf4217802e191c2f889790bd50776356801703b9081627c81171156010427983f7000207f608b86ad002e044c030807101bd07761ea81dc81f703ec55e40df83fa037c21f827883fb35641f78d5a83f707ec1f784051ea907ce27e83f70d5a0a9c0e083ab1de60d8c10d8e4309920ab20e0c3f701d106c60e091eb03e606c20fdcf4907f23d0a0f9c0170d31071e08586e8836347b48f5869c82f71a44373414b806e06cc27e814b03624a7c0bd84830dc60dac329809b0e0e085c35541b1806e13f40a5817b090606cc0d88339066e191c3b0809b0e0e284c0da86d10d5506c604c844d032b06541f7840719e9065667983fb1e850646282868a82f7052c01b85db08f61b7c34d414b806e1cdc2b48101022a052c2ed9107045204ec5bc414b806e03a607483ef080e3382074ccdf07f63bca02cc05901d2075c2a3811482071a0478940e9806e016433a817f08f6176c074405980b23c5402c8c33006e040c0a881d700ce47ac0a58ad10d0e3c9a0a5c7370ad204043d7410380b219d401b847b0bb6037e78583ef1df5016601b80590ca6037c0eb81030d0a1a0c6188ef915a230bc1f7856902523c22081c03700b2194c06f8c29006e040a094c0670f5e47aa081c1d71e2607e4613868100ce47ac56885690f5d037e33a80bf025605fc23d86130206094c1a685db0ade13f474884bd1dca3af41198f1880b319d401b8059017e05fc23d85db0ade04ec0c34059806e00e41b586fd03ae0164341827f184e1eba02cc1d7006e00e41b586fd1e2630bc77c83ef0f5e3c2201cc4fd006f139427c84f700b20024044808d083e00dc01c8647067a16541b240398ca600e479586831e3100e60eb865500ea0c54138832b007225e406f86ab02521cdc0a586250c4e1adc5a28eb71585052e5bb8b6716c21c940a5812f032a20ea094c1d70cea0bbc568843121c21a14105888881bf25e433a85c50d1217aa01cc33d06c900de004841f011a13dc27c80370d3e1cdc2ff85f10ca60cf42ca803904e23bb201cc12900720ff458f403980362ca40e58a12806f00240468af1006e0cac54d403789f2002404684eb0c8e08b4329808300b200dc19c8039169e04ec0768247087637fa01cc0e3072a14dc2288eb70a06)) (q (ReplayFast.packedGroup 6 0x2462b985110a7e1b143b083350262049c0b2807b89de135c10f809a80d7127453a806b00f64bec06582ef040240bc978822a80f70e549ad838a80ef03ac135837d00ee0ca203cc0eb072e296402a8077860a4c3c6c3405b8a9646d43f680f28077118c2a340358846050a006c009169e003439b80350ae6026406a828902061a243274035801200d402d897f0076128202dc03500122d3c39b86ad015613f4144812b04464b240ba8062806b00245a7800d0e6e00d44bf85730d5a0a2427b86890c62193c1bd8038806b00245a7803500b6338c33f868519d6118c674405b801a01e401a805b1522181c231839b0d42042478a8077039227f203bc009169e003439b86270e0e2af478c837d076e1ec202dc00905122d3a01ac009169e1cdc01a92c900ee09cc02d86870a8e0b8a02dc009169e1cdc1398f130d023c54327926d238a09dc78c859f0b7a0ae477a879120820f4201ac07925910026006873700f6002401a821b12fe016c0fc82311b2a1a7c8f9860f1931016e03d800d1b1e045452681bd12fd00d6006800903f2195439b869f00f600d40488b55152203f4107805b04ce0c7c199838d1606363c08a841712fe03dc2fc40fd84c216f486b86c30b91016e21285bd04924d6c80f90d6801300d43048a91006a182400685c90d861cdc1cc92b919ae153c2b5813b0f52194c04c8dc5209e01ec33a80210ac6081c0048ca5193e07242734009806a1cdc2e4854f0ad600341cc92b90ca601ec04c8dc5209e18243618cd70ac6008430185fd0cc2141c2b9829509de34e418186b100b6185c09d87a9220e19d403c897f090e00243ed84631bc21a8c0f38b53120a2d1435a863681ef03dc07a84f70c760f0c425930901fa03fc65081730f5232e415081608373106c28886e880f700d4048800d0e6e1fd435f86ad011213dc20f81f90caa2d145aa8b470b921f8c2a78dc503722c0a01ac00d0e6e00d412285490c7601ec119806114ea013c32c825b066a14fc288813103f21ea423080b6846701ec0068737048a18ec01a8d8f0d7e196412d833502761ea405b84d704fe36b203dc00d048a1cdc31d803504660cd43d4813b0ec20a4403d86bf05260a5c8838299080e05d46d9429982ea36c214bc18b080e0fec6fa4293827632c44bc821e80f725fc03d8ca08523003439b803503f203cc09a82d90bc24e546c78063013209fe0068333149a052458142458e6e033c27e857284674a2c00640cf8e6e1ab201ac0cf001a1cdc01a86bf0d5a094c37180efa6a611844734035801a033c39b897f012e00d40fc869f05b219a407b91230c1e47cc5484035812e25fc06785db01de0fac225803481df033c2ed873701de11841c8869a81df1cdc31d80cf0bb625fc03d809701ee032c1e18ca10f522a9c30885b50b7248a2067c00d0e6e033c35686bf09fa144437189790dce470c119866301de1a4488882450366026c38389fd036a0aca122c737001a033c35f86ad09fa1b8c8e18511046603bc37386630c2216e48888691078a141c32c889712f21524743918504fe138c122910484ff1cdc00680cf0d5a1afc27e86e323861b9c3318511046603bc30891850b72444434883c50a0e196444b897901221854122ce3f0f52087c0eccdc91b9e38947048dff0ac2384a077c2d900fa46140ae40cf812e002a048c74f001900d642580f6801b1cdc13f8297001a2bcc10b8090801b09fc14b8737019e0a4414b827f03b224cc10b850b001a4c7414d80ef0cca0e840f99249002a0d4c1a480a92192176414f8971006a0cec12282b4852325fc39b857303b2441c39b827f052e033c10b807b074207cc8e384d5053e32e20ecc29704fe1cdc8a4409183b20242144cb550e722d4a13fcb4f164a2c6213dc6f101b2332a0c4c175031103fe07f80fc84f30504307860484eb05fc189427384e609d42468f2e84eb19fc3438f2884e73c4c78b867b1e3909c6540873f154104ae095817f18d509a64e689fb14260d0450a426386fa10241da425f86d61b8a12ed36d00861812053c495014d094e27e80aa84971a5435640fb851a03ea0f0c1e10d2a1ab4125800722e2078434a85d7011600e421c424b86d6078434a86e283c3001c8b8836b0bae11ec125825d04a6289427b84f9006e109c0f086fb05c20cc43608567022e045404f80cd06e2003c5bc915c84a7175c323825284bb191c12d8253a076109c19e424b8bae11ec1b586b90bae11ec00391710c8e092c21381e10df61b1c81d86210bea0234129854b0ab9094e1c1800706d6159c08b811506ba1042125c00722e2175c23d8037144903ee84680fa84670384374422f82ea05b46594229999606046dd422589fa088e26b80f2843717c4163411185b2044210bc6350bee199431786e6841722842d18a54840b0c542c78dde83f70b4c09d41f98be21a720d1c1a3208612220f9c5f72045022e04586fa83bb3ebc7dd84051f0905760ae816d016d074666c840519a9071e0bb84c0835b2214582814914a505761bc81ad02ba39620e0c18303a106fe28881c68207040c34386851e4d040e0818f14835f0e7c0dc81ae802b005472d848b1981005600a83fb080e39620d6c40507de39a20ccc39902c906560de81c9077e23044d0418b9bee32a41fa8e0282bb0b541bc40e981d213420acc025132d054e732843b1ced) (ReplayFast.packedGroup 6 0x23421b80e100ba01cc46e80eb0bc613dc20f8fdf0c9e02dc344931905de38fc37690ed02ca09cc03b40eb867a0ce41ca83bb0cde0df432740e1812e15cc20f805d02064d140708d590876358a070c0f503be10fc77d40c5927e2b940ab40b78af2286204bc573083e017404b8085015b14442db84b30019025e2b9841b037d02167898d61087a3be202ec5731e3a025c20d81bf012e017427b80890226021428885b71ace3c0c21e8de3034227ea02ec0ad012e107c72980b702163c746b38f2f1e06171c02e80f5087a0e1a05bc1b9012d02b604b841b1e1d025e01f80ad1e3a025c78140ad89ae027a04bc3ef1e1d00fe01f888b012e394c0b68177015a096c024806722d20382056cdf31ea23d9c8b483ef00ce0f1a01fc88b1ca602ac01f80b708c21ab4085851109fa16dc056869d0d36176c2da91350da2096c04c8177111a2bca056c88b01561ab427e803f00ce394c064816d018a26b4056918501c3380470b84051c45031605584fd0da2211a05bc88b007e044c01e91f5016d02b605586ad09fa1b8c1b580ad013102de05586ad09fa1b8c1b58067012a03ac12d8847015b214c3b0821f0c7d00fe04f888b1ca618ec01f81dd02da05dc7058f592586038201fc5490c76222c0808e530dc61444286816d02ee00fc05b8381258604c48c283351026211a01fc0c500c203c41f78e17007e02b2078ce011ea2038612d9184818b470c37140ad8c76385c7b392c31d0d01ce39b86ad018a1a9c06280e104a6085c18f8737013201cc1728327065a02649988b0080e74be4280808d0c120abc31185bd000a1a7401580ad022203cc142807321ae0b1417f40c5863e031439b8099143220f442340c5863e0dac39b8099075a28ac45a8af90189038639b825f0e6e03c4070831f01322862078c31f0e6e0264108831f0e6e026419380f109ee0234304813481e31cdc05586d1063e1cdc04c844d064e03c4465808a81e3038439b831f01322c043a0832511b103ae04c884681c31cdc2b9873720b20c7c04c844d064e152427b80e10e5e1e9c1d2895f06ae07cc09580eb0df6165c2b28239009103ae39b84f70256416418f8099064e1bfc2e580f9276a052408183e70796133c17f40e189ee1cdc82c831f01320c9c2a486e109aa038407583dd0cbe3f62075c50b20b221dc34f856503d5038639b812b009103561b58570818f269c1f68007023d03160f88a5c8167092c129409f8d5a094a04ec9a90d7e072c52140918a9e06ba03dc0710156025a03cce490cfa393203bc0d9035a3942035cef9046e3aea02ac30703320cea007c0550a9614dc1189035001e019c01e8095083615b2007c23100d6003c13c91f280d708c429b814100aa152c2ed85b5226a15b202ac2310626050469d86bd0a6e40d43c080f2803b067402781e306c1003e11880770bd201ac8a6830122460e742a585370282188c0b7856d001e15dc2b8801d0be20ca42f783b30c96015200ec5370a9615c4118807700e601ac2f481412246451c828801d015e11543ae401d846214dc2a5807700e601ac2f490350ada0504311816f001e15dc17f9123233a0b5c24b81e3051d003e0a086410c8a18e42c28537206a08c403b806b00f2448c039914720a2453413c807b003a003c44c80c501c61d7450c889c80f708c400181410c4605bc29b903500ee01e413c8073085a078c0d2807b09320bfa03dc243000101e60a691510b6a0502035c23100d601dc2f481410b6a44d42e7406b846209e4035853700ee01cc81a803d12ea173a035c06b003208fc1208ce680d701ac00c40778d7a3654189406b868a337202cc24d0ac6081c10f81c912f21c3a02bc13b040900e602c80e100220df400483b10e6602f40478a752282179c2f8854b0d8a00e441b86530ec248b499f903b0dba38fc339898703ae03640d68228807300241d8805901c2004405e808f14ea450413b85e70be2152c362803902764db471f81c3105a015c03580ab084613ec23086f108a6053c0c48ce880d723e441680e1002209dc2a585690a42117c22e81d309ee082c378891b029e392a02bc5f10a961b1409d81c31c7e0ec42f3828100b6005c09b81fb08520f7c44a884900ae2e6c0ba8bea80730df40938865251211dc28c9195007101661be8a75001217c42a586c5013e031c425930921aa4184021804523a21f4401d88051fbe005c292807700f2182c95e835f0b7600ba004c09900120d2c1a983ba8013127453a85350ae6152c362809f00120dec1be86a90ca64e34066800f00b201ec0b140598a961b1424e85350ca60052004c06b093a29d429a854b0d8a027c04880cb019a235402283bb0c620e548828009223e00be23b8015843e04740f64009872a441424e85350ae6152c36280090ec20cd4059802f02960164123869b08c200540b6818a801305a424e853506724d2c35285eb0d3e2a9c36480f10012027402b822f045102760b4802108760954652816d197902460358a7524724354070808f017a0eec1ca83550d12127429a850d0a0e15cc2a586c501220ce406a8461112a239c04e812705ba2dec23a80eb01ee09cc0ba80d91ca103de13981ad04f503ae277841d00c605d40758d35021a4b2457040eb82ea074428982f9036a278206ac49d0a0e15cc86480f308c60734145918f0b720b7c09382db0375))) (q (q (ReplayFast.packedGroup 6 0x13dc13e82bd041202842c180cd1282003c81281651c7e0042009cf0500ea005c00985af01e601d408a8069022e413c00f8257008a3ab4975802d04fa0ec4892401f80ea045c08a823b007e1754029800101ea4a6c010804c802715cc00b81751e0a014c03a800101ea13dc00f80270d1e045408b802b005208c412b8e912536391403f823b0eea00fc3c6801305e20dc413b9319207a07ba014c075022e045472281a9047600fc01882f1012200a40228021002500c6562833a804f007c00b81751e0a009c015803d0082391419d82f1067a01d416d83072522011c01880130042309c021401380a6000407a801280634a6c0188c590085011e19e80011dbe3024021802104e20b9454d85fd0115010e13e8dc08083000427c84f700a603d41188257253601fc3b987951c8a161c0b282f1066244ec859803f8302372a01ec0751c8a14fc08a810f001100ae0ba8017003e413c722402780ea045a00fc07501e5005e0c681751caa01d408a811704760882009d1c12275004619d809110c5002e54a812d136d000e08a80010b3a18b2000c0ab00060004005805101021cdc2b48101002209bc0ce80a7025205ac17f801707ee06c410e8012802f002c02887370202000c008826f033a02ac05382ff002e15a4000816b022604a404380cd000e004c34c81510006002c008826f000202ac0288737020215a40ce816b010e229c42340118016014439b8101015615a40008061033e036c21a812908d5002e000811500da045c26e80ab001614dc00e816b03c5002e0058001022a1184055801f0022127400b81fc80230454072800b0002118408b80ab0a6a15a427e8225001200fc16c84d50f7e1b4a005c001022a045c26e80ab07ee03940838011026615a4004800a802300041fb811500da041c05584f3022e004446a81188017000408a806d01560324230904b08060394030844f220e03c401f400181560004024847b0016178c013864702fe000c030836308d202a406d8517005602fc12c810b04de01740a28183018e0dfc08d8e1080570004024817f06c611ec00585e3004e191c06381b2804f002c0558001009205fc03090c9002615c2005c00104ea0122000c04900561a5c001800b04b2000401e802708a20a3423c93451579009e0058027005500f6005802b004e002c000800304b200ac34b8451051a037a000c00304b20004055402b82f61a6c059805103661a6c001813d00e607a412b80ab09e600f401587610dea0cd40ed8117013623540a587070432062a01ec19103c100ae9318051027a4e5c078402782164dfa001c02b0006184c01380510be2211a015c0ab0006184c01380510be21a5c038929f01ba034c1938095008200f402e40278016137405580030c2601c403085db26a644d403684610b6a036c22d869b0ad21dbc0998027009e0f8c02181188007000c015811501e6118430380468007000c015c0ab00a215a426e807100924d4c26683e308bd000e055807d00c600ac0ba8ce7015601f40238dc500c21b14031816d038e05d4079811508c2000c289814919c610140e78ca5161a48b4197822d0479011e055807d00c6071c038804704260cea015c0f3022a118408b80ab00e20b6434c81f90ad2188c00b802b0892003c0744061815615240be825280bb114407d40518ae601ac35684fd00a211cc423405180a201ac2b980990d5a13f42a4844f00ba021c429825b0ec204ec03084d7135a087c033816d1bfe384c2028e2080cf39fc73184051ce9018609d815d034e087c6c7815501ad01762b9806b0d5a13f43718067238601ac02e807b093e019c35680510ae613f42a4844f154e080c92782ef01320184458922f0da2023c9a592b8811f087c0ec815b0616276203dc6e700cf15cc03586ad09fa1b8c077805080bb1ab4028857300d6080c927807d0d3a0574230935280a301ac2b9805d00a208c403d80030406184c2a4807d249e025c04c82ef0d8a1a2c4d6808f001a057403381ff26a6448c472810b111203142f584051df5025e0358051046201ec2b9861300ba025c50c809f20b2174204bc06b00a208c412f807a80a31ab404b805100d615cc02e84fd0a92035404fca190fa6269a04bc051012e01ac2b980990d5a214c12d84fd0a921b1409d80ed0ec2091c1168e21080a37fa028c09700d615cc02e80ad0206014435682ef09fa1524362868b0c9e1a24242827280a301742b9806b012e02b40818623005601cc09c824f03ca027c38f8273107a1ab427e84bd0092471c26b812900a20f9c1b5853704fe03e40b3814709623af2056c081010e01cc743817f03263b9204fc05d14320dac03586e3013d025e035805d00e601ec3098a9b020604e404785d120b209c2047c573000601ac101807b0a92493c309807d0d8a1a2c0ae88370c9e03ac03381ff011e0f348bc406b8ae6106c0df806b015a0172035c0e1086e15cc27c8089011a017403988dd016e01ac19e833901220e542788b69043e447c78c87131ac901ae2b9841f016e21dc34e82170cea017403988dd01c2025c27b8089011a03d40898d9500d603dc71f92b90732059407e80ff03be082c72240ff8416352207ec20b1c8503de19d809101e309444d5406b8586001c21983a724260b842e0801920ee03c4444823700d610f46a940f18b4e068a05bc4b30ae6) (ReplayFast.packedGroup 6 0x4aa400380011322363c81280d1036e2572002c005002600042e28996802b1bdc26e8537085a134c2e74005800e00044c8800300261b940028739132900162a580011b8a363c03483990e3e14dc007842d0b9e00541af800502021ae430586f1077a411449d8bd7009604b40588946802b152c0cd84d30f41004e000896e800f152c00585f10ae2001c32c86a70a6a1d8429f850d066a144409880130552072450189d9025e377a009c54b0002002c2f885710a6e1a9c4ca80b51275003615281c91406000400981c9002a00349548a0d253e189409f40158002004c00d85f9253e432a009c013032e14b40978373032a07d2009c0010a5a04bc1b98399039227840fa847107521cdc97d401180024aa437290bc800f000400880071685004685e80078002004439b80030d86166c33086e50732032c29a85732572001c3298159127a0aa46b240118006002c361859b0002032c2f8893d1acd002e85e800980022d0a003c5f10132085c31886a100e21bac8e64003a55200060018001000e1df400485f10ad227bc0da809c8013002c0038051022a045c0048b008007152c00085710be2008a000c00b0002001c00840018002000c00385e7108d000600084f709de0f7c36684fb0a521b5c36a80351c5613a4073808902be4302001c00b000e000c008c051022a045c00488468007008c00580010a96182c46380070bde00440b290e302c6048471f839501c6067432980130c9e20142428283112208ac53b8003002a042c00b8889043e377c3d480ed0032169404240178002152c3058e3f0ca62a6c18a83b8802b00042a5860b0ca60052009c5ef0026004200ac05900ad004e00381651c7e000401b854b0c16194c46390e3043e377c0c28f22802317bc39b800b0002152c3058007002202340098015027600dc36b8017067247fc415826d0bd607da00bc653027605c410f81c11bdd005671f86f10016001c00b801d053e005479a86251142295c0da80a2802b001c000854b0c16005200ec0010a96182c3788007002a394200bc6f1169e06b406c81531e69004e0008011011a17bc005864f100a3f7c23a80c3273e1bb424280030216004c71f800700ee001c00b820b00f1004e1be8001011a1454131829d06720f3418e40118bde1cdc00580010a96182c08a8013003a193c01d805b0022106409b8865038604ea00ec0010a96182c003801d1c7e1bc400a891a803b00042a5860b027600dc4324015936206d45288a5514c6132c51d4013800e18aa008c11501b6045c00580010a96182c463800703ae193c41b8285050e02f4008866b00720b9a008c13b0029002e000854b0c16231c0038537003a1aec37b868b206a03040f1800b022a039c008841907c249cc3ec8013015e1154890801f04ba048c09280230c86008413c802e8047001c42340218dda1d74010826104ca08341d882bc804340849ad8333062d007e000801107c214dc2a586bb24e6231c00e903503c6004c22a80af00160454230841901ce1a2c007843705fe11b41a880050eba007c9338c72803f2a6c115800501ea308400c830f185208d45ff40138e02125c17f40118a96000435d800b022a039c46385370c1640d40f180c1085a1a2c054853724e610943499121122e186c69d930d0c01002e2bd8000800f00040038527272e039420d8558800f25e400385090a9e00049cb8813266203945478543107a119c04681d500aa1bc4010841b00222bdc0c28f6a800f000407a86190d7222d49cb8813266203944bc8a8f107a023420d841f00aa31c445c80210016001c3ae8675035500463788af71be1002e0058f1102f2002c00980111cdd004e0058f11030a004c00f8115022e08ec654401f8002375c08d8227223220aa008c1791c89002e0098ce300160044000806b09ee005c2f39131108d005e3788f1b15ee26c46e281b514aa22847224011800201ac2b38089011a002c0d78011063e024c3628e3f072a17c40719161200200dc4de939e80230044000806b0112159c0d78846802300040358567011a13e43628e3f0be2038c01b829d002e04ec00840178002107c0468889273e003c4024011800201ac71f85670d8a023427c80270209002e00084f909ee004400b801f00d602342b381d50046002c6f340238002004400f808909ee01ac2b381d5011a005c011832712f20592011c00109f206bc43181c51c7e008a010c3271b1e059200fc9590171005e00880130002005c2df841f19c5005e008800109ee004c00f8017004201ac2b381d5030d008605d8cf6802f08c400084f7083e219c03782a3257640942c34011800213dc009801f1e0a004420f904f0052015400b802b0041005e00084f70052015420f801f002e00ae08b804325d5005e000841f209e336402f85d51a023a441e78017022d00a6000841f022e000412b8231083e413c66c8001083e0f3c748805f0baa340400bc115047632a400b87c707b1005e2d990130f1a2e1c1e9401180024adc000801709f213dc02a80f300d6022410a856702362a3c0b2830911120044013c6c5065e008e2c783150ca6384a00bc001256e000400284f70026007c02a8017022e044c03580830112159c2b483030046029401b845d03ae1a641b18adf134d005e00084f700aa005a00fc001033e06744158b8e802f00043078037008a)) (q (ReplayFast.packedGroup 3 0x27c400281c9000e00142a58001001628340048a13219640946c7800f939a034419f82690caa179c38d400980220012000c54b0002001400486f70bf2182c00790cb0016019400881c90732280c509801b1fc22762004c5cf001213f4001819b002a37140054009a466000400380050c3e17e43118003204a42f40e48643141a28540c789cc800b152c00486c50002004c00480050049004e0008997000e000400485e708fe0e6c002897f1322265431292a922621b3c2a689890066261425292b912c500160008b41000200144b785c500261cdc34640138002003c4a589970026262494f80028027000444889550a8a) (ReplayFast.packedGroup 2 0x1c00087370d1a12741b5800b000600241cc800525722762003c0cf00010016003800d000900260e480048003001400090252195000600280010a6e27c4002854b0012000429b800b06d6432c0e48d8f001e284a004c005000e13d2000c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29017 : (runProg 6 (evenMask 217) (s29017,get4 s29017 0) p29017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h76 h78 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R Z5174 u78 78),Z926,Z926⟩,⟨Z1828,Z6408,Z1828,Z1828⟩,⟨Z2664,(R Z7256 u98 98),Z2664,Z2664⟩⟩,⟨⟨Z173,(R Z4176 u78 78),Z173,Z173⟩,⟨Z1131,(R (R Z5370 u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z2051 u39 39),(R Z6605 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2851,Z7392,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z362 16),Z4606,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1388,Z5675,Z1388,Z1388⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6840 u98 98) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7650 u24 24) u88 88) u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4874,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5982 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z7017,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R Z7738 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z5205 u60 60) u124 124),Z971,Z971⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z6456 u24 24) u88 88) u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2719 113),Z7280,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4236,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,(R (R Z5416 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2153,(R (R Z6752 u24 24) u88 88),Z2153,Z2153⟩,⟨Z2893,Z7513,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4710 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5740 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R Z6858 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3216,(R (R Z7668 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z682 16),(R Z5064 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1592 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R Z7767 u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,Z5264,Z1004,Z1004⟩,⟨Z1943,(R (R Z6488 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2777,(R (R Z7332 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z289,Z4352,Z289,Z289⟩,⟨Z1304,Z5490,Z1304,Z1304⟩,⟨Z2198,(R Z6771 u104 104),Z2198,Z2198⟩,⟨Z2979,(R (R Z7572 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4774,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1470 29),Z5797,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2381 u78 78),Z6908,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3274,(R (R Z7687 u24 24) u88 88),Z3274,Z3274⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z5098 u78 78),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z7204,Z2575,Z2575⟩,⟨Z3639,(R Z7800 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4040 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R (R Z5310 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2022 103),(R Z6546 u98 98),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),(R Z7357 u98 98),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4536,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1349,(R (R Z5614 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2238,(R (R Z6820 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3037,(R (R (R Z7633 u24 24) u88 88) u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z559 u76 76),Z4831,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2453 16),(R (R Z6976 u24 24) u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3315 u124 124),(R Z7708 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1797 103),(R Z6256 u98 98),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R (R (R Z5184 u60 60) u78 78) u124 124),Z932,Z932⟩,⟨Z1832,(R Z6418 u104 104),Z1832,Z1832⟩,⟨Z2673,Z7262,Z2673,Z2673⟩⟩,⟨⟨Z180,(R Z4182 u78 78),Z180,Z180⟩,⟨(R Z1142 u88 88),(R (R Z5379 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2056,Z6632,Z2056,Z2056⟩,⟨Z2861,Z7496,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4612 u60 60) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1394,Z5697,Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R Z6845 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3179,(R (R Z7654 u24 24) u88 88),Z3179,Z3179⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4891 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),(R Z5992 u98 98),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,(R (R Z7742 u98 98) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z984,Z5217,Z984,Z984⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R (R Z6464 u24 24) u88 88) u104 104),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2750,Z7287,Z2750,Z2750⟩⟩,⟨⟨Z244,(R (R Z4244 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1196 u88 88),Z5434,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2166,(R Z6756 u104 104),Z2166,Z2166⟩,⟨(R u113 Z2928 113),Z7518,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R (R Z4722 u60 60) u124 124),Z459,Z459⟩,⟨(R u12 Z1425 12),(R (R Z5750 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2333 45),Z6863,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3242,(R (R Z7674 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z767,(R (R (R Z5070 u60 60) u78 78) u124 124),Z767,Z767⟩,⟨Z1604,Z6066,Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R Z7137 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,(R Z7772 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3984,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1017,Z5279,Z1017,Z1017⟩,⟨Z1960,Z6500,Z1960,Z1960⟩,⟨Z2781,(R (R Z7337 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z296,Z4368,Z296,Z296⟩,⟨Z1323,Z5501,Z1323,Z1323⟩,⟨Z2209,Z6776,Z2209,Z2209⟩,⟨(R Z2993 u124 124),(R (R Z7577 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4793,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1484 93),Z5807,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R (R Z6920 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3293,(R Z7691 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z5108 u78 78),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6188 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z7212,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3645,(R Z7806 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4124 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z5325,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6568 u98 98),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2823 103),Z7364,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4544 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1356,Z5623,Z1356,Z1356⟩,⟨(R u12 Z2251 12),(R (R Z6824 u24 24) u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,(R (R Z7638 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R Z563 u76 76),Z4849,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1500,(R (R Z5861 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2473,(R Z6982 u98 98),Z2473,Z2473⟩,⟨Z3321,Z7712,Z3321,Z3321⟩⟩,⟨⟨Z894,(R Z5142 u78 78),Z894,Z894⟩,⟨(R u103 Z1810 103),Z6270,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),Z7242,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5189 u78 78),Z941,Z941⟩,⟨Z1836,Z6434,Z1836,Z1836⟩,⟨(R Z2678 u124 124),(R Z7267 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z189 u76 76),Z4196,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1146,(R (R Z5387 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u109 Z2116 109),Z6660,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4620,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1406,(R (R Z5706 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6849,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z4898 u60 60) u124 124),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1568 29),(R Z6000 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,(R (R Z7746 u98 98) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z5240,Z989,Z989⟩,⟨(R u109 Z1906 109),(R (R Z6472 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,(R Z7310 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z262,Z4254,Z262,Z262⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨(R Z2183 u98 98),Z6761,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2942,(R Z7525 u98 98),Z2942,Z2942⟩⟩,⟨⟨Z478,(R Z4754 u78 78),Z478,Z478⟩,⟨Z1441,Z5760,Z1441,Z1441⟩,⟨(R u45 Z2338 45),Z6871,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3260,(R (R Z7678 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R Z774 u80 80),(R Z5079 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1639,Z6076,Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R Z7178 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3596,Z7776,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,(R (R Z5295 u60 60) u124 124),Z1024,Z1024⟩,⟨(R (R Z1973 u98 98) u104 104),Z6524,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2785,(R (R Z7341 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z300,Z4454,Z300,Z300⟩,⟨Z1335,Z5508,Z1335,Z1335⟩,⟨Z2220,Z6801,Z2220,Z2220⟩,⟨Z2997,(R Z7590 u98 98),Z2997,Z2997⟩⟩,⟨⟨Z538,Z4808,Z538,Z538⟩,⟨(R u93 Z1488 93),Z5813,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6947 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3300,(R Z7696 u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z792 16),(R Z5117 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1735,Z6200,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3654,(R Z7812 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4138 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z5345,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2041,Z6578,Z2041,Z2041⟩,⟨(R u103 Z2833 103),(R Z7371 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4576,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,(R (R Z5647 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2263 u60 60),(R (R Z6828 u24 24) u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3048 u124 124),(R (R Z7642 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4858,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1506 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6991,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3337,Z7720,Z3337,Z3337⟩⟩,⟨⟨Z905,(R Z5148 u78 78),Z905,Z905⟩,⟨Z1820,(R (R Z6354 u24 24) u88 88),Z1820,Z1820⟩,⟨(R Z2649 u60 60),Z7246,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z5197,Z962,Z962⟩,⟨Z1852,Z6448,Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z7272,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z193 u76 76),Z4213,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1171 u24 24),(R (R Z5409 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2133,(R (R Z6719 u24 24) u88 88),Z2133,Z2133⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7508 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4698 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R (R Z5722 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6854,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5057 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z6020,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z7088,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,(R Z7752 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z5254,Z997,Z997⟩,⟨Z1928,(R (R Z6480 u24 24) u88 88),Z1928,Z1928⟩,⟨Z2772,Z7316,Z2772,Z2772⟩⟩,⟨⟨Z276,(R (R Z4302 u60 60) u124 124),Z276,Z276⟩,⟨(R u93 Z1287 93),Z5469,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2187 u98 98),(R (R Z6767 u24 24) u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2968 u60 60),(R (R Z7567 u24 24) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4763 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5783 u60 60) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2358 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3266,(R (R Z7682 u24 24) u88 88),Z3266,Z3266⟩⟩,⟨⟨(R u16 Z780 16),(R Z5087 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1655 u80 80),(R (R Z6122 u24 24) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),Z7185,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,Z7785,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4030,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,(R (R Z5304 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u103 Z2015 103),(R (R Z6538 u98 98) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,(R Z7353 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z329,Z4476,Z329,Z329⟩,⟨Z1344,(R (R Z5556 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2225,(R Z6810 u104 104),Z2225,Z2225⟩,⟨(R Z3020 u60 60),(R Z7606 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z555,Z4812,Z555,Z555⟩,⟨(R u93 Z1492 93),Z5838,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6972 u24 24) u88 88) u98 98),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3310,Z7704,Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R Z1788 u39 39),Z6244,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4162 u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1114,Z5358,Z1114,Z1114⟩,⟨Z2045,Z6592,Z2045,Z2045⟩,⟨Z2843,Z7378,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z355 16),Z4588,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1380,Z5658,Z1380,Z1380⟩,⟨Z2279,Z6833,Z2279,Z2279⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7646 u24 24) u88 88) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4869,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1510 29),Z5962,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2491 49),(R Z7009 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R (R Z7733 u98 98) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z921,(R Z5161 u78 78),Z921,Z921⟩,⟨Z1824,(R Z6362 u98 98),Z1824,Z1824⟩,⟨(R Z2653 u60 60),(R Z7250 u98 98),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z927,(R (R (R Z5175 u60 60) u78 78) u124 124),Z927,Z927⟩,⟨Z1829,(R Z6412 u98 98),Z1829,Z1829⟩,⟨Z2666,(R Z7257 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z174,(R (R (R Z4178 u60 60) u78 78) u124 124),Z174,Z174⟩,⟨Z1139,Z5373,Z1139,Z1139⟩,⟨(R Z2052 u39 39),(R Z6606 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2852,(R (R Z7489 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z364 16),Z4608,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1389,(R (R Z5677 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u45 Z2312 45),(R Z6841 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7651 u24 24) u88 88) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4875,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1533 93),(R (R Z5983 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z7022,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R Z7739 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z5207,Z979,Z979⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z6458 u24 24) u88 88),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2734,Z7282,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4240,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,Z5421,Z1192,Z1192⟩,⟨Z2156,Z6753,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z7515,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4712 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1416 12),Z5742,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2329,(R Z6859 u104 104),Z2329,Z2329⟩,⟨Z3234,(R (R Z7670 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨Z696,(R Z5067 u78 78),Z696,Z696⟩,⟨(R u93 Z1593 93),(R (R Z6056 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z7113 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R Z7769 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z5265 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1945,(R (R Z6490 u24 24) u88 88),Z1945,Z1945⟩,⟨Z2778,(R (R (R Z7333 u24 24) u88 88) u98 98),Z2778,Z2778⟩⟩,⟨⟨Z292,Z4356,Z292,Z292⟩,⟨Z1307,(R (R Z5491 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2199,Z6772,Z2199,Z2199⟩,⟨Z2982,(R (R Z7574 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z512,(R (R Z4781 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1473 29),Z5798,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),(R Z6909 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3278,(R Z7688 u98 98),Z3278,Z3278⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6180,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z7208,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3641,(R Z7801 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,(R (R Z5311 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u103 Z2023 103),(R Z6548 u98 98),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),(R Z7359 u98 98),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z334,Z4540,Z334,Z334⟩,⟨Z1353,Z5618,Z1353,Z1353⟩,⟨Z2241,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2241,Z2241⟩,⟨Z3038,(R (R Z7634 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4835 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2455 16),(R (R Z6977 u24 24) u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3316 u124 124),(R Z7709 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1798 103),(R Z6264 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),(R (R Z7237 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R Z5185 u78 78),Z933,Z933⟩,⟨Z1833,(R Z6420 u104 104),Z1833,Z1833⟩,⟨(R Z2675 u124 124),Z7264,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z183,(R Z4184 u78 78),Z183,Z183⟩,⟨(R Z1143 u88 88),Z5380,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6636,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2862 u24 24),(R (R Z7501 u24 24) u88 88),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z380,Z4614,Z380,Z380⟩,⟨Z1395,(R (R Z5699 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z6846 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3181,(R (R Z7655 u24 24) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R u12 Z581 12),Z4894,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1557 29),Z5994,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z7054,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,(R (R Z7743 u98 98) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5218,Z985,Z985⟩,⟨Z1871,(R (R Z6466 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2754,Z7307,Z2754,Z2754⟩⟩,⟨⟨Z247,Z4246,Z247,Z247⟩,⟨(R Z1197 u88 88),Z5436,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,Z6757,Z2174,Z2174⟩,⟨(R u113 Z2933 113),Z7519,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4724 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1427 12),(R (R Z5751 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2334 45),Z6864,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3245,(R (R Z7675 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R Z771 u80 80),(R Z5071 u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6068,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z7174,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R Z7773 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,⟨Z1018,Z5281,Z1018,Z1018⟩,⟨Z1970,(R Z6504 u104 104),Z1970,Z1970⟩,⟨Z2782,(R (R Z7338 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4410 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1327,Z5505,Z1327,Z1327⟩,⟨Z2212,Z6777,Z2212,Z2212⟩,⟨(R Z2994 u124 124),Z7583,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4796 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1485 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6922 u98 98),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3294,(R Z7692 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z5110 u78 78),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1723,Z6192,Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R Z7219 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3647,(R Z7808 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4126 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z5330,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6570 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2829 103),Z7365,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4548,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1357,Z5633,Z1357,Z1357⟩,⟨(R u12 Z2255 12),(R (R Z6825 u24 24) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3044,(R (R Z7639 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z564,Z4850,Z564,Z564⟩,⟨(R u29 Z1502 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u104 104),(R Z6984 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3326,Z7716,Z3326,Z3326⟩⟩,⟨⟨Z900,(R Z5143 u78 78),Z900,Z900⟩,⟨Z1815,Z6288,Z1815,Z1815⟩,⟨Z2626,Z7243,Z2626,Z2626⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,(R (R (R Z5190 u60 60) u78 78) u124 124),Z957,Z957⟩,⟨Z1837,Z6436,Z1837,Z1837⟩,⟨(R Z2679 u124 124),(R Z7269 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z190,Z4202,Z190,Z190⟩,⟨(R Z1147 u88 88),Z5388,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),Z6664,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R (R Z7505 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4662 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1407,(R (R Z5714 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6850,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u12 Z585 12),Z4899,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1569 29),Z6004,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z7084,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R Z7748 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,Z5242,Z991,Z991⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6474 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z7311,Z2768,Z2768⟩⟩,⟨⟨Z263,Z4278,Z263,Z263⟩,⟨(R u29 Z1255 29),Z5452,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u98 98),Z6762,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2946,Z7549,Z2946,Z2946⟩⟩,⟨⟨Z495,(R Z4755 u78 78),Z495,Z495⟩,⟨Z1444,(R (R Z5771 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2339 45),Z6872,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3261,(R (R Z7679 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨Z776,(R Z5081 u78 78),Z776,Z776⟩,⟨Z1645,Z6078,Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R Z7180 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z7779,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4016,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,Z5299,Z1025,Z1025⟩,⟨(R Z1974 u104 104),Z6528,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,(R (R Z7342 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4458 u60 60) u124 124),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1336,Z5527,Z1336,Z1336⟩,⟨Z2222,(R (R Z6806 u24 24) u88 88),Z2222,Z2222⟩,⟨(R Z2998 u124 124),(R Z7591 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z550,Z4809,Z550,Z550⟩,⟨(R u93 Z1489 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3304,(R Z7697 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z793 16),(R Z5118 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1736,Z6222,Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R (R (R Z7228 u24 24) u88 88) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3674,(R Z7816 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4146 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2042,Z6580,Z2042,Z2042⟩,⟨Z2835,(R Z7372 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z347,(R (R Z4578 u60 60) u124 124),Z347,Z347⟩,⟨Z1368,Z5648,Z1368,Z1368⟩,⟨Z2269,(R Z6829 u98 98),Z2269,Z2269⟩,⟨(R Z3049 u124 124),(R (R (R Z7643 u24 24) u88 88) u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4859,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1507 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6994 u98 98),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3351,Z7722,Z3351,Z3351⟩⟩,⟨⟨Z906,(R Z5150 u78 78),Z906,Z906⟩,⟨Z1821,(R (R Z6355 u24 24) u88 88),Z1821,Z1821⟩,⟨(R Z2650 u60 60),Z7247,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3852,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z5198,Z967,Z967⟩,⟨Z1853,(R (R Z6450 u24 24) u88 88),Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z7273,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4215,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R (R Z5412 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2136,(R (R Z6736 u24 24) u88 88),Z2136,Z2136⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7509 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4700 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5724,Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6855,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3208,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5058 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z6024,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,(R Z7754 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R (R Z5255 u60 60) u124 124),Z998,Z998⟩,⟨Z1936,(R (R Z6482 u24 24) u88 88),Z1936,Z1936⟩,⟨Z2773,(R (R Z7320 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z277,Z4306,Z277,Z277⟩,⟨(R u93 Z1292 93),Z5476,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u98 98),Z6768,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2969 u60 60),(R (R (R Z7568 u24 24) u88 88) u98 98),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z4765 u60 60) u78 78) u124 124),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5784,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2360 109),Z6903,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3267,(R (R Z7683 u24 24) u88 88),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z781 16),(R Z5088 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6124 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7186,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,Z7786,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1035,Z5305,Z1035,Z1035⟩,⟨(R u103 Z2016 103),(R (R Z6540 u98 98) u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2802,(R (R Z7354 u98 98) u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4502 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1345,(R (R Z5595 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2235,Z6813,Z2235,Z2235⟩,⟨(R Z3022 u60 60),(R Z7607 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z556,Z4815,Z556,Z556⟩,⟨(R u93 Z1493 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R (R Z6973 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3311 u124 124),(R Z7705 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 Z797 16),(R Z5125 u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1789,(R (R Z6246 u24 24) u88 88),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4170 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1119 u24 24),(R (R Z5360 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2046,Z6596,Z2046,Z2046⟩,⟨Z2845,Z7381,Z2845,Z2845⟩⟩,⟨⟨Z357,Z4596,Z357,Z357⟩,⟨Z1383,(R (R Z5660 u60 60) u124 124),Z1383,Z1383⟩,⟨(R (R Z2291 u76 76) u124 124),Z6834,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7647 u24 24) u88 88) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z573 12),Z4871,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),Z5966,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R Z7010 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3375,(R Z7734 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z922,(R (R (R Z5162 u60 60) u78 78) u124 124),Z922,Z922⟩,⟨Z1825,Z6392,Z1825,Z1825⟩,⟨(R Z2654 u60 60),(R Z7251 u98 98),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3821,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,(R Z5176 u78 78),Z930,Z930⟩,⟨Z1830,Z6414,Z1830,Z1830⟩,⟨Z2667,Z7259,Z2667,Z2667⟩⟩,⟨⟨Z177,(R (R (R Z4179 u60 60) u78 78) u124 124),Z177,Z177⟩,⟨Z1140,Z5376,Z1140,Z1140⟩,⟨(R Z2053 u39 39),(R Z6608 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2854,Z7490,Z2854,Z2854⟩⟩,⟨⟨Z366,(R (R Z4609 u60 60) u124 124),Z366,Z366⟩,⟨Z1391,Z5694,Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R Z6842 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z4886 u60 60) u124 124),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1535 93),(R (R Z5984 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z7030,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7740 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z5209,Z980,Z980⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6460 u24 24) u88 88),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2748,Z7284,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4242 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z5428 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2159,(R Z6754 u98 98),Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z7516,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4714,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1419 12),(R (R Z5744 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2331 45),(R Z6860 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3235,(R (R Z7672 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨Z724,(R Z5068 u78 78),Z724,Z724⟩,⟨(R u93 Z1594 93),Z6060,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),(R (R Z7117 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,(R Z7770 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z5271,Z1009,Z1009⟩,⟨Z1948,(R (R Z6492 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2779,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4358 u60 60) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1321,Z5499,Z1321,Z1321⟩,⟨Z2204,Z6773,Z2204,Z2204⟩,⟨Z2990,(R (R Z7575 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z516 12),Z4785,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1474 29),(R (R Z5799 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z6916,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3279,(R (R Z7689 u98 98) u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z786 16),(R Z5101 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7209,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3642,(R Z7803 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),Z5318,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6560 u98 98),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z7360 u98 98),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4542 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1354,Z5621,Z1354,Z1354⟩,⟨Z2242,(R (R Z6822 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3041,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z561 u76 76),Z4839,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2456,(R (R Z6979 u24 24) u88 88),Z2456,Z2456⟩,⟨Z3317,(R Z7710 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5139 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1808 103),Z6266,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R Z7238 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R (R Z5187 u60 60) u78 78) u124 124),Z934,Z934⟩,⟨Z1834,Z6424,Z1834,Z1834⟩,⟨(R Z2676 u124 124),(R Z7265 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z186,(R Z4186 u78 78),Z186,Z186⟩,⟨(R Z1144 u88 88),Z5381,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),Z6640,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2864 u24 24),(R (R (R Z7502 u24 24) u88 88) u98 98),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4616,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1396,(R (R Z5702 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R Z6847 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3182,(R (R Z7656 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4895 u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1564 29),Z5996,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,(R (R Z7744 u98 98) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R (R Z5219 u60 60) u124 124),Z986,Z986⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6468 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2762,(R (R Z7308 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z255,Z4248,Z255,Z255⟩,⟨(R Z1198 u88 88),Z5439,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,Z6758,Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z7520,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4726 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1430 12),Z5754,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2335 45),Z6867,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3246,(R (R Z7676 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R Z772 u80 80),(R Z5075 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1625 16),(R Z6070 u104 104),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2529 49),(R (R Z7176 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7774 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R (R Z5282 u60 60) u124 124),Z1019,Z1019⟩,⟨(R (R Z1971 u98 98) u104 104),Z6508,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2783,(R (R Z7339 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z298 u78 78),Z4442,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1330,(R (R Z5506 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2217,Z6778,Z2217,Z2217⟩,⟨(R Z2995 u124 124),Z7586,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4799,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1486 93),Z5809,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z6923,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3298,(R Z7694 u98 98),Z3298,Z3298⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1733,(R Z6194 u98 98),Z1733,Z1733⟩,⟨(R u49 Z2587 49),Z7222,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3649,(R Z7809 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4130 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z5342,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6572 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2830 103),Z7369,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4556,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨(R u12 Z2257 12),(R (R Z6826 u24 24) u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3046 u124 124),(R (R Z7640 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4852,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1504 29),Z5864,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6986,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3328,Z7718,Z3328,Z3328⟩⟩,⟨⟨Z901,(R Z5144 u78 78),Z901,Z901⟩,⟨Z1818,Z6352,Z1818,Z1818⟩,⟨Z2628,Z7244,Z2628,Z2628⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R (R (R Z5191 u60 60) u78 78) u124 124),Z959,Z959⟩,⟨Z1838,Z6440,Z1838,Z1838⟩,⟨(R Z2680 u124 124),(R Z7270 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4210,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1148,(R (R Z5400 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z6680,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R (R Z7506 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4682 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1408,Z5718,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6851,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z4901 u60 60) u124 124),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1580 93),Z6006,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z7085 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z7749 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,(R (R Z5244 u60 60) u124 124),Z992,Z992⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6476 u24 24) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z7313,Z2769,Z2769⟩⟩,⟨⟨Z267,Z4294,Z267,Z267⟩,⟨(R u93 Z1281 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,Z6763,Z2185,Z2185⟩,⟨Z2963,Z7550,Z2963,Z2963⟩⟩,⟨⟨Z505,(R Z4758 u78 78),Z505,Z505⟩,⟨Z1450,(R (R Z5776 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2356 109),Z6873,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R (R Z7680 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z5083 u78 78),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6080,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z7181,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7782,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,(R (R Z5300 u60 60) u124 124),Z1029,Z1029⟩,⟨(R Z1975 u98 98),(R Z6534 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,(R Z7345 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z325 u39 39),Z4462,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1341,(R (R Z5529 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2223,(R Z6808 u98 98),Z2223,Z2223⟩,⟨Z2999,(R Z7597 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z551,(R (R Z4810 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1490 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6965,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3305,Z7699,Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z5120 u78 78),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1737,Z6224,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R (R Z7229 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z7820,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4148 u78 78),Z141,Z141⟩,⟨Z1091,Z5352,Z1091,Z1091⟩,⟨Z2043,Z6584,Z2043,Z2043⟩,⟨Z2840,(R Z7374 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z353,(R (R Z4580 u60 60) u124 124),Z353,Z353⟩,⟨Z1369,(R (R Z5651 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2270,Z6830,Z2270,Z2270⟩,⟨(R Z3050 u124 124),(R (R (R (R Z7644 u24 24) u88 88) u98 98) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4862,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1508 29),Z5871,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6995 u98 98),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3352,Z7723,Z3352,Z3352⟩⟩,⟨⟨Z907,(R (R (R Z5154 u60 60) u78 78) u124 124),Z907,Z907⟩,⟨Z1822,(R (R Z6356 u24 24) u88 88),Z1822,Z1822⟩,⟨Z2651,(R Z7248 u98 98),Z2651,Z2651⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,Z5203,Z968,Z968⟩,⟨Z1854,(R (R Z6452 u24 24) u88 88),Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z7275,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4220,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1173 u24 24),Z5413,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2150,Z6748,Z2150,Z2150⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7510 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4702,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5734,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6856 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,(R (R (R Z7666 u24 24) u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5060 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6028,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,(R Z7756 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5259,Z999,Z999⟩,⟨Z1937,(R (R Z6484 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2775,(R Z7322 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z285,Z4334,Z285,Z285⟩,⟨(R u93 Z1293 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z6769 u98 98),Z2189,Z2189⟩,⟨(R Z2970 u60 60),(R (R (R Z7570 u24 24) u88 88) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4767 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5786 u60 60) u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2361 109),(R (R Z6905 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3268,(R (R Z7684 u24 24) u88 88),Z3268,Z3268⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z5093 u78 78),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6146,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z7187,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3635,(R Z7797 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4038 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2019 103),(R Z6544 u98 98),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),(R Z7355 u98 98),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z331,(R (R Z4504 u60 60) u124 124),Z331,Z331⟩,⟨Z1347,(R (R Z5605 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2236,(R (R Z6818 u24 24) u88 88),Z2236,Z2236⟩,⟨(R Z3023 u60 60),(R Z7609 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z557,(R (R Z4823 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1494 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2435,Z2435⟩,⟨(R Z3312 u124 124),(R Z7706 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5132 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u39 39),(R (R Z6248 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4172 u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1127,Z5368,Z1127,Z1127⟩,⟨Z2049,Z6600,Z2049,Z2049⟩,⟨Z2846,Z7383,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z358 16),Z4601,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1384,(R (R Z5669 u60 60) u124 124),Z1384,Z1384⟩,⟨(R (R Z2292 u76 76) u124 124),Z6837,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7648 u24 24) u88 88) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4872,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),Z5980,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),(R Z7011 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3385,(R Z7735 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z924,(R Z5163 u78 78),Z924,Z924⟩,⟨Z1826,(R (R Z6402 u24 24) u88 88),Z1826,Z1826⟩,⟨Z2660,(R Z7252 u98 98),Z2660,Z2660⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z931,(R (R (R Z5180 u60 60) u78 78) u124 124),Z931,Z931⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨Z2670,Z7260,Z2670,Z2670⟩⟩,⟨⟨Z179,(R (R (R Z4180 u60 60) u78 78) u124 124),Z179,Z179⟩,⟨Z1141,Z5378,Z1141,Z1141⟩,⟨(R Z2055 u39 39),(R Z6624 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2857,Z7494,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4610 u60 60) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1392,(R (R Z5695 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R Z6843 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3169,(R (R Z7653 u24 24) u88 88),Z3169,Z3169⟩⟩,⟨⟨(R u12 Z579 12),Z4889,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1553,(R Z5990 u98 98),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z7039,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,(R (R Z7741 u98 98) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z5211,Z983,Z983⟩,⟨(R Z1869 u104 104),(R (R (R Z6462 u24 24) u88 88) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2749,Z7286,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4243 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),Z5432,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,Z6755,Z2165,Z2165⟩,⟨(R u113 Z2927 113),Z7517,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4716,Z455,Z455⟩,⟨(R u12 Z1421 12),(R (R Z5747 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2332 45),(R Z6861 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,(R (R Z7673 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z729 16),(R Z5069 u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1595 93),(R Z6062 u98 98),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),Z7126,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R Z7771 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1015 u24 24),(R (R Z5274 u60 60) u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1949,(R Z6496 u98 98),Z1949,Z1949⟩,⟨Z2780,(R (R Z7336 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),Z4364,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1322,(R (R Z5500 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2207,Z6774,Z2207,Z2207⟩,⟨Z2991,(R (R Z7576 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z517 12),Z4792,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1483 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),Z6918,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3284,(R Z7690 u98 98),Z3284,Z3284⟩⟩,⟨⟨(R u16 Z787 16),(R Z5104 u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6186 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7210,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,(R Z7805 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),Z5323,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6564 u98 98),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2822,(R Z7362 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4543 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1355,(R (R Z5622 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u12 Z2246 12),(R (R Z6823 u24 24) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3042,(R (R Z7637 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4846 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,(R (R Z6981 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3318,(R Z7711 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5141 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1809 103),Z6268,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z7240 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5188 u78 78),Z936,Z936⟩,⟨Z1835,Z6432,Z1835,Z1835⟩,⟨Z2677,(R Z7266 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R Z188 u76 76),Z4190,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1145 u88 88),Z5383,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),Z6656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2866 u24 24),(R (R Z7503 u24 24) u88 88),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4618,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1405,(R (R Z5705 u60 60) u124 124),Z1405,Z1405⟩,⟨(R u109 Z2318 109),(R Z6848 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,(R (R Z7659 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4896,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1566 29),(R Z5998 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z7082,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,(R (R Z7745 u98 98) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R (R Z5232 u60 60) u124 124),Z988,Z988⟩,⟨(R u109 Z1905 109),(R (R Z6470 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z7309,Z2763,Z2763⟩⟩,⟨⟨Z261,Z4250,Z261,Z261⟩,⟨(R Z1199 u88 88),(R (R Z5440 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,Z6759,Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R Z7524 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4728 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1440,Z5757,Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z6869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,(R (R Z7677 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),(R Z5077 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1628 u24 24),Z6074,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2530 49),Z7177,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3594,(R Z7775 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4006,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨(R (R Z1972 u98 98) u104 104),Z6512,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2784,(R (R Z7340 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z299 u78 78),Z4450,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1333,(R (R Z5507 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2219,(R (R Z6794 u24 24) u88 88),Z2219,Z2219⟩,⟨(R Z2996 u124 124),(R (R Z7589 u98 98) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z531,Z4804,Z531,Z531⟩,⟨(R u93 Z1487 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),(R Z6924 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3299,(R Z7695 u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z791 16),(R Z5114 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1734,(R Z6196 u98 98),Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z7224,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3651,(R Z7811 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4132 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z5343,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2029 103),Z6576,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),(R Z7370 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4568,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,(R (R Z5644 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u12 Z2260 12),(R (R Z6827 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3047 u124 124),(R (R Z7641 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4856 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),Z6987,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3335,Z7719,Z3335,Z3335⟩⟩,⟨⟨Z904,(R (R (R Z5145 u60 60) u78 78) u124 124),Z904,Z904⟩,⟨Z1819,(R (R Z6353 u24 24) u88 88),Z1819,Z1819⟩,⟨Z2647,Z7245,Z2647,Z2647⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5196,Z960,Z960⟩,⟨Z1842,Z6444,Z1842,Z1842⟩,⟨Z2681,(R Z7271 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z192 u76 76),Z4212,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1167,(R (R Z5405 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z6688,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,(R (R Z7507 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4692,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5719,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z6853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4902 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),Z6008,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z7086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R Z7751 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,Z5249,Z993,Z993⟩,⟨Z1924,(R (R Z6478 u24 24) u88 88),Z1924,Z1924⟩,⟨Z2771,Z7314,Z2771,Z2771⟩⟩,⟨⟨Z269,Z4298,Z269,Z269⟩,⟨(R u93 Z1286 93),Z5464,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u98 98),Z6766,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2965,Z7555,Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4761 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5780 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2357 109),Z6877,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3264,(R (R Z7681 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1654 u88 88),Z6084,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),Z7183,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7784,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5301,Z1030,Z1030⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6536 u98 98),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2791,Z7346,Z2791,Z2791⟩⟩,⟨⟨Z328,Z4474,Z328,Z328⟩,⟨Z1343,Z5537,Z1343,Z1343⟩,⟨Z2224,Z6809,Z2224,Z2224⟩,⟨Z3018,Z7601,Z3018,Z3018⟩⟩,⟨⟨Z554,Z4811,Z554,Z554⟩,⟨(R u93 Z1491 93),Z5816,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6971 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3306,Z7700,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z5122 u78 78),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3677,Z7841,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4156 u78 78),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1095,Z5353,Z1095,Z1095⟩,⟨Z2044,Z6588,Z2044,Z2044⟩,⟨Z2841,(R Z7375 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z354,Z4584,Z354,Z354⟩,⟨Z1370,Z5654,Z1370,Z1370⟩,⟨Z2273,(R Z6831 u104 104),Z2273,Z2273⟩,⟨Z3051,(R (R (R Z7645 u24 24) u88 88) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4865 u60 60) u124 124),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1509 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z7003,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z7728,Z3357,Z3357⟩⟩,⟨⟨Z920,(R Z5158 u78 78),Z920,Z920⟩,⟨Z1823,Z6360,Z1823,Z1823⟩,⟨(R Z2652 u60 60),(R (R Z7249 u98 98) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3857,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5204,Z969,Z969⟩,⟨Z1864,(R (R (R Z6454 u24 24) u88 88) u98 98),Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z7278,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4234,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R (R Z5415 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2151,Z6750,Z2151,Z2151⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7511 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4704,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5735 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z6857 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R (R Z7667 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5062 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6050,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R (R Z7111 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3508,(R Z7757 u98 98),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,Z5262,Z1003,Z1003⟩,⟨Z1940,(R (R Z6486 u24 24) u88 88),Z1940,Z1940⟩,⟨Z2776,Z7323,Z2776,Z2776⟩⟩,⟨⟨Z286,Z4336,Z286,Z286⟩,⟨(R u93 Z1299 93),Z5480,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z6770,Z2197,Z2197⟩,⟨(R Z2972 u60 60),(R (R Z7571 u24 24) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4768,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R Z6907 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3273,(R (R Z7685 u24 24) u88 88),Z3273,Z3273⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z5097 u78 78),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6152,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R Z7798 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4039 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1037 u88 88),Z5308,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6545 u98 98),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2815,(R Z7356 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z332,Z4534,Z332,Z332⟩,⟨Z1348,Z5610,Z1348,Z1348⟩,⟨Z2237,(R (R (R Z6819 u24 24) u88 88) u98 98),Z2237,Z2237⟩,⟨(R Z3024 u60 60),(R Z7611 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z558,Z4829,Z558,Z558⟩,⟨(R u93 Z1495 93),Z5848,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2452,(R (R Z6975 u24 24) u88 88),Z2452,Z2452⟩,⟨(R Z3313 u124 124),(R Z7707 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5133 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1796 103),Z6252,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3696⟩⟩,⟨⟨⟨Z164,(R Z4174 u78 78),Z164,Z164⟩,⟨Z1128,Z5369,Z1128,Z1128⟩,⟨Z2050,(R Z6604 u104 104),Z2050,Z2050⟩,⟨Z2848,Z7385,Z2848,Z2848⟩⟩,⟨⟨Z360,Z4604,Z360,Z360⟩,⟨Z1385,Z5674,Z1385,Z1385⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6839 u98 98),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7649 u24 24) u88 88) u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4873 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1530 93),(R (R Z5981 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z7013 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3427,(R Z7736 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z925,(R Z5173 u78 78),Z925,Z925⟩,⟨Z1827,(R (R Z6404 u24 24) u88 88),Z1827,Z1827⟩,⟨Z2661,(R Z7254 u98 98),Z2661,Z2661⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29017 ok29017)
