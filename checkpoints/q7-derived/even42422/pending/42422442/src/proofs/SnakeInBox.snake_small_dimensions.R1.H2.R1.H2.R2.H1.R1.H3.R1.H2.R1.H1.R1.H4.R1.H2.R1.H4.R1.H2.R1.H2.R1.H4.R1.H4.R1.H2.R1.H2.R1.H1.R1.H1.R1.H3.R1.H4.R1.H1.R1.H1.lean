import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s38332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105473) (lf 1130533259983028262) (lf 57349)) (node (lf 532505) (lf 112155286634531) (lf 9002902898769591320590) (lf 532505)) (node (lf 12953559225) (lf 11677319198) (lf 9445831973799331790956) (lf 12953559225)) (node (lf 1826911) (lf 9298167925027583557696) (lf 1826911) (lf 1826911))) (node (node (lf 1122313) (lf 3440941) (lf 130852286480472) (lf 1122313)) (node (lf 15906218155) (lf 116553870327875) (lf 7305739397988488773654) (lf 15906218155)) (node (lf 99135164195684672269221896) (lf 95665028186152) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 9372081013107238862932) (lf 15638241477) (lf 15638241477))) (node (node (lf 663567) (lf 3490139) (lf 8707610875103090622472) (lf 663567)) (node (lf 134702322458773) (lf 10200875032) (lf 9076843009546522525732) (lf 134702322458773)) (node (lf 53331750412365) (lf 109962706092076) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 1130512367516958732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870385950048390) (lf 1134990677303123992) (lf 8560117989505461846028) (lf 963870385950048390)) (node (lf 516147) (lf 95667980976156) (lf 9445804923614265196600) (lf 516147)) (node (lf 135804116164807) (lf 109963242962996) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 1098963531162615828) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1204363) (lf 1157564759124213952) (lf 1071957876786708536) (lf 1204363)) (node (lf 125905692565637) (lf 11678277678) (lf 9076842997451894620174) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 105558351282206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 70925010280529) (lf 954873079682203720) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 109961364447364) (lf 3391803) (lf 1130537662727225452) (lf 109961364447364)) (node (lf 11142328850567594852366) (lf 1135023662652096579) (lf 1062931982679998486) (lf 11142328850567594852366)) (node (lf 1044949476249731208) (lf 105560632983592) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798663) (lf 138002668584987) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801187861) (lf 3244397) (lf 7674737322161552801800) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 105563317338136) (lf 8560172046994641551398) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 1008900882047959084) (lf 123159329734856) (lf 123159329734856)) (node (lf 110621361578709332567834670) (lf 1130485979371716622) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 48929945329673) (lf 963877533110681628) (lf 1152998479011446796) (lf 48929945329673)) (node (lf 1400987) (lf 864776897878818844) (lf 9076843027138708570180) (lf 1400987)) (node (lf 48934106505241) (lf 12080513076) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310192311) (lf 137998776336406) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 1130534361507938372) (lf 10000343173)) (node (lf 1035923583015338118) (lf 105558351306816) (lf 747678907909849108) (lf 1035923583015338118)) (node (lf 98531217821735768226848834) (lf 1135019264605519902) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942183) (lf 9298113888429124780108) (lf 942183) (lf 942183))) (node (node (lf 3020136461) (lf 3260743) (lf 8781280757807751200776) (lf 3020136461)) (node (lf 12886327468) (lf 1597552) (lf 7231952429390097743908) (lf 12886327468)) (node (lf 100344237589254090412032012) (lf 1144026463994478632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731139051561) (lf 882790748243132424) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108257235077) (lf 3309943) (lf 8781695088973470040072) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 138548666662936) (lf 9076870032243798425638) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 109962840309806) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084186217) (lf 1044920335231418382) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269787) (lf 95668450738206) (lf 8781325797102559870990) (lf 1269787)) (node (lf 12953559213) (lf 10469621788) (lf 9003074066341757288518) (lf 12953559213)) (node (lf 2056413) (lf 1135007169977630774) (lf 2056413) (lf 2056413)) (node (lf 70926889558125) (lf 882795697320525860) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 1130538759688732742) (lf 2617368583)) (node (lf 11745468587) (lf 13423370312) (lf 8560226080294565445652) (lf 11745468587)) (node (lf 48933703852103) (lf 138546787516446) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 1135030259721961550) (lf 1990851) (lf 1990851))) (node (node (lf 3154370575) (lf 3391829) (lf 9076473698983914684424) (lf 3154370575)) (node (lf 93089501971846011145191444) (lf 83565568311320) (lf 8707755005684329529380) (lf 93089501971846011145191444)) (node (lf 130306960629901) (lf 16912449576) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 1107970729612066824) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 3473791) (lf 7305586270103599759372) (lf 47832447049751)) (node (lf 11511056563710617616408) (lf 954848888546983964) (lf 8707800052675719594040) (lf 11511056563710617616408)) (node (lf 990909030104334484) (lf 9298167915131978907694) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 738675560972320788) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 123156241842206) (lf 8781397854696597929998) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 112155286634526) (lf 1062977062656868440) (lf 8523341879)) (node (lf 6241820749) (lf 8265060184905422045248) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 1130537657895387172) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155655) (lf 70927023743073) (lf 1130537658029604902) (lf 155655)) (node (lf 319523) (lf 10939662376) (lf 8707800029585975410702) (lf 319523)) (node (lf 1153027620231151800) (lf 98961281417246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338079) (lf 138551351017536) (lf 6510338079) (lf 6510338079))) (node (node (lf 40134925950981) (lf 3457327) (lf 140754333728856) (lf 40134925950981)) (node (lf 15906218149) (lf 639043) (lf 9076626829067826954262) (lf 15906218149)) (node (lf 128107132035271) (lf 1008905279020367912) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 138552827412566) (lf 15906676901) (lf 15906676901))) (node (node (lf 663561) (lf 3490145) (lf 7674674271766769500168) (lf 663561)) (node (lf 9002839869819446395028) (lf 774702706307989528) (lf 9445795905419894161444) (lf 9002839869819446395028)) (node (lf 62128917192783) (lf 8265060173910305767468) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127393965) (lf 1044920335097200652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759301653) (lf 774708756574732316) (lf 8560172032700990390284) (lf 31337759301653)) (node (lf 1564861) (lf 8264952078723155656732) (lf 8707755023276515573828) (lf 1564861)) (node (lf 122609976533143) (lf 9298077846437966217268) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260759) (lf 1153059503249293332) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1089541) (lf 3162371) (lf 1153059505665212472) (lf 1089541)) (node (lf 1026919682161262724) (lf 954862087988478004) (lf 9445795893325266255886) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 12885426206) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194929471084095537232) (lf 117661166649416) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5033287691) (lf 3408193) (lf 1130538762238869612) (lf 5033287691)) (node (lf 16040452267) (lf 14362001475) (lf 8781695096670051434518) (lf 16040452267)) (node (lf 13758980235) (lf 963880277192015912) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 698136016694919176) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 9076689871766028861448) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 112160387203096) (lf 8781541983078813581350) (lf 105015777091751)) (node (lf 123159329734856) (lf 138550008840236) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 1130494775464869902) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5973155865) (lf 107212853608476) (lf 9445777877827245113356) (lf 5973155865)) (node (lf 1548349) (lf 109961632350236) (lf 8560226107782356140102) (lf 1548349)) (node (lf 12691760790363645214744) (lf 8265006136212335362102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1144050111280234678) (lf 1130533258909286422) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 1153059506470518852) (lf 11074117765)) (node (lf 22542605918217) (lf 1008913531800387648) (lf 828743701202665492) (lf 22542605918217)) (node (lf 127008023060679) (lf 639006) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 123158993305676) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3457353) (lf 8707502788712033533960) (lf 95118293049483)) (node (lf 3691421747) (lf 139651063988336) (lf 8560118002699601379364) (lf 3691421747)) (node (lf 114912724082885) (lf 963886874261880872) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 936833943771676680) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 8781713103371979554824) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 864776894657314844) (lf 882806687940509752) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 9371864819434403758126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577380161132323242064) (lf 1071934784021946382) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1269907) (lf 105564055535646) (lf 7231862345302922264590) (lf 1269907)) (node (lf 12685058205) (lf 117658213859356) (lf 1062963868517204048) (lf 12685058205)) (node (lf 2056415) (lf 963870383332311094) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658288700) (lf 936838887815544859) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 1044949473161969744) (lf 4765048839)) (node (lf 15772016811) (lf 112163272900684) (lf 8707908119275567382548) (lf 15772016811)) (node (lf 48933166964745) (lf 1144052852273938462) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 16912449614) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370723245044522893318) (lf 3408215) (lf 7305649318299359805448) (lf 81605370723245044522893318)) (node (lf 101716973740197) (lf 864774695634059288) (lf 8560226089090658467876) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 7527082324569524437036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 698136016963354636) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517546404981246148614) (lf 702645109250031640) (lf 7231862344203410636812) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 10469310492) (lf 1071957873766629432) (lf 106115288719541)) (node (lf 1098999269653250196) (lf 139649654702126) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936101522781667380) (lf 1130504671472320532) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2080612377) (lf 13087146014) (lf 828740402667782158) (lf 2080612377)) (node (lf 12953575607) (lf 810742494416699422) (lf 1108015258624950360) (lf 12953575607)) (node (lf 6241755165) (lf 963875879145553984) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 1130504672680280102) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1138821) (lf 70926889525313) (lf 1130511270958104632) (lf 1138821)) (node (lf 1368227) (lf 139648916504616) (lf 9445669792535699652622) (lf 1368227)) (node (lf 680003) (lf 1135006070465789982) (lf 680003) (lf 680003)) (node (lf 8523604047) (lf 112163608428616) (lf 8523604047) (lf 8523604047))) (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 1099005862830047336) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 139648916504654) (lf 8560181045397803286550) (lf 130304812884133)) (node (lf 114912455598217) (lf 100060793061416) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 1144037459111051360) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 3228003) (lf 8781478916191355863048) (lf 12013707411)) (node (lf 31339772698647) (lf 8264925054926368129048) (lf 7674674288259443916838) (lf 31339772698647)) (node (lf 5436448841) (lf 954857684640317484) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930401964) (lf 1130534357749841932) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5972893719) (lf 878307490923020316) (lf 8707754992490189996044) (lf 5972893719)) (node (lf 2056381) (lf 7822239228152575868956) (lf 8560226106682844512324) (lf 2056381)) (node (lf 1108007568553951382) (lf 8265096207105371308084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086116386390070) (lf 1130494776001740822) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 1130517868833275972) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1135006070465912884) (lf 675621313871790100) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 13422362654) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095056) (lf 139651399532616) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476787339) (lf 3195205) (lf 1108016360619688046) (lf 11476787339)) (node (lf 12819226767) (lf 1144031961552699459) (lf 7231871364596804927524) (lf 12819226767)) (node (lf 59928551710789) (lf 1135017065582231592) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 698140414741495816) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 3482023) (lf 8707800026287440527368) (lf 117108257235091)) (node (lf 135802102669479) (lf 8265096191712208519192) (lf 1044926379995103270) (lf 135802102669479)) (node (lf 14295916691) (lf 819750794927980590) (lf 14295916691) (lf 14295916691)) (node (lf 139654017630382) (lf 1130511268139532302) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 101715094462601) (lf 1134996726765027356) (lf 9445795892225754628108) (lf 101715094462601)) (node (lf 8389140541) (lf 8265060165114212745244) (lf 1062958370959065158) (lf 8389140541)) (node (lf 761939) (lf 900819988549009462) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 1130537656955863062) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 1044943975603830854) (lf 13221798021)) (node (lf 57727112241161) (lf 13087801408) (lf 8560172037099036901396) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 1008922871206674462) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 139651667968076) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3457357) (lf 666607517547266056) (lf 112710479093893)) (node (lf 12282388627) (lf 17046683715) (lf 9445561718239270469668) (lf 12282388627)) (node (lf 130305886871693) (lf 1135023662652096552) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542600) (lf 1044920334828765192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 9076870015751124008968) (lf 7822230220957683957892)) (node (lf 31339772813353) (lf 1008892084880654364) (lf 891813887195267128) (lf 31339772813353)) (node (lf 102762974726246480931749908) (lf 11677581358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 1098963530759962638) (lf 7986913395) (lf 7986913395))) (node (node (lf 4093878293) (lf 112155286855710) (lf 8560027918612425900046) (lf 4093878293)) (node (lf 16980091037) (lf 9371954881531346681884) (lf 8707908152260916215888) (lf 16980091037)) (node (lf 1728667) (lf 9298167919530025418806) (lf 1728667) (lf 1728667)) (node (lf 141304224719037) (lf 90170356072484) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 1130534362313244752) (lf 13355786375)) (node (lf 59926403915789) (lf 112157702848579) (lf 9076870022348193775636) (lf 59926403915789)) (node (lf 44535120437257) (lf 954857684640038952) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 9371909876321398472788) (lf 7852630117) (lf 7852630117))) (node (node (lf 11678113930) (lf 3211609) (lf 8707601867903835865096) (lf 11678113930)) (node (lf 134702322573461) (lf 83570400149528) (lf 9076734923155465437220) (lf 134702322573461)) (node (lf 44535523106831) (lf 9297969755648862617644) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 738675560435449868) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615582834823) (lf 783715955561054232) (lf 8781388846397831544844) (lf 100615582834823)) (node (lf 105565532897460) (lf 8264916049926136627228) (lf 8781695115361749106744) (lf 105565532897460)) (node (lf 65426915254343) (lf 8264961099116549947444) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 1130517865612050452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 253977) (lf 138549404860446) (lf 882783598196326414) (lf 253977)) (node (lf 17114325175) (lf 94565516541982) (lf 9003074085033454960744) (lf 17114325175)) (node (lf 16980386013) (lf 1135012667535769664) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 1130512369261789222) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138823) (lf 141304358772929) (lf 1044936279022436408) (lf 1138823)) (node (lf 29140078370853) (lf 11543273516) (lf 1107963581578280974) (lf 29140078370853)) (node (lf 1728707) (lf 100063074762782) (lf 1728707) (lf 1728707)) (node (lf 17114603743) (lf 13422411848) (lf 17114603743) (lf 17114603743))) (node (node (lf 900803497552822404) (lf 3211577) (lf 1153059508886437992) (lf 900803497552822404)) (node (lf 61026049777679) (lf 963886881576763476) (lf 8781587010278994346006) (lf 61026049777679)) (node (lf 936859236700815496) (lf 12214255656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274567) (lf 16912449648) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161436819) (lf 3260777) (lf 7674728314962298044424) (lf 14161436819)) (node (lf 65424633258023) (lf 8264952076524132401176) (lf 8781478932684030279718) (lf 65424633258023)) (node (lf 6510223433) (lf 954857686519414828) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574799) (lf 1130538755796418572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1677893641) (lf 85767142006812) (lf 8707800028486463782924) (lf 1677893641)) (node (lf 2056383) (lf 7527136358968959959068) (lf 1098986069003272260) (lf 2056383)) (node (lf 53332287348821) (lf 117659824472116) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421719) (lf 891797948437413910) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1130531062973005892) (lf 2483200005)) (node (lf 100617059360903) (lf 1144014369366499382) (lf 738671708655091732) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 963882476215304222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589652176) (lf 1144026463994495052) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1155085) (lf 3342661) (lf 1153059509691744372) (lf 1155085)) (node (lf 131403384938639) (lf 1144037461594194016) (lf 8560036937906308562980) (lf 131403384938639)) (node (lf 59928820162573) (lf 1008918473160097832) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 747682759421771784) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657349) (lf 3309941) (lf 1098953083654438920) (lf 86321931657349)) (node (lf 135801968418967) (lf 123155503644696) (lf 9003056034351061729318) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 105564793733166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 936826796073680910) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165338640532) (lf 1144000075715338268) (lf 8781316789903305113614) (lf 101165338640532)) (node (lf 4094009373) (lf 9371864809538799108124) (lf 8707908146763358076998) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 7822338321638029361206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 747687708499165220) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 1071965573368102982) (lf 1543577607)) (node (lf 57728185999369) (lf 918844280247222339) (lf 8707754996888236507156) (lf 57728185999369)) (node (lf 44535120453701) (lf 15033171998) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 14362001486) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 3457359) (lf 675614716802023432) (lf 918828891447050372)) (node (lf 31339638464533) (lf 702645106767003672) (lf 9076680879959936892964) (lf 31339638464533)) (node (lf 130306155323533) (lf 1135030259721961512) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638249672) (lf 1071941932593037320) (lf 15638249672) (lf 15638249672))) (node (node (lf 47830836387863) (lf 3359103) (lf 8707502790911056789516) (lf 47830836387863)) (node (lf 31339772715033) (lf 774704900767809564) (lf 9002902921859335503928) (lf 31339772715033)) (node (lf 134705007206597) (lf 963865985285799982) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 1153006726288506894) (lf 16577880275) (lf 16577880275))) (node (node (lf 846763051944411276) (lf 13086867486) (lf 9445471634152094990350) (lf 846763051944411276)) (node (lf 4362592287) (lf 138548935098396) (lf 8781713142954398154832) (lf 4362592287)) (node (lf 1810525) (lf 138550679928886) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 1062939682415673380) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 127553751547992) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 1135019264605519939) (lf 738672808166719510) (lf 11068532865973856059404)) (node (lf 57730333810761) (lf 1135001672419213352) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 14227996756) (lf 7852564517) (lf 7852564517))) (node (node (lf 122893) (lf 3359067) (lf 7231871349203642138632) (lf 122893)) (node (lf 134702591025317) (lf 900803493189976088) (lf 1107975676206186532) (lf 134702591025317)) (node (lf 100948774286038799349235726) (lf 9297978762848117375020) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 828747552983023628) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963853893275631750) (lf 918817891968114712) (lf 8781397853597086302220) (lf 963853893275631750)) (node (lf 516157) (lf 9371720694350722990108) (lf 9076861034940148318264) (lf 516157)) (node (lf 65426780905495) (lf 8265006135112823734324) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 1062934734143586324) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 794655) (lf 139646432993310) (lf 7674737325460087685134) (lf 794655)) (node (lf 11806492703664705601592) (lf 95662746484766) (lf 9445840978799563292776) (lf 11806492703664705601592)) (node (lf 14832803997) (lf 9371900858127027437632) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106302) (lf 137999850078246) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155653) (lf 70927023841393) (lf 1071947981182058534) (lf 155653)) (node (lf 794649) (lf 112163272884264) (lf 9076689875064563744782) (lf 794649)) (node (lf 141300197728441) (lf 1135002771930857502) (lf 9445840980998586548332) (lf 141300197728441)) (node (lf 6510338135) (lf 9371954901322555981888) (lf 6510338135) (lf 6510338135))) (node (node (lf 2751537159) (lf 3457325) (lf 138004682096728) (lf 2751537159)) (node (lf 130303739125925) (lf 117653516173379) (lf 828744800714293270) (lf 130303739125925)) (node (lf 114912455614661) (lf 819754091852234792) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 123159664394326) (lf 15638241445) (lf 15638241445))) (node (node (lf 106505) (lf 3318163) (lf 9002758780282980319240) (lf 106505)) (node (lf 6936804533563976614036) (lf 1134990677302902808) (lf 9445777891021384646692) (lf 6936804533563976614036)) (node (lf 62127843434573) (lf 918828887218683948) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 1130517865075179532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1253401) (lf 1143997876692082712) (lf 8781478918390379118604) (lf 1253401)) (node (lf 516139) (lf 9371729701549977747484) (lf 7674737355146901635140) (lf 516139)) (node (lf 118211661586583) (lf 8265060178308352278580) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 1130537656821645332) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335435) (lf 1157564759124213952) (lf 1130534360702631992) (lf 1335435)) (node (lf 810742502000967812) (lf 11677491246) (lf 8781713106670514438158) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 954868679756480542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288977) (lf 116561655005256) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3506491) (lf 1108015258624950299) (lf 1138699)) (node (lf 11142328850567594819598) (lf 117655261069379) (lf 1071939182068957206) (lf 11142328850567594819598)) (node (lf 1663051) (lf 12885426216) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 16845045787) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801122309) (lf 3260781) (lf 891787498916200456) (lf 46732801122309)) (node (lf 101717107957927) (lf 7822320290746845429784) (lf 7674737338654227218470) (lf 101717107957927)) (node (lf 14027423944) (lf 123156845821996) (lf 14027423944) (lf 14027423944)) (node (lf 110620845065368920025317422) (lf 738675560569667598) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48932092846101) (lf 1008895937198424092) (lf 8707908114877520871436) (lf 48932092846101)) (node (lf 2056363) (lf 105563585773596) (lf 9076861041537218084932) (lf 2056363)) (node (lf 53332287332425) (lf 1135006070466281524) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805189939383) (lf 1044920335768289302) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 1130537660042870852) (lf 11074084997)) (node (lf 1035927981061849222) (lf 107215269249088) (lf 8560036929110215540756) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 117653516173342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843843) (lf 9371900864724097204300) (lf 843843) (lf 843843))) (node (node (lf 5167620109) (lf 3293511) (lf 6051171642093026263048) (lf 5167620109)) (node (lf 1573038) (lf 138546787516483) (lf 7305739405685070168100) (lf 1573038)) (node (lf 100344827885064449117683724) (lf 7516831784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129453998121) (lf 1130511267736879112) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136316053) (lf 3342711) (lf 9003056017858387312648) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 139648178307096) (lf 9445804913718660546598) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 918829986730311726) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 1130531059349127182) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 237595) (lf 98960543219742) (lf 9076473702282449567758) (lf 237595)) (node (lf 12953559197) (lf 1144000075715428380) (lf 9076861042636729712710) (lf 12953559197)) (node (lf 1810587) (lf 8265096208204882935862) (lf 1810587) (lf 1810587)) (node (lf 68727329366077) (lf 1130511269615927332) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 1153059506604736582) (lf 4764852231)) (node (lf 11611234443) (lf 1135017065582231619) (lf 9445669795834234535956) (lf 11611234443)) (node (lf 57729796874311) (lf 139646433361950) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 1144037459110920270) (lf 1990819) (lf 1990819))) (node (node (lf 5301854223) (lf 3424597) (lf 6125057697579801018376) (lf 5301854223)) (node (lf 93091568025198314593337364) (lf 774702701744472088) (lf 9002902910864219226148) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 17046683688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1130538755527983112) (lf 15906726091) (lf 15906726091))) (node (node (lf 84022336846697872777953286) (lf 3506559) (lf 675616915825278988) (lf 84022336846697872777953286)) (node (lf 11511025036863824265240) (lf 963856087935942684) (lf 8781587028970692018232) (lf 11511025036863824265240)) (node (lf 1098999269653364884) (lf 9371954891426951331886) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 1130493676355878932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080563215) (lf 123158389325854) (lf 9445480641351349747726) (lf 2080563215)) (node (lf 4228243487) (lf 5234819102) (lf 1071984262045827160) (lf 4228243487)) (node (lf 8389369941) (lf 112163071557696) (lf 8389369941) (lf 8389369941)) (node (lf 70927023792239) (lf 1107975678689460260) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 548871) (lf 70927023743041) (lf 1107976778201088038) (lf 548871)) (node (lf 352291) (lf 7516741672) (lf 8781587005880947834894) (lf 352291)) (node (lf 565315) (lf 1008905279020367902) (lf 565315) (lf 565315)) (node (lf 6376054863) (lf 139650862661696) (lf 6376054863) (lf 6376054863))) (node (node (lf 2751668233) (lf 3506479) (lf 1062977065811017832) (lf 2751668233)) (node (lf 12684992653) (lf 1597518) (lf 7305793441184017317910) (lf 12684992653)) (node (lf 114912455614601) (lf 12080021544) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 139652339056726) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080049508360) (lf 3514795) (lf 828737104132898824) (lf 1225023080049508360)) (node (lf 9002857884217955877012) (lf 94568200896536) (lf 9445831934216913190948) (lf 9002857884217955877012)) (node (lf 6510223439) (lf 112161729380396) (lf 6510223439) (lf 6510223439)) (node (lf 1135037413930598604) (lf 1130531059214909452) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 8707745985290935238668) (lf 48929945346069)) (node (lf 1548467) (lf 98966515908636) (lf 9002902928456405270596) (lf 1548467)) (node (lf 135804116066455) (lf 954862082686828596) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 738675561106538518) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 872488965) (lf 3187075) (lf 891820488761327684) (lf 872488965)) (node (lf 8412526040113556504708) (lf 98963563241524) (lf 9003083042754686468110) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 1144019866924613662) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 123158724870216) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9597722763) (lf 3522881) (lf 1153059509154873452) (lf 9597722763)) (node (lf 12819226791) (lf 1135024762163740739) (lf 9076843001849941131286) (lf 12819226791)) (node (lf 15772246155) (lf 1008916274136809512) (lf 15772246155) (lf 15772246155)) (node (lf 15638257863) (lf 1130481580922486792) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237060) (lf 3375473) (lf 9445624753240890982408) (lf 83418980840616371656237060)) (node (lf 105015777091735) (lf 83570400542744) (lf 9002902911963730853926) (lf 105015777091735)) (node (lf 5839167571) (lf 139649520484396) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 828747553117241358) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48932092846089) (lf 10940022812) (lf 8781713105571002810380) (lf 48932092846089)) (node (lf 4362575925) (lf 9298059818845317169180) (lf 8781587036667273412678) (lf 4362575925)) (node (lf 12691792317210438467608) (lf 105565330604086) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1112522164304265398) (lf 1071941933532561430) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 1130517868967493702) (lf 13221601413)) (node (lf 57727112241189) (lf 105560633008192) (lf 8560117993903508357140) (lf 57727112241189)) (node (lf 118210990497927) (lf 138546787237918) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 9298167931624653324364) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3375437) (lf 8781289765007005958152) (lf 112710479093899)) (node (lf 12282405043) (lf 16912769148) (lf 8707691955289546227748) (lf 12282405043)) (node (lf 114912724082829) (lf 1008922871206674472) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282128667113555558440) (lf 1130517864806744072) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 9003074032256896827400) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 918820090991067164) (lf 8560172056890246201400) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 963865983540903982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161132323209296) (lf 1071941932995690510) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1269899) (lf 105557613084702) (lf 7305649321597894688782) (lf 1269899)) (node (lf 16980091061) (lf 1008892085954936860) (lf 1071971067906162768) (lf 16980091061)) (node (lf 1826971) (lf 117659958689846) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672121417788) (lf 936838892849070116) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 1130531063778312272) (lf 9597689991)) (node (lf 15771984011) (lf 954875276826345539) (lf 9003056024455457079316) (lf 15771984011)) (node (lf 57729259986953) (lf 810742494416699432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 17046683726) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667109314694) (lf 3424599) (lf 7674584199774221926408) (lf 95667109314694)) (node (lf 101716973740181) (lf 918817891967811608) (lf 8707800041680603316260) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 8264952087519248678956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 1130481581190922252) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546408279848181766) (lf 89620398456856) (lf 7674584201973245181964) (lf 84023517546408279848181766)) (node (lf 101717107974297) (lf 1144000075715117084) (lf 1098979471933505592) (lf 101717107974297)) (node (lf 1761367) (lf 9372080992216517935150) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 882790749048438804) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 253981) (lf 1335326) (lf 8560117990604973473806) (lf 253981)) (node (lf 12953575599) (lf 918828887084204062) (lf 1153051255569743960) (lf 12953575599)) (node (lf 8389369885) (lf 1008911876090347584) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 882796796832153638) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 1130512370469748792) (lf 1204357)) (node (lf 1400995) (lf 918841537910636588) (lf 1044913185855569934) (lf 1400995)) (node (lf 1614019) (lf 100060793061406) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 9298077857433082495048) (lf 6375989279) (lf 6375989279))) (node (node (lf 110511187370119) (lf 3424565) (lf 1130537662458789992) (lf 110511187370119)) (node (lf 130303739076749) (lf 139646433083459) (lf 9002902903167637831702) (lf 130303739076749)) (node (lf 128106595131529) (lf 954863182198259752) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 138553498501216) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3178857) (lf 9002839845076273135624) (lf 14161191059)) (node (lf 65424767508519) (lf 783709905562746904) (lf 828753596807315494) (lf 65424767508519)) (node (lf 62128917192781) (lf 1008900880974069804) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 1098963530625744908) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301641) (lf 900805692213452828) (lf 9076689873965052117004) (lf 31337759301641)) (node (lf 1564851) (lf 7896026204447548293148) (lf 8707800059272789360708) (lf 1564851)) (node (lf 1108003719927611542) (lf 954862084565925940) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798732086116386258998) (lf 1130504671606538262) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 107762542116932) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 900819991971561526) (lf 7231862348601457147924) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 1135017065582231582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140752589668572) (lf 1008918473160114252) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624270987) (lf 3227973) (lf 1130538762373087342) (lf 13624270987)) (node (lf 16040452239) (lf 15033720928) (lf 7305658340891777351716) (lf 16040452239)) (node (lf 59928551710733) (lf 1144024264971190312) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 1130485978969063432) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 3178869) (lf 1044909887320686600) (lf 99516339626131)) (node (lf 135802102669463) (lf 116558433779736) (lf 1062940778773020710) (lf 135802102669463)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 1144045712696983726) (lf 891797947900542990) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094446217) (lf 1134992876326379548) (lf 9445804899425009385484) (lf 101715094446217)) (node (lf 4094074925) (lf 918820093407363100) (lf 1071965570348023878) (lf 4094074925)) (node (lf 761931) (lf 109963377180726) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1107970730551590934) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 1130531063107223622) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 1135012667535679552) (lf 9076680871163843870740) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 14227767326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 9372081008709192351820) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3490125) (lf 8707529810309797806088) (lf 112711552966797)) (node (lf 16308953267) (lf 17047249022) (lf 7305793448880598712356) (lf 16308953267)) (node (lf 130306155323589) (lf 14362001448) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 1130531058946473992) (lf 15638249700) (lf 15638249700))) (node (node (lf 7822230220957885309060) (lf 3473789) (lf 9445804897225986129928) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 85769423405084) (lf 8560181064089500958776) (lf 31339772813337)) (node (lf 102762974726248130400518164) (lf 1135002771931119662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 1130537656418992142) (lf 16577896691) (lf 16577896691))) (node (node (lf 6241361941) (lf 112163272884254) (lf 8781388847497343172622) (lf 6241361941)) (node (lf 1564735) (lf 10469900316) (lf 8781695128555888640080) (lf 1564735)) (node (lf 2056395) (lf 9371954895824997842998) (lf 2056395) (lf 2056395)) (node (lf 141304224653501) (lf 137999715860516) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 1130537660848177232) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 112163273179212) (lf 9445840932620074926100) (lf 11068316684945203691532)) (node (lf 57730333745221) (lf 1008900880973791272) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 1008922872280514644) (lf 7315693637) (lf 7315693637))) (node (node (lf 11678113926) (lf 3277145) (lf 9002749773083725561864) (lf 11678113926)) (node (lf 103916265447589) (lf 10200793112) (lf 9445669804630327558180) (lf 103916265447589)) (node (lf 61028331806735) (lf 8264961094718503436332) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 1130493675819008012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118207768879239) (lf 810731500307120152) (lf 7305658327697637818380) (lf 118207768879239)) (node (lf 101717040857240) (lf 774704905331245084) (lf 9003056044246666379320) (lf 101717040857240)) (node (lf 48934106488855) (lf 819754095744565300) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 137998642118676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 4362330137) (lf 138546787147806) (lf 8560172033800502018062) (lf 4362330137)) (node (lf 17114325167) (lf 11543085086) (lf 9076861061328427384936) (lf 17114325167)) (node (lf 15101304989) (lf 1144019866924728384) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953183) (lf 936839992360697894) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 1204359) (lf 141304224555201) (lf 1130531062167699512) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1144021519279570988) (lf 8707908115977032499214) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 12214255646) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1135017065582280776) (lf 17114587351) (lf 17114587351))) (node (node (lf 109960357789828) (lf 3277113) (lf 1071986464089030764) (lf 109960357789828)) (node (lf 11142112669538808283150) (lf 14228414548) (lf 9076734915458884042774) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 1135007169977434152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 17046683760) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 882780299661443080) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 98966247473176) (lf 9002839861568947552294) (lf 34638307581975)) (node (lf 7583965257) (lf 116559775957036) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 1153059502712422412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410069) (lf 107212853329948) (lf 1044912086343942156) (lf 3825410069)) (node (lf 1466539) (lf 864776895597117468) (lf 1107993268392230980) (lf 1466539)) (node (lf 48934106603593) (lf 1008905280094470196) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421687) (lf 1130512368188047382) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 1062957274601717828) (lf 4630683653)) (node (lf 127005875364007) (lf 900825483422752832) (lf 8560027921910960783380) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 1008918473160097822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 8265096220299510841420) (lf 843877) (lf 843877))) (node (node (lf 3020005387) (lf 3162439) (lf 1153059509825962102) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 917539) (lf 8707610890496253411364) (lf 8781505959233624260750)) (node (lf 59929625468997) (lf 112157702848552) (lf 59929625468997) (lf 59929625468997)) (node (lf 9076870068535266164902) (lf 1130494775062216712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339658901) (lf 3162487) (lf 1107960283043397640) (lf 99516339658901)) (node (lf 105015642742935) (lf 9298167903037351002136) (lf 9445777892120896274470) (lf 105015642742935)) (node (lf 1744981) (lf 9371810776238875213870) (lf 1744981) (lf 1744981)) (node (lf 70926084202601) (lf 1130517865209397262) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 828746454143238280) (lf 1144021518205829148) (lf 6051207674188580175886) (lf 828746454143238280)) (node (lf 8389107757) (lf 963856087936253980) (lf 8781695123058330501190) (lf 8389107757)) (node (lf 1827037) (lf 8265060179407863906358) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 1130494776941264932) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 1130534361642156102) (lf 2617319431)) (node (lf 1400875) (lf 963880282359513160) (lf 8781541973183208931348) (lf 1400875)) (node (lf 48933166964805) (lf 1135030259721961502) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 1144031961552699470) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707914) (lf 3490127) (lf 8559964864919107715080) (lf 918828892453707914)) (node (lf 64325255864357) (lf 702645107438092312) (lf 7674737337554715590692) (lf 64325255864357)) (node (lf 130306960629957) (lf 917544) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638233288) (lf 1130534357481406472) (lf 15638233288) (lf 15638233288))) (node (node (lf 47832447000599) (lf 3383707) (lf 8781289767206029213708) (lf 47832447000599)) (node (lf 35737953542185) (lf 810733698323644444) (lf 9076689898154307928120) (lf 35737953542185)) (node (lf 121510330671253) (lf 9371909855430677545006) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 1153059502846640142) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 117653515821086) (lf 6789149494732342476814) (lf 990878240020267148)) (node (lf 8523358271) (lf 139648446742556) (lf 9003074071839315427408) (lf 8523358271)) (node (lf 6510321749) (lf 139650191573046) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 1130533259848810532) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 138004279394392) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 1135019269370642508) (lf 8560027923010472411158) (lf 11068532865973856010252)) (node (lf 48933703852041) (lf 900815587817930792) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 1135023662652325972) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435940877) (lf 3391835) (lf 7674593206973476683784) (lf 5435940877)) (node (lf 134702591025301) (lf 954846689523728408) (lf 8707908128071660404772) (lf 134702591025301)) (node (lf 100949364644900102929465358) (lf 8265006130714777223212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630988) (lf 1130504670935449612) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963870386017198226) (lf 107212584894488) (lf 7231952416195958210572) (lf 963870386017198226)) (node (lf 499755) (lf 783712102304301084) (lf 9445795916415010439224) (lf 499755)) (node (lf 103367511432038939215151174) (lf 105565196386356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980628) (lf 1130533258775068692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 237593) (lf 139651063988254) (lf 891790797451083790) (lf 237593)) (node (lf 12953575609) (lf 963865983540641822) (lf 9076870070726705397868) (lf 12953575609)) (node (lf 16980353229) (lf 117660629778496) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 1044926383417786406) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 286725) (lf 70927023841377) (lf 1130534359494672422) (lf 286725)) (node (lf 794689) (lf 13086867496) (lf 936826793724870670) (lf 794689)) (node (lf 17248559293) (lf 1144009971319816222) (lf 17248559293) (lf 17248559293)) (node (lf 6510338127) (lf 12885819456) (lf 6510338127) (lf 6510338127))) (node (node (lf 2751537157) (lf 3359023) (lf 138005084799064) (lf 2751537157)) (node (lf 12684992677) (lf 7516831811) (lf 8560117995003019984918) (lf 12684992677)) (node (lf 128106595147973) (lf 900818886352863272) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 14362214486) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435924489) (lf 3375457) (lf 9445480638052814864392) (lf 5435924489)) (node (lf 9002857885867424759972) (lf 1143997876691861528) (lf 9003074047650059616292) (lf 9002857885867424759972)) (node (lf 5436465229) (lf 7822338316140471222316) (lf 5436465229) (lf 5436465229)) (node (lf 130307900154029) (lf 85221547114508) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910037) (lf 85766403506204) (lf 7305793435686459179020) (lf 1677910037)) (node (lf 417835) (lf 7822230220953321111580) (lf 891820484265033796) (lf 417835)) (node (lf 135804116164759) (lf 918833287546896436) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041811574325428) (lf 1107970730417373204) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1597579) (lf 141304291655872) (lf 1130537659237564472) (lf 1597579)) (node (lf 1026919682631049378) (lf 1144009973803499566) (lf 9003074035555431710734) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 1008911876090232862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8657838169) (lf 9298113886230101524552) (lf 8657838169) (lf 8657838169))) (node (node (lf 1006739467) (lf 3522875) (lf 1108015261108060268) (lf 1006739467)) (node (lf 11745452199) (lf 117660831318102) (lf 1107967979624792086) (lf 11745452199)) (node (lf 5302231115) (lf 918844280247222312) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 698134917183275016) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980732527781374738436) (lf 3162479) (lf 8560181037701221892104) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 109961363914776) (lf 891803991590617126) (lf 101717107957911)) (node (lf 15034097868) (lf 9298167914032467279916) (lf 15034097868) (lf 15034097868)) (node (lf 140203773485231) (lf 1130493675953225742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410057) (lf 89620667564060) (lf 8781695091172493295628) (lf 3825410057)) (node (lf 2056347) (lf 7527172387765978988572) (lf 9076870048736472842308) (lf 2056347)) (node (lf 103971162662587912732344344) (lf 138550545711156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1144050111280365782) (lf 1130531059885998102) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 1107993270875504708) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 954868679756505152) (lf 7231952420594004721684) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 123151745400862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 117661435084876) (lf 942147) (lf 942147))) (node (node (lf 5167751181) (lf 3342663) (lf 6789041405042750504968) (lf 5167751181)) (node (lf 1573036) (lf 138551552344176) (lf 7674674287159932289060) (lf 1573036)) (node (lf 100344827939109294114947084) (lf 639016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 891797947497889800) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626117) (lf 3449251) (lf 9076842994153359736840) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 85764591566876) (lf 7305793459875714990136) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 8265060175009817395246) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084186193) (lf 1062934733740933134) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 253979) (lf 100066497314846) (lf 6125057700878335901710) (lf 253979)) (node (lf 16980123837) (lf 8265096193911231774748) (lf 9445795924111591833670) (lf 16980123837)) (node (lf 1827027) (lf 116560447045686) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672658419804) (lf 891802896575283236) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 114359611883600) (lf 2617434119)) (node (lf 15772000427) (lf 1144024264971190339) (lf 1062930883168370708) (lf 15772000427)) (node (lf 44535120453641) (lf 16912449566) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 917582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301985295) (lf 3473749) (lf 6789140484234552836104) (lf 5301985295)) (node (lf 93091568025196665124454420) (lf 783709901133430808) (lf 9076689887159191650340) (lf 93091568025196665124454420)) (node (lf 8117504253868195217548) (lf 8264925065921484406828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 1153006725885853704) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 8707538819708075819020) (lf 84023517438318590189256710)) (node (lf 11511056563710617518104) (lf 1008892084880736284) (lf 9445669815625443835960) (lf 11511056563710617518104)) (node (lf 1098995421161226388) (lf 11677859886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 747682760227078164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696838159) (lf 10939662366) (lf 7305739393590442262542) (lf 34636696838159)) (node (lf 8523341871) (lf 123151745089566) (lf 1099005860212703320) (lf 8523341871)) (node (lf 6241820701) (lf 9371864829330008408128) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227999) (lf 1153059504323035172) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023611969) (lf 1130538757541249062) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1335336) (lf 9002947934765865107470) (lf 417827)) (node (lf 581699) (lf 98963563118622) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 7822338331533634011208) (lf 8523604055) (lf 8523604055))) (node (node (lf 4899151881) (lf 3522863) (lf 1130533264412213352) (lf 4899151881)) (node (lf 15906218125) (lf 138546787237955) (lf 7674737329858134196246) (lf 15906218125)) (node (lf 128106595147913) (lf 900819985864507432) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 15033303136) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3162467) (lf 8560117987306438590472) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9297933715856727310360) (lf 7231952430489609371686) (lf 9002857885867424645268)) (node (lf 7583965263) (lf 9298077842039919706156) (lf 7583965263) (lf 7583965263)) (node (lf 1135037413930598572) (lf 1062934733606715404) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1677910025) (lf 819740898585133084) (lf 891789697939456012) (lf 1677910025)) (node (lf 1548459) (lf 7379517370382741323804) (lf 9076689904751377694788) (lf 1548459)) (node (lf 1108007568553951430) (lf 1008905279020580916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 1130493676490096662) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 1130512371275055172) (lf 1409359877)) (node (lf 1368103) (lf 12080930868) (lf 9076870019049658892302) (lf 1368103)) (node (lf 112713432342661) (lf 109956397858846) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 13422690376) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 3547567) (lf 1099009161364930670) (lf 11476770955)) (node (lf 11745419407) (lf 1135024766928781398) (lf 9076861016248450646038) (lf 11745419407)) (node (lf 1053954476615417994) (lf 109958679560232) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 698139315229851656) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657363) (lf 3408241) (lf 936823495189987336) (lf 86321931657363)) (node (lf 135802505339063) (lf 10201186328) (lf 8560226090190170095654) (lf 135802505339063)) (node (lf 14430150867) (lf 8264952088618760306734) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 1130504671069667342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84122774184073) (lf 10469531676) (lf 9003074034455920082956) (lf 84122774184073)) (node (lf 4362575917) (lf 918820091125661724) (lf 9076734941847163109446) (lf 4362575917)) (node (lf 12691792317210304249880) (lf 7822320307239519846454) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1144050110474928310) (lf 1130534358420930582) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 108862053744710) (lf 11074183301)) (node (lf 31338833174537) (lf 12886237248) (lf 8707691946493453205524) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 139646433083422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 13691125836) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3391821) (lf 5534689829625983565832) (lf 112711552835723)) (node (lf 12148170899) (lf 16912449603) (lf 8781478931584518651940) (lf 12148170899)) (node (lf 130305886871749) (lf 116555749425192) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960348811304) (lf 85221278679048) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 9076861008551869251592) (lf 7822230220957885309074)) (node (lf 1515577) (lf 85767141703708) (lf 9002893914660080746552) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1008901980485697582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577380161132188991568) (lf 1071934784895041550) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1286173) (lf 107215269134366) (lf 7674584203072756809742) (lf 1286173)) (node (lf 12684992669) (lf 123155772080156) (lf 1107999865461997648) (lf 12684992669)) (node (lf 1728715) (lf 9371909859828724056118) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 936838890701586468) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 1062963871671484496) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 963882476215304259) (lf 9076843000750429503508) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 900814488306286632) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 1144052852273938510) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597698182) (lf 3473751) (lf 738665111585325064) (lf 9597698182)) (node (lf 99517816152213) (lf 83568118448152) (lf 8781587017975575740452) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 810742498443296812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 698139315498287116) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834835) (lf 83567380250648) (lf 738667310608580620) (lf 100615582834835)) (node (lf 106115288719513) (lf 6641602571436743295004) (lf 1107986671322464312) (lf 106115288719513)) (node (lf 48934106587159) (lf 7379517383576880857140) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936101521842143284) (lf 1130511268542185492) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 4362330141) (lf 548894) (lf 8781478919489890746382) (lf 4362330141)) (node (lf 17114341567) (lf 963864884028997662) (lf 1108016358136594520) (lf 17114341567)) (node (lf 15101305045) (lf 105560633098304) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186097745982) (lf 1130511269750145062) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1130517868027969592) (lf 1335429)) (node (lf 1466531) (lf 963864884028997667) (lf 1062927584633487374) (lf 1466531)) (node (lf 1630403) (lf 963870381587218462) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 963880277192065096) (lf 8523603999) (lf 8523603999))) (node (node (lf 110511187370117) (lf 3424567) (lf 1108013062084804712) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 139651063988302) (lf 936831191771381782) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 963870381587218472) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 139653010145376) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3211625) (lf 9445561702846107680776) (lf 12013723795)) (node (lf 65424767508503) (lf 95667712540696) (lf 8560118003799113007142) (lf 65424767508503)) (node (lf 6510223437) (lf 11543363628) (lf 6510223437) (lf 6510223437)) (node (lf 1135037413527748780) (lf 1130537656284774412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 48929945346057) (lf 918820090991370268) (lf 9445624755439914237964) (lf 48929945346057)) (node (lf 1564843) (lf 8264961085922410414108) (lf 1044942872669519940) (lf 1564843)) (node (lf 1108007568553853078) (lf 116560312827956) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13798700558169410289718) (lf 882790749182656534) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 138001863344196) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 12214362166) (lf 7305649324896429572116) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 112155421147166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942032) (lf 112157702864972) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624500363) (lf 3260741) (lf 1153059509289091182) (lf 13624500363)) (node (lf 96218744414351) (lf 15033172035) (lf 7674593222366639472676) (lf 96218744414351)) (node (lf 59928820162629) (lf 112155421147176) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 738675560167014408) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670547) (lf 3195253) (lf 1062924286098604040) (lf 117108525670547)) (node (lf 100617327796375) (lf 117657945423896) (lf 8707908129171172032550) (lf 100617327796375)) (node (lf 14430134419) (lf 8264961095818015064110) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 1130512367651176462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 1135014318951071772) (lf 9445840928222028414988) (lf 828746454143238280)) (node (lf 4094074909) (lf 112160655638556) (lf 1098987168514900038) (lf 4094074909)) (node (lf 778315) (lf 9298059833138968330294) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 1130538756467507222) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1062958374113345606) (lf 1105927)) (node (lf 57728185999397) (lf 1135014321366990912) (lf 891794095985967124) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 14362001438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 14227767374) (lf 1990887) (lf 1990887))) (node (node (lf 774704907278172292) (lf 3359055) (lf 9002677715489687502856) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 1144052852273938499) (lf 7674728330355460833316) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 123152819290152) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 1062934733338279944) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 3506557) (lf 6051171644292049518604) (lf 1237015)) (node (lf 35737953558569) (lf 10469228572) (lf 8707755016679445807160) (lf 35737953558569)) (node (lf 134704470319301) (lf 1144009971320078382) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 1107970730014720014) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 10939383838) (lf 9002749776382260445198) (lf 103914386137229)) (node (lf 4362592311) (lf 1134992876326748188) (lf 9003056057440805912656) (lf 4362592311)) (node (lf 1663131) (lf 12214730806) (lf 1663131) (lf 1663131)) (node (lf 139104664527037) (lf 1044925283906158628) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 1130538760359821392) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 13690830915) (lf 7305649325995941199894) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 94565516541992) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 123159530176596) (lf 7315693605) (lf 7315693605))) (node (node (lf 95667109314694) (lf 3293529) (lf 9445471630853560107016) (lf 95667109314694)) (node (lf 103916265447573) (lf 1134990677302820888) (lf 1044925280483475492) (lf 103916265447573)) (node (lf 61028197523471) (lf 819749697698054188) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 747682759690207244) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782161559) (lf 819738699561877528) (lf 8560036924712169029644) (lf 118209782161559)) (node (lf 105565532897432) (lf 94568469331996) (lf 9445777902016500924472) (lf 105565532897432)) (node (lf 65426915254295) (lf 100067638165556) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 1044920335634071572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6509813785) (lf 138551552344094) (lf 8781532962685419290638) (lf 6509813785)) (node (lf 1581121) (lf 1135001672419213342) (lf 9076870068527682142312) (lf 1581121)) (node (lf 14832804045) (lf 8265096213702441074752) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388959) (lf 1130517866820010022) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1335431) (lf 141304291885280) (lf 1062950677531951160) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 95668451000366) (lf 8781695092272004923406) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 1135007169977434142) (lf 46734412161093) (lf 46734412161093)) (node (lf 139653010940118) (lf 1144024264971239496) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 900803497552822404) (lf 3309881) (lf 1130534364192292972) (lf 900803497552822404)) (node (lf 11142328850567594852390) (lf 14227767363) (lf 9445669796933746163734) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 900825483422728232) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927751) (lf 1144052852273938544) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3342697) (lf 8560172030501967134728) (lf 1220629)) (node (lf 65424633159703) (lf 8264961083723387158552) (lf 9445561719338782097446) (lf 65424633159703)) (node (lf 7584096337) (lf 9298113870836938735660) (lf 7584096337) (lf 7584096337)) (node (lf 62129856700463) (lf 698139315632504846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5972893717) (lf 963856087935901724) (lf 1062926485121859596) (lf 5972893717)) (node (lf 1466523) (lf 7822284264148849655836) (lf 8707908145663846449220) (lf 1466523)) (node (lf 48934106603545) (lf 123157382692916) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805995245751) (lf 1130517865746268182) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 1130533261996294212) (lf 4630814725)) (node (lf 819750800901554310) (lf 918839882200670272) (lf 7231871355800711905300) (lf 819750800901554310)) (node (lf 1630279) (lf 112157702848542) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 954875278705459276) (lf 942181) (lf 942181))) (node (node (lf 42333143932939) (lf 3211591) (lf 5460866824533992112136) (lf 42333143932939)) (node (lf 12953444525) (lf 1335408) (lf 9002758795676143108132) (lf 12953444525)) (node (lf 59928551661581) (lf 13690830888) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 828747552714588168) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 3252619) (lf 1152996279988191240) (lf 117108525703317)) (node (lf 135802505322663) (lf 10201464856) (lf 9003074048749571244070) (lf 135802505322663)) (node (lf 46734814781461) (lf 900815588220796974) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913489) (lf 85221681332238) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101165338640520) (lf 10939072542) (lf 7305586271203111387150) (lf 101165338640520)) (node (lf 8389107741) (lf 1008892084881047580) (lf 9003056051943247773766) (lf 8389107741)) (node (lf 1810643) (lf 9298077847537477845046) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 828752501791981604) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764803079) (lf 3326231) (lf 1130537660177088582) (lf 4764803079)) (node (lf 3154485291) (lf 963880284506996808) (lf 9002902902068126203924) (lf 3154485291)) (node (lf 57729259987013) (lf 1144037459110920222) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 123152819290190) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707908) (lf 3539279) (lf 8707538817509052563464) (lf 918828892453707908)) (node (lf 64325255864341) (lf 7084252369413516525592) (lf 891802892078989348) (lf 64325255864341)) (node (lf 121509793800333) (lf 138546787516456) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1098963530357309448) (lf 1925227) (lf 1925227))) (node (node (lf 30238650327059) (lf 3408255) (lf 6789068428839538032652) (lf 30238650327059)) (node (lf 31339638497305) (lf 819740897712603164) (lf 936849883469054008) (lf 31339638497305)) (node (lf 134704470204565) (lf 1008901981559586862) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 698140415546802196) (lf 16309182643) (lf 16309182643))) (node (node (lf 990895282651873428) (lf 117653516083230) (lf 7305658328797149446158) (lf 990895282651873428)) (node (lf 4228309039) (lf 95660598951966) (lf 9076861048134287851600) (lf 4228309039)) (node (lf 6510321741) (lf 109964048269376) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513899808129212) (lf 1071946881670430756) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13356032135) (lf 3375405) (lf 129752774836312) (lf 13356032135)) (node (lf 11611234469) (lf 1144026463994478659) (lf 9076536757075279380502) (lf 11611234469)) (node (lf 57729796874249) (lf 95662746484776) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1144030862041284692) (lf 15906709733) (lf 15906709733))) (node (node (lf 122889) (lf 3440987) (lf 747672310840082440) (lf 122889)) (node (lf 103915996881045) (lf 1008889885857480728) (lf 8781695104366632828964) (lf 103915996881045)) (node (lf 100949364644900102929432590) (lf 7527172396562072010796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630956) (lf 882790748511567884) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 7305739392490930634764) (lf 7896026202252887867526)) (node (lf 499739) (lf 8264925057125391384604) (lf 9003083065844430651448) (lf 499739)) (node (lf 103366625961301253300994070) (lf 7822320306140008218676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980596) (lf 1071941933398343700) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 532509) (lf 109962102112296) (lf 8560181040999756775438) (lf 532509)) (node (lf 141300197744825) (lf 1008901980485435422) (lf 9445804952201567518828) (lf 141300197744825)) (node (lf 14832738461) (lf 1008911877164236864) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 1130531060959739942) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 548869) (lf 70927023841345) (lf 1098969578946330662) (lf 548869)) (node (lf 303139) (lf 7516520483) (lf 8560226076996030562318) (lf 303139)) (node (lf 17248559289) (lf 918833285130780702) (lf 17248559289) (lf 17248559289)) (node (lf 8523620447) (lf 1144019866925006912) (lf 8523620447) (lf 8523620447))) (node (node (lf 4899020805) (lf 3408175) (lf 138005219033176) (lf 4899020805)) (node (lf 11611185293) (lf 1335374) (lf 8781478923887937257494) (lf 11611185293)) (node (lf 110514274869385) (lf 954862082686615592) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1144031961552912470) (lf 15906676933) (lf 15906676933))) (node (node (lf 663565) (lf 3408225) (lf 7231952413996934955016) (lf 663565)) (node (lf 9002857885867424759956) (lf 8264916047727113371672) (lf 9076861023945032040484) (lf 9002857885867424759956)) (node (lf 62127843434569) (lf 7896125292435443646508) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 137998105247756) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13745439023113) (lf 107212852936732) (lf 882782498684698636) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 7896017197248293535772) (lf 8560181070686570725444) (lf 94905178124558540946620442)) (node (lf 135804653068487) (lf 112162266251316) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 1130538756333289492) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 141304157438144) (lf 1130538758749208632) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 107214463942708) (lf 9076861011850404134926) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 105560632983582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8657838161) (lf 9371900862525073948744) (lf 8657838161) (lf 8657838161))) (node (node (lf 2885804043) (lf 3350935) (lf 1108015258960576620) (lf 2885804043)) (node (lf 11745452175) (lf 14362001443) (lf 8707908120375079010326) (lf 11745452175)) (node (lf 15772262603) (lf 954873077803057192) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1130480481410842632) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840616371656237074) (lf 3285391) (lf 8707754990291166740488) (lf 83418980840616371656237074)) (node (lf 135802102669491) (lf 8265060162915189489688) (lf 8560181054193896308774) (lf 135802102669491)) (node (lf 15034097864) (lf 11543642156) (lf 15034097864) (lf 15034097864)) (node (lf 140203773452463) (lf 747682759824424974) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972893705) (lf 85769423708188) (lf 9076842996352382992396) (lf 5972893705)) (node (lf 9224227824150015983770) (lf 900805692616146972) (lf 936857580050448454) (lf 9224227824150015983770)) (node (lf 12691792317210438565912) (lf 139650057355316) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1144050111280365750) (lf 1062934734277804054) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 1130538759554515012) (lf 10000375941)) (node (lf 31338833174565) (lf 1008911880586788928) (lf 7305739396888977145876) (lf 31338833174565)) (node (lf 98531217821735768159698950) (lf 7516831774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 1008918474234003532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3375433) (lf 8559928836122088685576) (lf 42334217805837)) (node (lf 1466419) (lf 139646433361987) (lf 828752497295687716) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 139646433083432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040680) (lf 1130512367248523272) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117110136348821) (lf 3187075) (lf 9445777875628221857800) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 774704900767727644) (lf 7674728341350577111096) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 112161863598126) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 1130533258372415502) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1286299) (lf 100060054863902) (lf 6789140487533087719438) (lf 1286299)) (node (lf 12685058221) (lf 116558702215196) (lf 1044949469739286608) (lf 12685058221)) (node (lf 1827019) (lf 9298113876334496874550) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658419772) (lf 1130512369127571492) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 138002668650576) (lf 4764917767)) (node (lf 11745452171) (lf 112155421147203) (lf 1107966880113164308) (lf 11745452171)) (node (lf 57730333745223) (lf 17046683678) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 138546787516494) (lf 1876069) (lf 1876069))) (node (node (lf 43433863667727) (lf 3359063) (lf 7231862342004387381256) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 810731499300306968) (lf 936838888352776228) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 95669054717996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1153059502443986952) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546408279848181778) (lf 13087146019) (lf 9076473701182937939980) (lf 84023517546408279848181778)) (node (lf 11511056563710483300376) (lf 85769423487004) (lf 1044936275599753272) (lf 11511056563710483300376)) (node (lf 9003002017000365523092) (lf 138550143057966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798484) (lf 1130494775867523092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86441664369572064459407374) (lf 7516741662) (lf 7674674275065304383502) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 327710) (lf 1108013059601662040) (lf 8523341855)) (node (lf 8389369933) (lf 954868679756595264) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 828753601303609382) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1106053) (lf 70926889525345) (lf 1153059504457252902) (lf 1106053)) (node (lf 1351843) (lf 548904) (lf 9076734911060837531662) (lf 1351843)) (node (lf 614467) (lf 12080021534) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 918844282663174216) (lf 6376054815) (lf 6376054815))) (node (node (lf 4899282953) (lf 3375413) (lf 1130534363923857512) (lf 4899282953)) (node (lf 103915460010125) (lf 138551552344142) (lf 891795195497594902) (lf 103915460010125)) (node (lf 128107132035269) (lf 918834384642424872) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1135030259722092640) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3195235) (lf 8707691939896383438856) (lf 10134659219)) (node (lf 1499191) (lf 783709903281045528) (lf 7305739406784581795878) (lf 1499191)) (node (lf 62127843418185) (lf 9371864818334892130348) (lf 62127843418185) (lf 62127843418185)) (node (lf 1067481769849749676) (lf 1130533258238197772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410071) (lf 864776894858919964) (lf 8560181039900245147660) (lf 3825410071)) (node (lf 1548443) (lf 819740899323330588) (lf 936856480538820676) (lf 1548443)) (node (lf 999917328870719638) (lf 12080234548) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798732086116386390102) (lf 747682760361295894) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 936856485035114564) (lf 2483101701)) (node (lf 30239724216359) (lf 12080144436) (lf 9445804900524521013262) (lf 30239724216359)) (node (lf 125908377247941) (lf 963880277192015902) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 138551887888456) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624254603) (lf 3178821) (lf 1130537662861443182) (lf 13624254603)) (node (lf 16040452263) (lf 1144031961552699427) (lf 6789149506826970382372) (lf 16040452263)) (node (lf 1679437) (lf 13422362664) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1130484879457419272) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 3457393) (lf 8560226073697495678984) (lf 99516071190675)) (node (lf 101717107859607) (lf 7896161310237346398232) (lf 8781587019075087368230) (lf 101717107859607)) (node (lf 16309199059) (lf 98967723868206) (lf 16309199059) (lf 16309199059)) (node (lf 139654017663150) (lf 882790748645785614) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 101715094462613) (lf 13087506460) (lf 9076861010750892507148) (lf 101715094462613)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 1044943972181147718) (lf 4362575901)) (node (lf 778333) (lf 7896107283534492270646) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 1098963531296833558) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 138001997561926) (lf 13221666949)) (node (lf 57728185999399) (lf 12885450816) (lf 7305793440084505690132) (lf 57728185999399)) (node (lf 963880284776317062) (lf 963886874261880862) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 138552156323916) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3440973) (lf 6789068426640514777096) (lf 95118293049477)) (node (lf 16308936883) (lf 17046986878) (lf 9002839860469435924516) (lf 16308936883)) (node (lf 112713566560397) (lf 14227767336) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960214593576) (lf 137997836812296) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 9445795890026731372552) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 954848888546902044) (lf 7674737348549831868472) (lf 35737953558581)) (node (lf 102762974708232082422267924) (lf 95665028448302) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 1130534357884059662) (lf 1990771) (lf 1990771))) (node (node (lf 1946329101) (lf 109955995164702) (lf 738668410120208398) (lf 1946329101)) (node (lf 16980091053) (lf 9298167905236374257692) (lf 1153035862406791248) (lf 16980091053)) (node (lf 2056403) (lf 123157516910646) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 1130517866685792292) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 1130533262801600592) (lf 11208302727)) (node (lf 1417261) (lf 963882483530252364) (lf 9076861015148939018260) (lf 1417261)) (node (lf 57729796874309) (lf 918828887084204072) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 117661971955796) (lf 7047258149) (lf 7047258149))) (node (node (lf 95667109314694) (lf 3178841) (lf 8560027915313891016712) (lf 95667109314694)) (node (lf 134702322573477) (lf 1008889885857398808) (lf 9002947946860493013028) (lf 134702322573477)) (node (lf 61028331806791) (lf 98967589650476) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930667) (lf 1130484879725854732) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118207768879251) (lf 89620398538776) (lf 8560027917512914272268) (lf 118207768879251)) (node (lf 106115288703129) (lf 7527046286976412385308) (lf 8707908139066776682552) (lf 106115288703129)) (node (lf 52232775720983) (lf 7896026217641687826484) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664576213) (lf 1130512368053829652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6509813789) (lf 1597470) (lf 7305793436785970806798) (lf 6509813789)) (node (lf 12819292335) (lf 1008900880973791262) (lf 8781713156148537688168) (lf 12819292335)) (node (lf 15101305037) (lf 12885540928) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 891803996086911014) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 138001058037816) (lf 1597573)) (node (lf 1351717) (lf 107213927350316) (lf 1071934784022446094) (lf 1351717)) (node (lf 1663171) (lf 1008906378532012062) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 109958679609416) (lf 15101321431) (lf 15101321431))) (node (node (lf 83572078723204) (lf 3178809) (lf 1130538761970434152) (lf 83572078723204)) (node (lf 1433647) (lf 963886874261880867) (lf 8560226081394077073430) (lf 1433647)) (node (lf 1044949476249747652) (lf 100063074762792) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986815079) (lf 9372081019704308629600) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161207443) (lf 3228009) (lf 7305793433487435923464) (lf 14161207443)) (node (lf 30239992635415) (lf 810731501045317656) (lf 8707691956389057855526) (lf 30239992635415)) (node (lf 7583965261) (lf 8265096202707324796972) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 1107970729880502284) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846103) (lf 918841536836894748) (lf 8560226075896518934540) (lf 48932092846103)) (node (lf 1564827) (lf 100066027552796) (lf 1062957271447437380) (lf 1564827)) (node (lf 9076798001593970114710) (lf 9371900851529957670964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086115580952630) (lf 1130511268676403222) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 1044942876092203076) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1144014371850010678) (lf 7674584206371291693076) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 954875276826345502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668560) (lf 13690847308) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 1130538762775740532) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 15033983072) (lf 747687704002871332) (lf 105015105872015)) (node (lf 44535388872717) (lf 954875276826345512) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1130493675550572552) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 3277173) (lf 1071931485487562760) (lf 117110136283283)) (node (lf 135801968418983) (lf 1008889886931681304) (lf 8781695105466144456742) (lf 135801968418983)) (node (lf 16309182611) (lf 8265006131814288850990) (lf 16309182611) (lf 16309182611)) (node (lf 70926084202605) (lf 936833944174329870) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122707067016) (lf 1144003926019784732) (lf 6051198666989325418510) (lf 84122707067016)) (node (lf 8389107765) (lf 9298077833243826683932) (lf 1107994367903858758) (lf 8389107765)) (node (lf 778267) (lf 918834384776822838) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 1153059503383511062) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006706695) (lf 3293461) (lf 1130533262130511942) (lf 1006706695)) (node (lf 57727112224777) (lf 1144021520621748288) (lf 8560181044298291658772) (lf 57727112224777)) (node (lf 1646665) (lf 123152819290142) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 117655261069390) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 3408207) (lf 6789077433839769534472) (lf 918820095354028164)) (node (lf 1482805) (lf 1144052856904466556) (lf 8560172045895129923620) (lf 1482805)) (node (lf 121510062301325) (lf 15033172008) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542600) (lf 1130533257969762312) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830433718291) (lf 3539325) (lf 7231763265011608305676) (lf 47830433718291)) (node (lf 35737953558553) (lf 1134992876326076444) (lf 8781541992974418231352) (lf 35737953558553)) (node (lf 117112149942421) (lf 8265096203806836424750) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 1130538755930636302) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 5235040286) (lf 9076536752677232869390) (lf 121506572181645)) (node (lf 4362592303) (lf 1144000075715706908) (lf 9076843033735778336848) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 1135007169977909302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 1130531060825522212) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 1153059507275825232) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 13691805772) (lf 7674584207470803320854) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 11543085096) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 9298167936022699835476) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739465) (lf 3342681) (lf 6789149491433807593480) (lf 1006739465)) (node (lf 101716973625493) (lf 864774695634141208) (lf 1062939679261392932) (lf 101716973625493)) (node (lf 100949364644900102929465414) (lf 100067101294636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 1130494775330652172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819738705199775878) (lf 864774695835664408) (lf 8707610877302113878028) (lf 819738705199775878)) (node (lf 105565532881048) (lf 9297933718055750565916) (lf 8781713129760258621496) (lf 105565532881048)) (node (lf 65426781003799) (lf 9371765743541136310324) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 1130531059751780372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 532511) (lf 139648916504606) (lf 9002893891570336563214) (lf 532511)) (node (lf 8657575993) (lf 900815587817930782) (lf 9445831971600308535400) (lf 8657575993)) (node (lf 16980353237) (lf 116561118134336) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 91269867700262) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597575) (lf 141304291885248) (lf 1130533261190987832) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 1008901984982138926) (lf 9003056021156922195982) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 918839882200645662) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 7896161336625625464904) (lf 1843297) (lf 1843297))) (node (node (lf 109961364447366) (lf 3359035) (lf 1099008061853302892) (lf 109961364447366)) (node (lf 11142328842320922066958) (lf 14228676692) (lf 1044917583902081046) (lf 11142328842320922066958)) (node (lf 1044949476249747592) (lf 1008911876090232872) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927719) (lf 139654889193596) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801122323) (lf 3195245) (lf 8707745983091911983112) (lf 46732801122323)) (node (lf 93696104730989123407855654) (lf 100065759117336) (lf 7305793449980110340134) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 117659287601196) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438094895) (lf 698140415144149006) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 963856087936163868) (lf 1107962482066653196) (lf 31337759285257)) (node (lf 2056371) (lf 8265006121918684200988) (lf 9003056050843736145988) (lf 2056371)) (node (lf 53332287348761) (lf 9298167918430513791028) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310323415) (lf 85222218203158) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1071964473856475204) (lf 9463472261)) (node (lf 1035927981531652258) (lf 918841539252813888) (lf 7305658332095684329492) (lf 1035927981531652258)) (node (lf 47834058006599) (lf 13690830878) (lf 47834058006599) (lf 47834058006599)) (node (lf 827427) (lf 116561923440716) (lf 827427) (lf 827427))) (node (node (lf 42334217674763) (lf 3227975) (lf 8707493781512778776584) (lf 42334217674763)) (node (lf 1425580) (lf 917571) (lf 9445480653445977653284) (lf 1425580)) (node (lf 100344827939109294114947140) (lf 1135019264605519912) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 1130504670667014152) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516071190661) (lf 3277175) (lf 8707908112678497615880) (lf 99516071190661)) (node (lf 135801968320663) (lf 1134990677303492632) (lf 9076861025044543668262) (lf 135801968320663)) (node (lf 64327403610181) (lf 7896107279136445759534) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084202577) (lf 137998239465486) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101165338624136) (lf 94568939094046) (lf 675618015336906766) (lf 101165338624136)) (node (lf 12953559221) (lf 85769423798300) (lf 9076843028238220197958) (lf 12953559221)) (node (lf 1810635) (lf 963870381587415094) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 1130504672546062372) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 1107994370387132486) (lf 1543626759)) (node (lf 3154468875) (lf 13422362691) (lf 936830092259754004) (lf 3154468875)) (node (lf 40136939708425) (lf 917534) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 15033172046) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3375445) (lf 8781325793804024987656) (lf 1171471)) (node (lf 64324987297813) (lf 85772107743256) (lf 8560181053094384680996) (lf 64324987297813)) (node (lf 130305886822541) (lf 139646433361960) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1130537656016338952) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836371475) (lf 3441023) (lf 8559955859918876213260) (lf 47830836371475)) (node (lf 11511056563710617616424) (lf 918820090991149084) (lf 8560226100085774745656) (lf 11511056563710617616424)) (node (lf 1098999269653364932) (lf 123156980039726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 1130485979774369812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873420) (lf 117660831105054) (lf 7674593210272011567118) (lf 990895282651873420)) (node (lf 4228309023) (lf 100059182333982) (lf 9445795929609149972560) (lf 4228309023)) (node (lf 8389402717) (lf 7822338327135587500096) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 1130534359360454692) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7305658333200028598407) (lf 3391789) (lf 138004547862616) (lf 7305658333200028598407)) (node (lf 11611234445) (lf 1144026468625399884) (lf 7305658333195195957270) (lf 11611234445)) (node (lf 57730333745161) (lf 1008901980485435432) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 139652204838996) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940873) (lf 3473755) (lf 8560036922513145774088) (lf 5435940873)) (node (lf 134702859460757) (lf 83570400231448) (lf 9003056033251550101540) (lf 134702859460757)) (node (lf 1712209) (lf 7822320301741961707564) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 1130511268005314572) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386017198214) (lf 10201096216) (lf 828739303156154380) (lf 963870386017198214)) (node (lf 1007677) (lf 783712104586002460) (lf 9076870042139403075640) (lf 1007677)) (node (lf 103367511432038939215151126) (lf 8265042163909842763828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 1130534358286712852) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 794653) (lf 109964249595944) (lf 8781541969884674048014) (lf 794653)) (node (lf 17248559295) (lf 95665028186142) (lf 9076897092324469669996) (lf 17248559295)) (node (lf 16980353181) (lf 123158187999296) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 1062940781927301158) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p38332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55a657481f118b104d6209868f299e04d421d556783e2080c1008c24aacb1e9c3d2833f0b1d558e199858eaac32ba45a4c1f1040230a2574caf303f22ce20efc1c703bd2b761f5872a95b32b7410081f703fa2b6256ecb4915ba07ac5744b4983e207ec5a4555f840a07fc5d1555daa0a2f340fd8b38aab702ac06b55598396071c06b5557917a24d64a48934aaab02ac076555385d60522aa8c21304c6009aaa7c3130469553600e8664aa971a94aa4c40d0885551e05180eeaa8b10340348444aa8721b449bc927126d550616583a6aa7f08443598664aa7b1cc4421553b92922112a9cc731122554de45d8947108554d600d802101d954ce81282d91f05238e4a288e2a8431ecca105531808a10e2a97c75d074d54b633287bb0eb2175aa95cbcb03d6315aa94c6a70da5549e1eb83f88f8b177c3e255258816108a220c40d0881548e4a388baaa43170c2ea84e4aa3f0c4c646551d840e086a3e2c7b30f891f1e3d983b70f8d545e3dd9516aa37102c336846f0845546614083a6aa2f1d542eb551585b219bc01c821caa2719b423986caaa2308240328311046603761b18873128e225a06dc0db00220372a87c7b90c361e843fd550b8eea1dbc33247dd87761be43e545b38f720fb430c88190ff61abc1e285f10fba1b840a944c78c32542a261c4c30b66131aa86c5e70de65082a85c7b9103254261f687fcaa0f3a344018e94aa0b080c74bc1ff03f22b62701ce971c0637f44018e009d2f3a5c74888071d1d3a5e40588111d2d540e2fd87dc82a71edc3ed87dd0ea61a14332414d829a004c0a95501841e010c34682f904510286050800f013d53fe036809ea9fb013c21a482f801a20bc41654fb8dce12b2a7cc0af09960362a56c07b29f100060058001295953e620a858b0d6a1152a7bc3f30ffd53d6337821aa9e70844197824290af0fc43fc4835906a215aa78c4890db153be2aa85590bad53b63568242a9d708443568240a9d314ec21c54e78d2a1cec36654e58f2a18f436554e38cfe1b4aa70c2d3074d537e1658342a9bb013c2ae814ea9b721ac44c54d9804205e2a6bc7e30e763a6aa6ac9471225532e004800129960d8aa04d409176a03145ba54d3821e05f23ffc7b90ffd5346493889aa99f104c1078051004d533629685d6a99704a4a628898a9931a1c26d843aa98f5304365546d80120004a3654c59292214a492c947124924e641a8938a9873d3c7a585d6a98321ac48a54bf8d1e014421b54bd920622daa36c12928da16a2a5dc8f110d7252443554b98ad616a2a5bc7530f5552d630f85aaa9671224a58c6ab29452c8e2a08b2290e304441d34839907221c2a57c1cb016d0aae15582a5074d52b62d4946f084952ae48c94a9924e23ca059c0b301d9529e16e8d94a94b105422754a3882a1142a50c2112941527e20a949ea943090c35686b90939218e27c883d10c550c61e28baa91b350c446c549f8d721142a4ec6b70485526e0878176a933147c318540d8be65032a4bc3cd03b952560988141004d07762fc81dca92717d42b054918d6a523e20a8454a91b105435c8454a8eb071ca3a548b84221ae41225473838e51ca46ac95b11a9522645a9487924e2152490c93d124152162f885f3176d520e3a9877aa90317bc272546da8da214aa3fc7b70fb951f64a488b0a8f71ae41215479924224f445948e792b6239a41ec83d11b121fe4a7887ea8ef50744835465838e5192a3ac5fd28e70f0c0ef54718b5251be458946d929223c2a07c5fd281d50463239411115d51962ff94648ff31ee43fc546b8016000433684230d9651a645889491229519e0e580eca8cb0f440ef54638dc21c32a30d4550e91517e449894512a125663578728911f25644ad888ea8bb1aa4368545b8efa1b6e32487a68db31b6432486daa8b3195432d8728a8af19243258728a8ab25644ad892aa8a71d24497c83d125d25361dc894c985b07ac6165451a82e252aa27c39b0575513606881dea897084c10a83a6a893045401354478952175aa22c7b7079e1c243ef54398f6650e2a21c1b705d606f2a20c06b01360044076484190820fe2448c94f112150fe20b84190bad507ea0f874c9867386c0718c32a8271bd413c494d8bd61bd43e548a984c20f1c1d34841a83a22a241dc7b307761bd43a4892b125a210441d88d5129a1f2c2d79412a87b0f24a1dc13b280d50e62f587c8a86f050c0df54358d1610e2486c8690e63251c439472f8e5e194c39840f181e2006407948ab92ca0fe441fc83f1155223641f888c905720ac4868646a86750b43f6543192622582a17c171037950b64b08889926222221d7c51f09fe0ebaa15cddd03ee30c2a12c3f307d6207a1d7c3af1c5a38642f78801284a30c430981eb03ee2ea46ee940f1032206c6808e311c5e1bd43da871907ce50543f65429854224ac442c95b1109509e0878026a84b038c61854238a5a158aa10c7490f96507e496941d929e2532a0dc06b01d9217e4ad885ea833258c432c90b10c9505e4ad8958a82b25644b08841107a252c46c87cb282716cc27d5411928e24321d7c5ef28263404a078ba9077a0ebca08541387760eb4a08ce2f10363772a07c1c701a650361e681dea81718143048c48a81303040618d0a83bb071c09e81dca80f071c0ee5405a80a140672685011cc9501628485131c6d) (ReplayFast.packedGroup 6 0x4ad402d961d25b64b9cb188643258a069cb1d8090ac6310543548fcf1f9600a401895d325aa1a042428453086e16042c387ad89ba133c2eb4643a5ce016c0d58091108a21244a48903116221e444e96310356016c10486a9046a0d8c32182d70f5a596c96a56438b02175ab0ed675256a016c97586a925ce58740d3809100624b5434086d2ac3b2124b0e8903061e590ab3ac6a91f9e3f2c108967525b64b9c12082432cba0cc419b833f25aa4b1493b840b006206ac02c8091108a252445887ad2bc21094977853b0cfe1d4c3bd83cb055559d610886a900ba0904121830f06620cfc9629277032659d4048800325ce15cc0b4885b124e2304b08567580ba212c4539629918a5846b08962925da1a74aa456738c4a16aab38c2a7050202c4136566f82ea06f2b36c4cd0bad59ae02e961aacd30cdc19e83a6accf15ac22a5665914e250a487c949121e191aa8cc71d1d351f56385870f0faa5462b31c67d2cc31aa4369565f8422090a49cc939116d24ee4a3893aacbb1aacb2dc4852b5d59660d392e6acaf1f0474f56558aba0bec3c056538c9a1b4ab28c62525e5593e355963eac9b082402d954f8d46553ab25c6e10e1d5096a1283a6ac930cc41215647881600c421256458dc21cb2b21c8792c49534e0d794d2ac831ab4b1fc67d0da5578eaf1870aac7b1d4c3e7877aac7721144a488b12c7652c424292d5081600c421284232bc21504b1c853b097a4bbc91b92f122d60bec18e804724ee06bcabc5639881658e2b1dc05b041221144248949120622c443c82350c861a8c97894b1090a4b54b1cc031084a57842a087ad25de0bec91b5631861e0c44b1896378b1649dab1ac7f10e5d58ce13483a6ac631aac20a84530f5612143a992d52c5e4bbaa9dd2d5090a11423cbd53b11611e4e3cb86410f2558be01895e08f5b00c421295e10a764bbc33f87acac5b0824351831d046958ae0f191ccac53584415692ed09ea4732b13c6ad0da5589610486a50469588e35694f2ac3b1aa43528209081a211442588491292229c481890f118a21e422282330ad60a5cb0e56218fe21a94104840d2ad61ea432d856b0e56111414b961f91865814119561d8f56196c3a7872d0c8e1b7c976561b881a1a842b88444ac230abca755323a6465844875807125b6119c973561585ae0d8ab08c0fd08d6473403b92daa6474bac02a961521d601c4036806f00d64b6c93b92b52646473420681e32c36093c962960325ce15cc22288c3120621e448d86c50e82584420392f2ac3756844a3961992261b2ab0ad2eb00aa03f48e6807500ee4ad499182512c2a251c48986c90e6a4bb4b0bc2b301e1585610488730466584e14b80f0ac2308241618297046e0c3c1ba55a184125682b07c0dd2b7d583634d83112b7e54e4afc560b8516582613f83a6ac0f1ea43d586af098d58164818878ac07060c0d992e7246e15cc08695d0ac03171c27155ff851a036425784df25aa00c421155fb801e006433495faabfb57e436595fba5d619b414692d509be0362afcc6690d9557de87595f580e657ce07e91ccabe31abc3d795ef8cb61ccaaf6c6cb2bd7548c48955e986664bc2af3c02d246e043c01892d50826574c0148fcf1f9603f48e680ab004e085410995e5074e0ac4abb55e585160754aca55e38cb61deaaf0c40b0cee14fc21255318f4e1c943324595882a121ca9845938b2617142ca55df80fa527aaeec52d0b21576e3a9868b0cc957662a08424ab9f5734ae78168a86b104ca1a55d780b205a40018090abab0c74adf55d3805e00ac8b555d1881a11140b295cfab6e2302ae6c6a10af21112ae5d5a300ba572648d80912b8f240c42443498d6a01c42294347868e0e4c1a455c5807e55d2ae1c05f03c6059236bc67f0dad54561039514ab831dec1678714ab7f0824add55bd8026003c0bb553d84120934119953d012156ee34d80650469113620a844c831308240868189062208d40b495b990ee56de493885a861b01dc2284309861a0e2c18455b58bda56ce30b8630a8f701f4a3d55b1891e56be34086d082ff00fc04b801901b105ee0bf801b02f51e4634b866b0ea21b14489894712761e42ad6c20f0092088aad5c10f02911e163b28bc68eff17b431847158f0a19343bf47118e2a192c38855a98f66179c06287dd0df209e4ad3c953110724c444155a58c62186440f8636ab471a6436555a190e622ec11980e52a95567e12e82a0ab3b1a3c115559b8aae175aaccc7192b2f143441d559581560352ac9c7532b231a2c3be558f865a563619383a6ab17104c347822b0266051c01380cb087556261f78340ab0f198c0134b2195e607dc5905585821e05e2a24d449074d55fe286957eab071a1c26f8714a6c34d7c9b1873526c156060fc8ae4aaff039438e920a9c67143428e85171c6550ce15087b5286555f6453891ca6471a6434d93228437081c01a8271043555ee3a9956aaaf3043c0a75577815603aaabac0ab01b120863dc87b710412cdea2583a70eb60b523d6c7530f011ea63d486550f592bc6aba8b3703f22bc2abac1f10406315aab9c6b7048955a6ab4820315d155c60fd956f95be07ac57941fb83e207ec5aa556d81de098c05582948c73104c2f685ef087518de31c85bb0c6d257e4b288a5870e22b44524321864222564af8945112955ae35787f10f4d)) (q (ReplayFast.packedGroup 6 0x116c87592d52d03011404d489f92b6227c1c354a790b6249c42340838106529c03890eb29db01dcaf954a78106015497492db29da529c036806f00d649dc95a91cd0d4a5a0497381e303222bcab52c10d0316150401d8128ad03078cb0155f78342150c2d454a7a5d2020cafb90eb24ee0634a53927725b64ad4352820929da103402a9680ad470a9c078569d8ea61e92b40d2e70ae6111446188bb1206251c43c88ef2d024bc418e9673046e4bcc14b967f880e0b0aa53d4a721d553b696d967f00de4ad43528209258a01b493b831100d64734206805525ce065c2b9844511862304481892710f2216ca768236acff4b1496d805521d64b9cb3f92b5013e57d493b568f87ea0b5c1b3409f8ae6027ab3fc6ad2cfd5a0e34e84f52a9157a632d872c813f103404f55cf8af20c54ae7409f849a027aa76c0e102d553663e08e2ea94f01d4af9409f8d4a5a0c188962481074ba404190eb2d32027a2b4d4892d1102f60208098813f020c87592e925b610342b494a7013e025c9738493002600a4020803f25aa48dc8b58541017a588caf492b500d21a9422288bd1186252448188b1128253b4210842525de12bc25e863d0cce4bac36995290ca61aa4976870b25e21f3c97987e30f1d02f604190eb25d215a4a538097008248dc04f849325aa4b9c93b818b0179529e974808321d615a40c181b129b2026c24994a6a9b3020c87592e90ad206c40c18045294f02f496a4569a5b64b14a6c856924ee027c04b849300824b9c96a92370346529a2b4c067013e025c2b4849300824b9c96a9237032e15ccb4754d9a5b61b6424994d9035a060c97392d5246e529eb4e92b50d4a01a42a096a30ae2529c35492f0ad47103422296a19176251c47785a8a94f538c97392d5246e150496292ef06121594a53569f999e59f45b4569d881a08443568243061e0cfc97886a10ae25a4aa6cd2c525b649dc2b492e70ae6019c0c1840d29b24ad43528445117623044a3892711de216c0b5969b83f216aaa6cd2c524ee15a496d92e70ae6019ca6c4569861e0c442b45699882a1aac2468450ad2f0844a3d56658f2a599443d5695835a0272a76c029008a578496a4569a56a0844a7645658aca16f42b456938a8200ec2d488f111ea252448188b11282109431e8794a88701a4a21569192721daab47c10d0a8205a42d4968d90ba229c47b568b812e0104b43c19d246d57a62b585712bd205f205ed2e7010643ac96d840d24ee019c2b9968704121a9422288bd129222c441688532d16025c0148041007e48dc8b5810d0a82003409280bd08415a2e2b9840d00ce111445d894711de22f44a488530366580c91b810d0076150409281ef0b495a1e96d92e724ee15cc03392e9010643ac20692b52d0e0844356824303660c3c198923725e20434ae75689806e04342a081cf02495a1e96d92e724ee15cc97492b504221ab412183310b262cd2b42c41308715a0eb028444acfb17e40ed567b8c961cb2b2cc5cd0b8e1632a6cd4d92cf223048e6892703c6216c0b55639aaee4732b1bc1e315e558c601f809aab5f124cad7561180761504086842502d222bca08c94710b1020e974808328221aacb08463f8c7e18ecb14c3110469587626f843aa893104c025961ca823596496d805d010602047e78fcb282258c495a824d258a03f408191cd22d602ac973962925e2586c2b896852c2222ec93b86570cb2251c477967325e6101c36c82c3058a512424c56298cce5982b08c6670da5504696d805d0106199ca0895d32c4e4ad407e95e7239a49dcb42966125e1553e17a82eb074d5366b0894eaa8230174041863b0122504442592b5114e58a4a755443ac365814494541180ba024442189472b424734b3d80ab29b124a6104954e8e430c4c188963725e1190e4588541129223c42d6408381065362042c6df0dfd020e32180852c624ad410496830d56597496a808325e21a8c07e91cd015603bc97392f105664bb4369840b0cfe19f497792eb0ea25784196c6df2821020e32196832cba4b54b1892b5049a4b1404180812cc64bac9739639116e240c43c89290e4257ca193c327065a582a390c6ab1f9e3f2ca218401080e0fec9799577052e0acc15392ed074e1a7c36f8737064e1d6c39087e10f4d510e35582092aee0a5c15882b325da1a7cb298237061e0dc41ba87ab2cfa162ca2156838c8658c495a824d258a022c04180811f9e3f2c96d80fd239a02acb4192f12d0a49dc973961b0ae222ec4a388ef2ce64bcc20386d92cfe0b1416184990cae1964a24c28b04fe0ac40259448ad0b1a942068209063a5734461890310f208dc14b9576ad070204b40c6a92cff1b4c36c8681093159f67e78fcb2c9f582c162563b8ad61ea2a9dc10d02d1190e321805b00ae59f495a54d9820645aa321d4d925b654ec32192f12c624ad4351820925ce069c0488849120621e411a8313258a58ecb2792eaaa771aac20a80312a7559f68e69679855a53aab3ac6570cb2009aa6cc05d0c864bc4b1892b52cea49dcaf3864325e20174b1892b52cea49dc10486a101fa040c8e6916b015659ec048818329b259e4461567b84122124b3cc90310f208ccb3bc29701dd536620684450ad653640765675881a0c74ae696252c0b58144615631a9d60ab4af946438d5258fc321561d89be10da321d2eb2cea) (q (ReplayFast.packedGroup 6 0x43ac0d5808308aa297412285830b161624978869712de4b54506891b12062124af34a0d809e020c7e78fcb0d9657e4333866b25d64bbc2ae843b299259b2122d2c5113a1154122844b195d091622a808325ce4b1444e90eb24ee575c9788a0d0d6a297420a81ab195234fc34a869b25da4ad415782450f421cba69fc08312de34fc96a4ca9810643ac97392770356244c48d8947120621cc424962901225b7c95a4a5da58a227497390eb010611542b592372d8a212c42488a7120621e452e858b25e224a4a7292b5061e5a5a52ec4550ad64b9c87592c50356020c91b96c51086251c42c8849120621e444e92772bae58a4a53810d25e24ad41878165042201f4ab982ad2c55227697390eb0356020c22a856b0d7a4b6c24f840d0d320174222896f118622ec96a8903128e246c42186cb2bf2024433392eb2892574a22ad2e721d6020c44e8ca914ba4bc434b8455035e043ca73807b2d7e534c95a830f0412016c11a887b114e2474a6e54e78106297497892e70d7a4b6c24f93238ae238a222aca5d25e232a444e92e721d648dc99192db2d7e4ad402d8ca921d64b9c52e92f1246e4c8c96d807b082a068404186972d8a25bc42592d5114e247436595f90cce19ac97592ef08aa113c32a86530d624bb4a7392f30f9e1c2c214877aaafb020c14684df2b061c3c3e786e125e6539c976532380ba586ca9b96c494bb32a444e90eb0666297491b95f529a5297644e8ca906664b9c875808314ba4b6c35a807b296e53cc97792b50cd61a6c02d86cb2afa5b1252ec1a1005a020c02e95cb2d8a19acb2292ef14ba4ad2654d2e721d6020c93b805919524ad499192f10aea0c74b655323a4ee5b0c87592e7032a227402c8ca9256a5b0404895d30052001cb62923701061a6c4b792d50d6a57f448a894911624c8c04192772d861ad465492b50d3643ac9738059032a25bc96a841308a957f620980832bfa008c69f56c3a5ce020c35e92db093e15cc71456c181061a6c4258849114e240c48e88790d96575433592f12d824bba654d2e7113a020c35e96c725b6127c2b98ca8ad83020c52e92b50d36212c42488a71206231443c95bf061e52dc35a92db2b931034b604a5d8d6e0cc4a5b489da5ce43ac04192c50356297420a96e300f65b4495a869b00b62274b6192f10d6a5722b61d0eb00b6020c34d92e7035624a4189887b10e6229c4a3891d1086225cafc809106ca5b8497555c981064b9c4b792d52b92246c48188492d8557265068d3e92df00c4ae49512913b43acb6892b500b6020c34d8a5d082a4b9c96281ab246e5b144258849114e240c48e88792a2624a496a92f10d6a22740df896ea9973f3c7e5853b29960b74a7792eeadcb545c2eb81170a71560e1469582adc74b9c87592c50356020c93b80592da24ad418896292c1a21cc97589471086225c04883652dc3574c1fa828d0589575e2ba95d6adbf574c87580fd239a5b761569576ada32974b0ac07d291957fe08985d6913b2124481889d1096229c48e80830d9657e4333866b25d64bbc3a995db0dc24bb4a7392f30f9e1eacb0a877cab3757bc3d2455b8ab6566a69fc04f01061b2cafc86670cd64bac97787530aba576c21d87010ef5297697390eb258a06ac04186bd25b6127c02e8d3f24ee2974978949d256a5914af3c0912bea579aa74c2972bfd297602e80830d3206acb0d8571118622ec52e8903128e246c42188ef0d96544c04885a90cce4b5401494e8a93b01e470ac211067e527269fd0eb25b6017404186bd093e4b9c0d5809f0ae64ad4b688d3f055a0abc8e692ed09ea3852b6dd6972569575e18a819329ca229caeb54e58d2e5392b6cc5472daf102c21256d58cd61b2ab69c209046958a6104869b2c5159c697586e52ce15b4614b80830d321034875805d088a22ec4a38843117a252445880910052000cae995d12c734c8c0709638ac3b012cb0e56cf87960e9ab0fc2092d060a64b0f56458412020c34c840d109621244538903118a247443c844304660a5cafc86cd25d657fe38e92ed0d5e5912afdc7f10f494c8e8758083003257ecaff9322ac3b104c04186992b4657e4333961d25d558561879614ad9b1a14b1e56cb8d36082411a887b114e539648e894329c95b26041847f042251ecb5f830f2d9249dc45381952baf212c42e95d6ad93250c48e8083061e0cc4978869729c9529e02c96c5294e5ac2a6ed5130d964b5433592ef05f65372b5fc2112d7d5b1e108947b06624bc42ba8cd2ad8b00b40d08090ad87579c04856c18ae61112475c8eb128a23f2b5fc32f28f55af633595a2acab1d4c3459654ac931adcb2456bb8dc6175ab5cc19901215ade3e08e98ad6b51a4ad1557daafa212ab59c79701215ac6086818b02d102f60d980bcac87161cb2156af88ae528ab53c41500f6162c22955af80ca0622a76c5f50ac54ba620a96a6810756bc97486ab0106115c20a94ed2d4f01c422844398aba10e2a76d0eb2b5e53b4ad7808308ae52c497455afad4e015496d840d25d25ac4875806d00de01ac93b92b5239a082435295af0d4e1aa497692f1053213d42bc831d2d5d56be04192e92d6243ac96d95af25aa116c97356b1a5b6020c23492e6923f252448f56af846e581422356ad8cee151c3b556ab849a0c4c06e8928ad53008407a56a7a5b6020c22b92e708d2) (ReplayFast.packedGroup 6 0x84405b86b9000e01c412082ad25ce4b148e69277032e58da4a0d6670b5124f601d889c91e701c445fc6b129450cae370870a816f02dc9739687065649dc05b80070082060c0c4478f8d321e3ca6a95a286574b9c0c880b6802b001c0368097007e005400980831f9e3f2c0be832b064a22fc479840708024bcc1d387412ce123ce45d8376917f45ac07c91cc91770b0c45482c49147242c451489b85ae053a3a7c06f0489090e453887a816f02dc04192db0d32103400392e708ce1d3c0d981ad258a49dc2b984451186240c43c8243256a213612796288487001c037821101064b6c34c840d25ce119c05b874f035a49dc2b984451182249c42d884d0d6e090c120830f055a58ac0b5484d800e4b9c04192db08ce02dc3a781ad24ee15cc34c840d088a22ec4a388ef0b562304493885b03664b14978831503f205aa3a7c007016e0104426809700d61d3a426c545000d20b62de858c8f1f08242068873117608d4222830f0ad605f23a7d1cd2c6e49da2a2c04103110dd619183a6816f020c96d92e708ce02dc34c840d000e0dd40d892770ae6580c22288bb128e23bcb4d437581064b6c9738467016e48dc34c840d0d7a2c9424b854524ee15cc22288bb1182251c49388ef10b616acb58830f06ea101cb284545800e0fde022818980da025a091c6af2bf5047ea9c86c881d305f40098096816f48dc04192db0d324b1497380b7256a093c0c48083258a093c973846728864bc434c840d01d2111446188bb1206251c48d88ef0d965af4afc85a90b56199c97792eb0a761894b1e92f281d3020c962824f25ce119c91b80e901061a6491b92e708ce093c87592d528864bc43458753023e1b34afc92eb02460fdc493889b11e616b430f862525e61f3c3be968f104d110e1fa836687ef08240418699081a230443b844329d208ca091c08325ce119c34c95f925d6001c91b90eb25aa01142098fcb0a765874a64916b03b6073c5b4411f81064b9c23386991226251c127820910e608cc14b8235061e246449388f30ad6001c036923721d64b54a2192f11f9e3f2c08f85ad0c4a4bcc3d48ccf2b4207fc3f985550ab24734b4f85d7015e03ba08fc08325ce119c34c840d1226251c127820910e608cc14b8235061e2464493889b122a252441690eb25aa1a2c2b5944325e214ec2cc854525e60fdc1b395a1023e048c8e69547001915163a9877b0f52205466b40e9a5de5af416e85431232249c44d88f306ce08142d640b7a5b6020c96292e708ce48dc34c840d000e084403780b724ee04342b9896f088a4bc446086b7294d02de003806f04224b6c2a28083258a4b9c23392370d323f3c7e5878f1c2a4bc42b8961b118622ec45f8903128e24f44a088ef109a16a42d596730a76150c2a092f325de4b543458413008a10ec074830f06760cd40b68795004e1d3c05b82c3057e1014aa883a6816f12a4209821104760abc15282ad0cca02dc26f86ea81d3001c022841300de084496d8243047a1acc14b82ad25da473427a8de902de009c05181f901d137a66df835501f207fc6f4916b1776101426e94068f1f001c037821101064b9c23386991c2a4bc42b8961b118622ec48189471236250447786cb2d7a57e42d596730c7a199c97792eb0c3e4bcc3c787950f9e1f841878823048608f432982bd0e19062693b85730311151604192e7258a151495a824f160115160418467246e1a642068007042201bc2a292f10d6e512493b8573088a2304a53c92710b65ac41878242a89348dc2a292f1000e01bc70a50eb8076544ca34889c8a8b020c23385712c3622ec4a388ef0b52150496a8007008a14f60378096884b01bc04d44238076103448a89131292251c45888bb0846109422284430a8a14f430584a511d716e4475857e9a7f093c4948ca9aa721b2a52ec097141b0044077496f881a573a470c82f1179214eb468168800f43ac041800704a24ad4af98849855a03c222ac21106621adc11f44398422090c1208323055509161089648800f43ac041800708fe4b9a094c94f11c1001e8758853256a016c0418853256a1a6c21c841508aa4b9c8758129246e001c93b85830b12091496a8a0d1236240c42481a72bcd091604181a712dd001e094923721d64b9c1228853256a020c34d819512de4b5400386cb2bf2199c33592eb25de55f4ae980911092240c43c95d52caa4bc2003c129246e020c87592e708aa214c95a869b032a25bc96a804f041215ac48a8913123625244a389031162216443988490466024414b80070006574cb1c8164825343ac9738455048a10e442992b501061a6c2b581a12d8a212c45388f7123a250c2d586cb0d9a187c31e812924ee162c978878f0fc220249798407104904a687592e708aa214c95a808303425b1442588a70ad623dcafb92ef1092240c43c85ab2baa4bc4094965090a710e412284550ad64b9cb6490ea825306543a98083005a5b14a53810d108a212c1878949114e55ac4588853123a4bb434a889d25aa04a497586690e6a1b22094c68b2c7a1f3c29d959305ae04a244ec40b0cda576221cc4550ad64b9c87580830d7a4b6c24f840d0d32017422288c31176240c4a3891b10865af4b6292ef246e568ca89866725aa104c0278438848b43ac122805500b6015c95a91cd055a040cabb916a848b4b1444e841525ce)))) (q (q (ReplayFast.packedGroup 6 0x107a210c40b0841109e205842683cf07140f34237841208da118c2090461111620684448467082411947e98f6a1fa23f7c7b50fdd1fae3da87ea91f31ecc4a647c98f661f22223c40d088d1f2e3d987ca8fdb1ed43f648ad88e624f2433c8ad10cd21ee485887a91b7242c48448d39216236a453c90b11a520de45388369097229c4254833920620ca47ac90311e9230e48188c291a324c446848c992622322427c931109d224e4a288929063253c4184387929e0e1a466c94f119922864ad88a0916f249c49f4829928e20a2323c9110c8d16e647e85b8916323fc2dc48a191f216e243dc9010b7120c647d85b8870f22841c3400d90620032414c829001920ce419800c906f20dc00648738cb61c3242ec6a500d213c4aa4485b838e59f242cc6b10899215603196828ffb01a4b1247fb88d259aa186c41506191fde107959c843719d410d47df80d2552a3edc41729f51f663db95028faf0954a8a4793882653f23afc7b92a111c8620994c88dd701e4a794595838e50322c4c5ef2909046e0e4811a8adf1eec3af426d842609b22b6c7b90fed15a63dc87fa8a8b1ee43fe42418422090211fc211047d12b620b84ac83b3071c0ec41db838e076a0f0c1c703c108ae107822a8453083c1144225841e0892113c20f044d08f6108823c886b104c21a443b882610ea29cc7bd0dd5114e3db87da88a31edc3ec444f8f6e1f5a21bc41508a50b5610a82d48867106429c4223841e088a1fbc7b70fbd0dde1de94388637104c21b4317882610ca17ac6b52d4d0ad603c9622846b01d4b3c41d387e2543a0e8c07d2915062620994be81e717eca2240b780c601a48e240a389aa10da04cc39b072a0d0a00ac2ad01dd001e296858c8003005496d80b700d24ad4000800700c6473403682ad01e5020e16b95aa802b000400392e7002a060c036968a802b0054003800100da527c00a80070002020c9738099258a06c405192d508e62c92051c007000206c41fb409980020054003806d25ce020c95a869b049e02640c492b5002a1054003800100da113c3908083049e4b9c0518001000e06b491b8015082a01b4227816f08a2192432c8589008a165421b80270952532a0c4d2b5002a1054003800100da113c3908083049e114435892ed25ce19242b594ad25e224a4b65887b10e611cc453894725aa23dc4a188970b2a1e4c1b2853b0fc21f8c1fa85a725e6187c41240998132011402092d5246e058e23990ea81474b5423980a2829b06c4a7f4015800e0054000812580da0104053c1ad012d005600392e7002a4ad435c8083090e4b5422b8415000201b491b8541127a22c44a488f112810056003848725aa4b9c22b8015000e010400080a3031100560038001014e4b9c24392d508ae102ca5692f101061a6c91b96930ad60052074c69b041232a411a401588ae020c003848725aa19b434d92e7246e24f445b890312361b14875824f258a028c00a8000814f0c3cb6d8457000e4b9c24392d50146029c91b80070a8a0002053c30f0002115c00392e7090e4b5404180a300da150449e88b1129223c42d4856b01d1028e041869b0002001c0d681b1246e4b1412790ea8003001c05192770002017c8e6806725b61ae4005c06f04220ab412040018002001c051806f016e217435c96ae80034b9c93b8191010649dc053805f239a028c003821100de019c96d86b904823f3c7e5947b06460ca415a83a7061e002c3a792f10aea058ca518457090e049496a92370cda000417a853b029a0f0c1bb41638146001c1089277014e019c96d947b061e01bc35c800b0e9e4bc42ba81b3246e528c092c0830d2e001c22b84872d264b52053d277032249dc00380a3042202dc03786b90482029c09296372399049615680a2814f028c0038211016e51ec187806f0d721d3c97892770aea020c0d99237123a4b5424394a2814749dc9738191000e49dc95a885b014e48dc02080a300ca02dc0388096817b5784a3785ac814f019405b800725ce028c03880070ad2025a051c08300ca02dc00380bd090e4b54205845725ce01c41048fcd1f9206cc91b810d0a8224f401d88af116a251c493882910b2215400681250146074c0e880a701da4732054c7350d89029e03281e32b8602a405381630ade15b418b831b114716e41c388a3120137a603282092d6256e4add40bda5ce001c05e81b3246e15a403280b712df01c404d4569800e011401f896f25aa15a48b5496f800e020c014804525aa2276239889c817b001c03280b700e202f418e92f106931ad4a5140bd80ca4b9c05b8349000e01c404180bd013a48dc02292d5123b102c33684732c21216e93b92b500ca02dc04192c510ba093c18884572b7e21cc43b8947124e225c42d92e7032e0d941a481f702d50d2620a8349000d21769739277016e10540038083258a065c42e92b504121a6c12783112b7621ec45388f7123a544c36592d50cce121c2ca853b0b520d262b5857506924bc242ec007016e01c435c94a3010602dc003848725aa19b410886b900e2090415792ed0d2a0ab48e6947b061e4b9c93b92c5032e25bc978857503c605ac42d885d124e229c624891912861b1438c879292df02dc003896f04221ae40388241054a0ab4a3d8fcf1f9659a40dc91cd24ee078c07c916b03aa2d540fe81ff18523164202863692df) (ReplayFast.packedGroup 6 0x22bc93e926f035a4ab42c9857324ee0d341a38311192949f601d854108425b5c257867b2b8a0a1c98345378a6e4fa293cc6930d36002c99f4537885614dc8ebd1cf27b914de29b93c300d64756245809a8a6f244434c92792a4656a48eb92ac89af3f3c457442ba4fa135c9ee91d5015600fc035809b08ae10ac983866f0a6e4e8c24393c30d321b2448994459f9e005499f453788564c1c035803f0136115c93e84d727ba475429b9445267e1a4c005442b80d600fc04d845724fa135c9ee80ab050e036411386490856002c9d18537267d49f6055803f00d649f404b9307050e56b406c80d528df04ec1e492eb8bfa501a26bc0ab007e01ac975809724fa4c1c14395ad01b2035409d83c909ae501a93ec06b049649f2975c06b007e4bac04d5445807a19bc364891528fa21aca92951d095e09bcae252eb815601ac22b848b09224f0c9d192791f9e49f6b6e933ea4f319b4a86527783664de28ebc1ad02c649ba8eac06b23a914de34d8537239e025c8eb91d52819475e48a891328fa1cc49f488ad24de06cc0d69379109a4ab28eac73d27f60accabb51cf820e46ba29bc043008200fc983926f235e4bb429b88b90e7a1d1c41c93fb28061f5c159967f26f1226e01e96d7043a14ec44d51c9a44e04049ee51b78366025a8b5c69b04a208ca276c05b04a25b12273c4e70b7e13b28aac7311f9e1ff401095029f9f1a9403487312cee08ca15cc2b922d51fd693c857324f914dea2292ec888314dc3ad811a816f02dc03794e9088252348e54441a9d202dc7e78457000245548e794e523a649dc34e8441237615ccad488c129524752220c1b1293a471c8eb857128de1fd42205155a9d202dc0378fcf08ae000404b8029008a00fc02091c922aa46dc25b91cd23a649dc34e91cf0a8210844579523088256a42b892eb237556a603395c8ab431d44af08795116e22d2acec2cb0605566e35b824084d309a4332558b877e0c12ac1d4690c7555f62ba8794aae72454362556583c615e462155538fa21c52a9ec55d087553ee329870aa8df06a431185710b555136056826ca5cb4b9493a5443915a50e6a3486c4a5b71abc96d52f18b8a158295ad4572a514716353963e9e4b17f4a2444dd896a546a05bcfcf09ba1234a7491c5239602dc3528f248b5315040c585a89e4b3f3c24691cb239e115c0008f25237615cc8ea87f508893c960008fcf239e188c24991c9091a472c22b806d1e4a24748aa8037096e4ad40ce92f0a56b01b495a854125e356148db52b58b5a51bc2104f25830606b48db803b0a824ad42d6927711e251f479296d6a56b00ec2a085ad11e223bca3e9523289a5b5a8eac623032216aa7e6c297057d3c96333952889bb1374a7491ce9c2b101c16244ddaa7a3f3c24b94e9238a47448e594dd016e3f3c22b80010c4613748dd81910ae653ea3fad4a91181137600086231e4a3c8c0228fcf08ae01b495a8097030606c40d691c7236e093ca2191d725e23f3448989190e62548ca5482330fbe16b414b92770a76150caf8943923aa1fd43458e1509ba10eaa7ad61b0ae253d2aa5c6690e861b12a9ed53d000204048e2553d9f9e121c0388457000253a48e891cf23921a6c336954b238e54f448e915525da51f448a86c50e7a54c48e9553d836654f48db554b8d36093ca898163122a244c8db947d0e624bb48aa891d035a46ec426c0651099551e17d855eaa7b188c0ce86438c8622b2a98c6b1291d47662f685609f9b510c8eb863b0e7a1d1c8e98fcd23b14bc634d830f2da64bc439889130a1a18eaa8ac6992a9219b4af6550f8bde138aa86c9132b45542633680e8aa070c3c0be4fcf9f9e0282976c03725d953fe33b96d6a9fb0e241a554dd8d361a9496f54498786501a7e7c6d9297e3f3c0c19449000253a48dd91d129ba473a93ec57925f149e693c857124f953ee22294f5918252a42d552f38a8250527e7c00129d23f3c8e58461239d3f3e0388fcf25e534c66a581611a6153ce354969ca9d3040400054e78b8e18c2a72c06f23994b962b9857525c953768e594d580ce15cc34c844511821b3ea5486230b551b3618d84350d16158a31dc6cf0c761b32a65c9130d8953262ae9434a97f01c4a5254a780e23f3aa45c4a9295d52167e28fc70bad0036adb800ca8f7306c1a88c0ea89b18ecaa4544980024b9c01f92b4a88b51a4a065439815e133c3ed5415a81a19b401d891528fa5b5aa09c6992a91503633686c8a5e7473c23c91d0a5e31f7c977d6050ff94bb625b951aa46f48dc3ef52eba93a475a973c06d01354b6ea2c87a4a5ab0c3c3d752c58be6076a95ac101020e455293bc4f109de474a91bc8c5048608ca8e6c2af22d71acc12050eb8d7210da7e7c6ab086d3f3635796208fab1a143ea4fcb831658427e4c7b328293856a1f96e49a7f1abca984ca98d6e55924adc0672ba1253e02d953c929b11acae54949841e562a4a3c7b32a19251634d8d3e92871abcacd49418d3a587a49fc05b2d5524f60ce9688813f01a404f4931849e5832494c3bb2b5104d60288134924f0eeca0940a38826028a48ec03f012d244603580969217119cb5e49098d4e1b5231fc0650c7d240e20995da92031034ae648ff8222554a47ec20729e91f763d987dc8b6716cc26348fb8bfa51323e6c7b30f99087e103821e843b081c10e441f8816)) (q (ReplayFast.packedGroup 6 0xafcaca80d501b60fec1b68019015a135436c94a1057523fe006914d2152429456d88ff01fa07f49138af72bca56541fd9608abaf00348a695d3834e4fa2ae8c00d229a00bc43c95c70122115c21595d1278510ae006914d0856117c02593a2aba300348a686ab061a56e291bc297246d573e9ee95cd801a04248a655cb8d56121436b55c98d024e8a179c233267d09b6006914d21524294136800f05e64fccadd91af00924c1c1248253267e4de4356843908020a2c16255bb801a040c8a64323801a45340d093e885e7003c008800d229a094412b933f260e01248d7800d229a03dc00a9226850b5b649ff426d84da0a148d742e988ae1b62158c6b904810a16006914d2152429407b9227050a4fcc128825904ae4cfc9bc930700ea0ab411e824106460ca43248229044e0bcc13e83a6850b00348a690a9214a08d499f8249049a4c1c9bc86830452089c142827d05d20e9c15883fb058510ae006914d08ae119422f842a84db00348a6826d260e092499f825727e600348a682352b7303f491355ab801a06348a6426d801a4534adc937904da4cfc12895aaab7300348a682592b574fcc147c28724f909b685490a5051e0a1c11395ad0c92192c17484390556006411f826d06520e9a147c2f3051d54361888c98aa0700ec16c821ca9d3019418896d28b73238c2dc54d58d1a08a293bc03d08ba49dc10e4a5d94ba2452a63c5bb0b2152d632494a2a91b1924113544382de046a04ec06d0362027293ec683044d49de43589152b45475e2f68561239317143184c2fa9a20d9a424c5412dad14de16c87d729b60d9a147c28f044510ae9ee93a30d02028a019c68f04510036215933f00de0034019844727464fa4239845b27e602fea7893c2801b00348d780bf01f2489a223c0450922026a006c0bf244e10ac99f94e527f600349e18855117a51f4037884924de00fc04d8033092a12449f993e9115a4e8a0b4c68f044d00ce05f91c8801b10ac99f94e527f601bc424926f001a46bc01f809b090e123424593a327d24fcc9ee86950e7a19b4a21400d88564cfcb4b830f00de212493780bf244e02940198447091643ac04d80a10ad60114021818302ea4e8c98392ad0816081c02f810d001a05a2223c0bf244e03ec9ee442ba7d210ac424926f017e489c22393f30a6e01b493c93a3007615046178495091a4f749e1885d117a51f4b6b84210cce19ec25b9307235e010c8eac287044d30be29b806d017e30bc9134537888e4fcc9568537109249bc9f4818b021a10ac05f92270d4a24f62b981e312b5111e9f4842b109249bc05f869b088e093c1259379260e540402193ff0a8624f49e18fcb255a062c8e7d5a90ae65a82470c10d014a00cc4704fcb80da06c404b493d80e224f404d48e1881a2384ad444478d364fa421580bf244e21249378fcb260e010c0b193a30d1e089c14384469f971a6c03080390cde3f2c47e826f0d96244c3988fcd04653f2e34d94c6992b010c111442b88ae4fa421593f308ce11cc9e193a300e25a02215d3e908ae02fc913842b2746116c9e18071185f026c01f844781f246ba215c42b27ba115c05f922700c20824424926f008a1a0493c80a312121b54038806d235e4fec34993c3255a0294019840d09ea04342b98837118a111a424d3e90082212495680a780da029a52ec86b043924f624591c89093055402080bf244e078c21593dd10924f0c2c98573127a4fcc24a842501424cfc0d99379068e0c4460a493d90924f0c2b981550b2610ac9ee80bf244e078c0c884670d3256a44ad88bd1182000ca3e94a9185e12449d1866d2a4a12bca5a8524909310ac9ee804100e2475241ac071091a026a29bd3c309af01c4b4c442b817e040491340bf80d602fc9d1927927e610ac8eb91ae817f01ac26b8457106a4de4424933f017e025c0d981b124de4fa49568a5d117a14dc45a9487127a46bc21593f3091a4f0c35295a88a6f20d49bc806b017e025c0d9926f27d2150401d84d708ae22b4b6b93f30cf614dc9834a5d906a4de403580bf012e06c495693e9036649bc26b845728fa531493e893d235d02fe424933f09ae115c05f806b002200a40218041260e49bc33d824b27e6123424a93e927864f742a096d7115e548c3ef84ef01de0acc9fd4849906a4de426b845700d608d400582ad27e61ae411e866d27860c3c19792ad14ba019c20581b324de4fa42b98fca906b02fc41a93070a6e4fcc1278849267d14de02184d7092a1a0c9ee8227050e473a26bc0bf00d6026c0148043008200fc983926f235e19ec26b853726f220d612a824727e608d499f4537829a4fa49568541127a5224b6b44d780d6135c9f993e908da116c9ee94b32785135e23993e8817f01ac9f48c9524de49dc9f98235267e49e49d1803b0a8214dc0088043007e4c1c8d7867b09ae02840c180bf26f20b6410e886d084f521c0e7812a817f19ec2a0803b081608240a692ad021a019449e8851106a521c414886f116a547405f842689af01ac22b848d2dae135c9e1453780d6026c22b8536a4f30114249809aa4ef10ac8d7927927d23254937806b02c64e8c8ebc0450136124408393dc992b01ac020809b012e115c0c181ad0a6e4ab49d18491090e124c9ee93c329aa4fca29bc06b122214dc9f98235267e026c246849527864fa48eb80ab1f9e) (q (ReplayFast.packedGroup 6 0x2c4191800d229a027c983802f0d4e123c9d18fcf115e5784a7193fe9f9f02fc85182b9267e1a94191800d229a016c13687312a4608ccad48297255a040c0399577235d2c1604f93070cde4fcc3339602816302c436c93f2913b18642b440b184da0c8c851809f260e19bc0588073255a57349ee85232b4612bc04f93070cde02fc85182b9267e1a94191800d229a00bc1368915017651f48d7952509aa4e8a058c09f260e19bc006914d005e09b485180bf016221a4a8e826f05660afa058c00d229a02fc85182b9267e016c13687311f9e45ac0588297013e02fc85182b9267e09b47e780ab057e0b0c1e082948647428c05f800d229a115c44e93c308d60c8c9f9489d80ee22fa191c0bf0d4e489a04fc0bf001a4534b02809f08ae22fc9e1846b27e61a9c34186d4813f0c8c93795d127fe00348a680bf21460ae499f805b013e4f0cb0288bf113a4fcc335869b009a1ac4a47856b04da4fa43658915123251f4a54962f27461a3c241822927ba0bdc9bc81ab198a142c2d5489d809a09b4006914d090a2c149d193e926f21e5e01881ab2d665782191c09f278602fc358832327461e5c9f986830da51e5e006914d017e428c15c933f00b609b49f486cf805a5b143cb889c8647581404f93c3017e1ac4851948f0ad622fc006914d05724cfc02d826d09064f749f481a12d8a1b3c423409f817e027cafe42858a8e53fa04fc00d229a09b4191809f050a49bc02695d105ee4ffc114866b2c190a1604f8323017e428c15c933f0d4a00348a6805b04da00b4048884510861cc41198297050a0be49ff866b12990a16006914d005a51f4142960521462834114409f864602fc85182b9267e1a94b02800d229a016c1369379013e56ac937802d0122253c42182970e62548c3fe8445061e15acb0880210301584607a90a2ab57581413690a3001a4534ae8810f27fe19ac4a6803100564e8c8d780ab299d0c8e006914d064606949bc4323801a453419182f7033249ba191c1832b564ab4b08832324dd5846b02800d229a02fc85182b9267e016c136804d021e08a4333878eac1b1a3c9d180311299582641e88b0ac0b02fc85182b9267e01dc9e186a5001a453402d826d00e64ab4b0293f308d6582443c96130465582646195a927d1027e05f90a305724cfc956800d229a4de404f93e8ac0b1a0cb01d529017d0ae603a82b8abfb4fcc3419528abf7571c48d95f78d361b2aafac2d7043957ce34d9512abe3196c3c055ed913e21f413c55e7805a11d442455e58092089aaedc3ff074d57662448afe826b1a3c09a55d7809a2c1244dc67b1135574e3ab82d4850b199c347868d050a4e8aae8c04d0d1a0c0411455c991d215eaaddc04b086956e634780510875511605787daa44f00348a6845708be572436a50a3a146489aa01c03101214fee32d864b0f01429e15682be8857043c17b814e82af0be4114413580a25a1205dc40d040e016401589151226246c43595232b8e23f4222809102ae02ec41740bf885602fc9f9800d229a04d423f93e8826b04d49e190a3244e01dcaaa50a3801a03f48a64423853245aa09ac00d229a01749fd80bf27e61a5413690a3214e04d4014804b0092011c9d1930724de19b4a0186c9282a246c2a095c70846061c048540384da00348a6805d2806571cb5c5403817e4fcc9fd873b280619b4136886f2a0623f49bc826f1c2904d6006914d2b724fec05f93f30d2a00348a680ab2b9a4f74add9445005e00c40169307274649bc26a955b026a4fa403995a925595116add80ab27d200348a6805d27f602fc9f9869504da069cad48091255a210c0399444ab7757349ee800d229a017413688c51186212c48d95bb2ba60242addc0bf27e609b4006914d005e00c40169307274649bc34784d5087615749f4890b27fd536e340848f0145532602794c88147012c05154a1898a42a646888b0960b1a0c581c2f704512bee16d8afa95ff01eca584afb8cf2087257bc1a7012123fe08191ae817f02fc215d5bb235d0bce2538538851f1aac36a428b85960d1205fc00d229a02fc014802f051e4c1a05fd5d711fe09b49fd800d229a02fc99f869f0516210c048845708564f0c355830d0daa489c3418299260e5744119428ba7f61a7c179937911fe09b439894e904664ab414b8299057e489c143828b00e655b205fd5cf2bae23fc13693fb001a453411a922705d20244421952310aa02fa56dd4db06c523fe006914d00b6015c99f8235244d0bceae795d704da00348a693e905d20bcc014804b0092011c9d1930724de19ec42488b910962b6c0488af900ba12249e142f3ab9e4fa417495d704da4fec006914d11fe49bc0168af715fe2be4247848927464f0c2a0805d0d3a2bec0488565108619fc39895230da65524356871d05e52bde47f8adb801a4534937802d2b9e575c13693fb036e53c436c82b52786115c99f805d128202449138843015601cc7e748ffa7d2575c136800d229a23fc0ea81d715ee0fec203940328fe1fe458181af02762b6c956822329412c0e57f8b0310062c1257bd5d704da0b1456d8af703ee2b8256dc00d229a0a1c983802f27d206bc85492ac91ff573c9f495d704da00348a688ff035e4ab456d828729434c1c01790a9801a453402c95cf2bae09b49fd94f10db24f0c22b869d012254dcad44adb858a) (ReplayFast.packedGroup 6 0x17440a5954702915c3e3439708ae1b1644a47570b8d2e1b2aac3c1c903961984ac3570989a60c6ab82c05d04a65c12b83c24d2e0b06ac04856758392072cb3a57038626320ab80c57121455bfe39a86c6adfb530410d56fb88ae18eab7cc4bd08ee5492b7bc6a72b6156f6ade8051008a3ad2adecec100863f02a9dc32f2b79061e02c81872a755a862b896a12c355bd617c8224ade7106420a858eade31a1c342855e8dcf1ef437385d68eef51940238e188ee31dc43bb866484f70974072827aaddf19543248780adc7128424c86ab291d5b6627c88ed907a23b213dc3e50e3e50ca13bc27b06f609dab65c3d108a55a6e2ff969a9c3317fc70c56bd82760c22a2fd0f125f6094495d42e7a8be0b9ab35c68d0455386e2ff8e1a90b704f442d542b87925b623eec5dd11b61f72175c2eb285558963d096e29c4714fc711561f82e606f2a18c3f30a893f262f9943c9c3704ec70c46358be2186440a86349c330f44a034dad87a2519426c87d89adb02e42624d0187da2064b744ba78be25b2a175c2eb1c5908fe35b823e971b097449442eb98620bacb12458987d60afa175cc3105d65bb4b0f42eb9c620bac61896bd1a0216245c68803174e0f0c0ee85f3255a501c05c813b07761bd46c08e230bc61f2c4a9888304f608646574ba798625af42c48ba7171930ce020809a974f0bac68083bb0dea30c45d38bab900618541f380e30a1a3f225c6cc2d171a2eaa616c3c5103646ba5d5c1eb17552e361e191af103638ba2c4cc3105d65af4680858903d62e341e181dd0be64ab4a038dad017204ec6b68c2d186636d2709c0e12d3e0a84442887c9867206c5d288612d9d30b61d986f51006178c3e58953110609ec10c8c8c8b1330cc2c44ba7985a2e9a619c7191c31218626c86368b130bac6188d0110c21624400880303d6038c70d8c331c262e9270dc5f32cd5384e708863709b251945d34ba5878a51fa2c4cd010c2a0f9c0f580e30202518437686f50dee16245d283c328612e96b658e1a90c307aca0c861507ce2e944ae88610fde079c3c381551c52185c2c885bd1c252e96a0e96ef0c2e384c2ec85f30bde17c45d58ba510061f72709c61507ce18cc3188801103613fcb70946112c21bd44978e12addf38a4a0cc61507ce1e34a0c56ed8be65bae40c96deadd30efc1b78408adcf4a9c0f1921a8a9b15344a856e58e365b82b71c17506895b861f386150fd9384e40084ff075e1d2437b8e12adbf186431956db87da205c2044fc98e323f24b1e56d982760762b68c689044d223607382a1111a13eab67c81b08a651fcaf8c6852be21c3ab65c81b28fd57be32a95eead93179c3e556c78eb210cab61d5a70f955b063ad80bea83305843f7941903cd5af659281f118615ae644f887d04e95ace03c823cad1f0ecc164835104320b84b47827aad5f1a2411256ab8bda4fcab54c3c308115a3637a83bb11f20304b4656a78d1a1a241fb569f84ba09e2b4dc3d128fd5a662f387dcad270f440ee568f91262202b46d5a704f55a2e3b295cead131294262568190165a02b43c6170c695a0e342964aad030f6c38c967f8c2251822a6c8e30a9959f611c9588aa4f0d6ca93563d8c2258f2b08c3b70eca1f22175c2eb186116d6a3087490b6a584449656798e36251ab3bc61307ce58f2b39c35b07f159c638d87ecacdb1a1cb42566b8be22eaab33c8a7097d59462f99650acab186440a8632aca31654a038047019204b401355cf876e573c3e456498d6608fab22c90f11790bae17581f71bb9046e298811aac7b1c643f649558d1208a2175d62512aa587c1e081c7255a17cc175940692ab255471856398782205cb1bd4650bfe0a34a3f562b82760c1ab0cc5172c3125564aa9624ac5314b42c7431f845e0c7ab12c1f91c5525564aa961eac47129427d5621a9ce13a2b0fc1eb1751350638d946092ab17cc1e092ad281e0af41468d4128fe38b4717880312a9384629186369a8338b440d88011c5e255630a83e71a82038438d87ed12c22224150837b1c220c9e28b894685d70f043dc83ed0c322064b05856908121d6c08882eb064e0b5246dc95511b618a2b0ec2fb0e2958663799461a8c21fb2b08c8cd098953fe3da878d059253fab06c6b5089915de07386130f6a1c7c27d88d711ba20f4418886712c2079c2bb87eeac0b236427b5603894a5732afec71f0fd9218e3098161087e218c0f355e98f1a3a12ae7d45f05c557363f688d909f556aeb0386af2bd154de0a3940697ab1be45ea487b90f6258aa7fc95f0fdd529e2f99448a84f1e343f553ff8b8a157a9f9c6170c6542a685484be911b223446e53e98d6a4ba2453c8a712a94f763468224a7871a143be93a38cb61c2a9bcc04d04454cfe41e84f8a60f1a0c11252ad8be651ca937c5f303bd489e03d94a4a35f0fa41b68408a29b0fbc1ba82baa147016c23486a5012254dc2224fcf8a8216b4a54803b116a2122582c1a30a8200eca3896d695b71a0c47fc043044d228e24694a6910f2bec16d8ada83af011c0a881c703ae175a1c3c073284d0c8e352823284db1e043bd82cb2d9d03be29588a2817f044416a409f80e65aa40c0400d817e428c15990a3013e01dc006914d01de02ac47f40b1870e221c150409fa7d24f0cae7809f27e62c1405f90a305724cfc352832304da3f3cb0c409f817e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6401e867b018e3b5424a848b20fa422c82a86990aba092c12a8fff203a1b3c7d395a9117a51f44248f79008206ccaa346cf836254ec7e5455d921a282483680c71daa122c82a84952116020c81d80bb1fb219ec22b96b5121a282483680c71daa122c82a8495211641f4041903b01763f6433d803d08ae07240e396d7109214ec7bc804102a20b5c93b40c7818e41f20ebc1c72ae1031e063905500ba0204041903b01763f6401e890d08ae172c2e8849d03ae3e9c2c781950aba02441248fff046a03f47a2455d921a02040638083093a415481d80bb1fb219ec01e8457071e170c422884328fa548cb1796d70ff656a484f853b214a1a7433f875329e6426c3bd87f128fd075e07e8f4500e6519a063c083207602ec7ec803d121a115c504906d091241f484582570aba2bdc3678f7901763f64504906d121a12248458257010640ec33d803d08ae0e942ea81c9038e172c2e888452b8e51f4435891b2dae549410e88fd2e1614ec16b90a502a2075c0078f0d018e519c7a281c7295a3e9c0f18b548d9f02ec7ec8a0920da2434244908b04ae41f4041903b08ae1b3c2aec05500ae52ca05dc0bb00863b5402481031e1902ee47095d1121a115c05d908b141241b483e848920aa125476a805d1ef20684041903b0a821a0cb50855c91c32824836890d0176422c24a8ed509124154041903b20fa1a0c22b909f2c5e22bca9187fb0abb598485240bb841e020c81d890d141241b40e485cb0b8617440e580bb1daa122c83e90550aba427c2af853f11c25c4c04981ad004e3e9cb798a9891c32824836890d01763b5483e855d213e020c81d853f0ba2170c2af848b20aa1a64336820f08ae07240e58f790076212445795232b523e9c0368a9f004d15764868a0920da02ec76a848b20aa1a6483e8083207619b422b9501203a57447bc8163160a093c2b885731ffe4294a4e8fa682af1a340ab40bb82065d1c7864083941241b4ba78a0920da2434241905509223b5402e848f21161a6483e84570392172c2e185d10396020c7ec94cf00a21a3c05d8f790aba5cfc12c807500f240747a28fa70b1e055c2b988e1213e158c2a18a968abb2824836890d09223b5483e80bb1ef206840418fd90d1e01440e581c9299e00ac241905500ba123c845869908ae024442195c70e62548c48d97152b52242c2b58fa7213e01e47ff87fd061e055c0df817a8177020c7ec8051141241b448684911daa00ac241905500ba41f4247908b08ae07240e394db01760244ae3891b1216427c2ae971081771a3c0288a0920da24342488ed5091e422c12c80bb0451536e0288a0920da24342488ed520fa07240e381830356052405dc2f72039020e504906d121a124476a802b29b63de40278a0920da24342488ed50056536c7bc848f2116095c337848320aa1a6483e8457038e5d3484f890b122a02ec4a6886b1f4e060c041821cae9b536c7bc8a0920da24342488ed5091e422c12b866f090641540e481c70aba052c0c1894ca9b72824836890d09223b54247908b04ae19bc241905520fa06844a6490d921a0baca6d8f4500ee01ac82a8ed508d241f2a6dd74d2076282483694db01f23c32ba7d4db1e195d36175974d1daa11d483e574d921a01c482a845b20f95d2e123973986222f7a486c90d1e1a519c07c8f44a967519c7a2490da966422c504906d29b640ec486803f1daa556623b82ea921b52cc8458a0920da556482a88bf21361a5420a94db207619b40e481c7039659d406a965b004e0c341378fff041e3d147ec8061053200f4125890caab352cc845955905d5536e02594daaab32824836846b08ba3b5481d803f29b71354aac54b3941241b4a59973920aa3b54a6d8a0920da5ce476a8f0d28ce03dc7a2554988be5522a6dd4db2076117c175574985760afab9cc5d50b8658c493c84eb0a45282650481011e89596e0e481cb042201f40135237807e035a504d7491fb25ce478684ff0baa170c0e5974b04de48dc03b8a0901d640ec271829705660ab401e867b2ab2426c7ff803f0d3e3b54124805b121b2434a8e5237ae923f64a33806b1daa01d47ff82492c2e4154352806928ce01ac76a8465213613bc91b80f094135ce4786804b08265d247ec81c9039601dc07580272cea0acc156909b1ffe596c845824b0e7a2822ba5c5d5038e170c0e580db01aa012c2715749ae723c340249747838e072c14380d4ae8b1aac3695739ae72041476a40f5855a03d2b9cc0fb2e723d12b92c1c903965c92ba1c15704525d0617b8562ae7f3ffc128908aae7b19a412886c881eb072c03a80f4ae77071c56c573980d6519ab9bc5eb077a1f2ab9ad70900e25ca2819c47708fe40ca158c07d05612daea0c8b6aae675c5c76846d58cfa1b52b98c4f51a955cbe0ca8573214556be35295aeae5b30540708d32ae535cb4b94845d08e64132b96d02b206e119c8195729ae524142b95c64f0ca2009ab84c687008a1244b844a998ae62a62b94c45b20f15c9e0e481cb082601140135725841e010c0135723a07e3df481082852dea42b27becfdd2042575c7be5721a8ba1642b8fc17503755c7638c94c2921b2434119571b802e1992b8cc6a70e515c5e762845d1d8140beb8b847708fa40bab8bcec908de3b02b8ac05d08895c4e0e481c7009a052ab88c30102a1551e0e481c70b86) (ReplayFast.packedGroup 6 0x5ab43b3882b05be1efc36e8a991d69017e0638ecd08ae116c1478ec4802b020c06381c90aba005410b868901760a2402680492dea003c0148051044a0b5c02f815d2b7a3b447668ead1dba19b423988490a8222d4a4394a9126e5a94b568eb10ea23b8419981770302060ca5c415d82ba07047ba8f09212240dc0d085410cee109caf341c184a240cc77a8f65200e3facb1781a11e19057683c82511fed017e04180150d120a2411282d70aba5bd405d8051009a1594014800f0092085c06385cb072e174460a80f5048a47343ff859100be0ee40ae8f411e7a3c747a88f2f20660704b1743b99f463e547ae8f9f1f663ebc33695e70a821d44b4841e5926e1daa0aec15d01ee3c120aec15d0aea42548228f850cda579c0e0d4892d4905760e081c702ba082c1068a15133a276c55783b903ca1ed4b5c415d82ba03dc78b415d80ae15943108f751f023dac77690330d2e58bc29f95a10816029445c8c4f02ba20da310c0f71e123c4c77e90332c5e062e3a8893880bf172c2e88591005256f47668ead1d4a3ac47548ee108165a942a0810d014a017c2ba8851152e20a200ac55d018e277c00a8ed11d6a19bc063818b01ea3aa20c5c0c71d9a305475881c7121a0a344d180db008e012c70a84d91d5a3b047728ec9205e062c3108fce921b03e47524015818e277c4868015001e01d477480f713463c2200ac0c713be24340e380151dd203dc07f8f0920d23af614684d901b530560e485cb0ba201e4a4e832f2d7e16340c0490d84ae031c4ef855d121a3054007804b1de203dc00a8f22982b095c06389df0aba243420982110392072c01380751dd203dc4d18ef0921b095c7e8847f13be172c2e8890d12b701f435c96bf048a5c32486c49d05d51576063895b121a157460a490d9d7a2434768495b818e256c10b868901760a2402680490052089416b90a71df256f475e8ead1d4a3b4476681a3115a3c362a08427884e22d277ccf0d1df203dc7844ef984b203dc77c495b92b63b4475c824f1d793c367a082591e553b5676a8eb51d72091c75e49a3838e072c4d14a9fa00609247ee49df953e277c768493992725ab2774cf4104ae3c8a54cc2890e19256e4ad8a989dab3b54129824d1f713b567f382491f7934ce07e8f40982b406412b8fbc8abb09642ae4ab381fa040c7744a9f953e3fec1248fd4953f094412b8fb8953340641288fe694133a9407c8ea893bf3ae41258eb49343414422f903692b709641268ffa921b095412c8eb48abb3b441298fd4818f157417580c70baa08440379727293e5ca236ac1750371175635686d4818f15744ef8fc1018e243436c89a08abb277c7e080c70b96170c2ae890d1342125431885d5048e000476a809328ce28222eac5c30b9618c47f98ed50126519c0808f268abb172c2e1855d082a122cb2d8631012a3b522aec55d153100560e580148abb071c2ae80952ae115761c780c71f82277c03782112e4e17540e481c70b96170c2e881cb1e8a561cb3a8f0d004e002c12082bd01aa1c3c38695212db61254654858d0aba256c12a8fd1290a15c47f14a9980de08440e481c703962b644708095004d277e06381cb13be506c79549df818e071c0e580f91df200fc4d1c28d01a90a4e3448293044d23860e388e093433f541238ffa921b243412a824f1f7124367de824b1fcd031e2e585d11f4e06c460a80c704220914b9385912c822434875972905d5243610881c9038e072c04a9675004e597c1b688e18d9e27340fe89868d9f07ac0fb89908abb071c4ef81eb1341031e7d381b10b961744063855d0cfa1234b9088a28abb305406384152e4a3e9c36788e10aba2434245963128ce0bac239895b9e1203e47a0490dae4a1b3c0e485cb0b86072c318890d05d60254013893d0c463de249ec1c7134607ac4f0490d88da11cc83448e1982a071c2e585c32e125c9c31881ef956626ac0f789ea8d9f24347e8455d8aba3faa063cc1528ce30547d380c70cfa1b6404a96750da5031e60a8fa7036206cc0c188e108ae025454c9709017617542e585c30ba2031c7c58f231faa52147b08fd11f7204340f185730d36256a063c5d10b8615842e5858f153e24340638ffb1f1e3fbc7b28699021a24f2063c6cf018e092c2ae8fa30a82078c2b98c4e953307240e58497299e2a62470cfa70362172c2e8858f182a07240e58d3305d65ca4b8494cf016e1b3c486846111c130567d3809305d63e9c0d8809300d601bc0388c15001e06cc2e185d12e6a5ca454c966d2a02158a699cffb1fde3fdc698c46705d530562e585d10b1e0e841cb839d0cfa4714a2e82bb06963c7c60a900b1e4e3fbc80184f52ac9305660a8f3320be41648268299063a15d46994c15872e172c3ff85d50b86174469890b129860c742bc81e3182934c66988f3d1eaa15cc18e8d331b7e1c7c6e64d31853213d46988bf89e3f172c1d08397057617442c78f9f1e3e3e3c7cc8fab1f6615c414c97309f83010c05d428f8cfa0a3a7d3c5cb0b865cec20386331da93de647080009e8b07240e5972a9e1b07240e5865d0cbe009a76ac1c72ab92a6654c88e102022a7e7a0824b1e4d2a660008a0982023c8a486d07904963fda470cff3049641a2367d05104963f122aecfc1049640da063cf7504963d8205dc2892da1020e504906d121a115c041903b0176)) (q (ReplayFast.packedGroup 6 0x37fa87fc5f509c543de35a87a69ba70f741f28dd2a1c743dc871825521fd52ce2e785c10ac1527e8108e94a9130bec70c45b58a2e0f9438d85b4a90f1844ae654798bfe519414683f6922f248448b5427850e0c0aa0fc1712cf9506e32b865d0e5142068408dcea4ef0e4c20451d58d52594c3d351bf85960d02262c517098905161e38145019e07628b5c097123a01040ec50eb9296505c60a50c78ef60c123ffd5290da61aa43ff503ba0764412862c9210dfd051e2fc8146a187430c8628255218d42c6814909904aa3f92856d0292132096477350a58da654a435487f8a13f1aa43d34a0d80d6283404d509b8866175a84acee7049a403a72ec71f1cb9424638e8e62a1170bb41d3508186b22ce283ed31d220a094c95f506d8d5e57bc3d3505f87da102211fd649047e1fe282cc06f2b354156037965ea0a3115c365504d8c1a3b72822c82b299540fe11f81d1047a01e42c9503ba1ea092c8a34f239e463a4a81bd5430ed53fee166810f060537467fd8dd0a0671e843ff502f8f0e313a815c4570d8940864058e8ca03b0dac36a50198dee392a805c5051cb9401e09d8e191d25400ea1f81529fff0e5414a4ffb99b208bc6b04ff78b7a163a7f9c6112bf93fbe0358073036d3fae13383a69fcf05cc22585928257107426141278256000c0934fe38b7a17342754f8b842a3e2a132c7bd04ca0e9a18cc31905393f76035809a9fb31bd412e82749fab06fc97381b89153072416688a89e2f5a644538f169fa3038c6f54fc5aaee003caba4fbd80f209027dcc77b060d3ecea3c86fe826704cc0a280269e5717d47954f178bce1be478b4faf8c9259ea7c0cefd1a123c7c7c04fab87360e341d082689f4f0e6c1c683049f47178c3e5493992720a127cfc305060e3e6602682269f2b018ca7a4f8f8dea34227c5c2cd004d3e167388df49e4f050c7934f819c765a6468b4f7d84ce0aea7bad4071eea077a134d44b04d20e9a7bcc04924f93dd602380d89ed7077ca0380472ae93d866af8f6119ad3d9616783a69ec308bc6e74f5d8c9a19243d54f55874e512c13286649ea33d446a680e317f93d4607080e518893d16489952310a93d06025843a9e7b1d643324f3389b21492797c06f04793cae21484e29e4f10a42b24f2390223a3278fc5e30dea1f2a78ec7270cc93c5e0628f138a0a5a22179c26505e53c3638b87489e1301248ea4e71879239c2782c6f30a2e507c77e4147878e051c06981e09dfb1bccb644ef98ec6243a77ac13b07920782778c3c9280d218e1ef88629a830f946a0437f88ba0dfa54bc47f152d157623a855c9ddb1a6cb9e4ee980b65c1a772c4692e09190e2398642934711cc4d14ee188ba54524a4c04f12913b761f2967081531a540544ed980ba5522762c3f12c4909ee308827a921b2434b8b4ec1879258aa75cc3cf2c6d3ad612795f289db11fc276442380b6108a424c03b1091313e30a8c4e982b0f8460a407580ea5b7250ac07114290c8e03483229d631a34b7a4ead8bc65842754c3c52db53a9623a962e850b00ec1424e718bf254da70ac5f12ca92406033890091f7071c47d4a9f87860772178c2f1153d276e34589da82d301440b44ba7878a2e9a6e6c5ff2d95372603e90ea8fef01443fb4dbf83be1ddc06c4c4f87ce1faa60ac60d284d1fa61e696508fb33c1c78285d68633505c3f687e90b6e0c6444f47098ae246fa26dc7090fb1133626684db0bad0dfe018866d129a1a6433695a300622454489947d2a465b5c2ce971486fb0dfc1be88b09647182c29596d90af92abe017866f12992a7e08895d29533016c8b54a978cda50e4b174a15891658c244dd47d10d6226a4edc04f2a7902a633480a89347093ca84417d80da043c0d6817c82b705640ad8c1a933b1ac439449418d0a578a486c46b08ee40aa428c00f2945047e08f8232906f0c44074482980ee519a3b3c06912811b7601e867b2a39188600f954c8abb068459144278cf6540a1dcc00f28cd0a4e3369524851f120cb8742458906062e269818880bf012414940158106017c00a414b880e207a063c7e31d15017e02f96410316031cb1f86ab0db2052c0818ef104923bd20c5d66303161c5cb2082890176003c1d0839728ce5d220c5d1c52c82017c33e9003153e42048588249049a02ec144815d20423df40148225207e5bd416b8475215a062cb91414b838e0a344d180db0096136424c405f8cfa589c063805f1d623ae4766867d0b960e5c1ce85d12cc216441a58ee1063a15d46e491c51db21ffc6e687191b7d017e0638eb900be052c76a81c1809a02ea0a5c67d0392172c2e89661035e09140a59547001e05e4ba2858c82970c3c063867d2cc23b8435195d71d6a3b340e481c7009e07040a581491dba14ec16b86790ea21dac499893b0f2a59742b88ec4848b172c2e8949b02f601ec2c6405f818e3b341c785c3073a1744756805f02ba3ad40e0830b1dba158c2a182df1b290706063867d2cc23b8476685cb0ba2572c36c91c51d8a16342478ed90ae23b240bbc4ef1cb1057602880ba80bf031c7568ecd0b8617442b08ec10a82017c0638ecd0cfa172c1cb85d12cc23b8436991c50caa1aac76c87ff0ef63b142c687cf0ae23b943f18e7080bf017c0638ecd1d5a150401d840b1d72082433e8edd0cee578445788b5126e598477086a30ea2) (q (ReplayFast.packedGroup 6 0x1e340b58895063d02c66ff82a101623ae441d42e3847a3cbc03c81b481630a841e29569235e3a3441d81c71b9a5a6c54f87771c32519470d86852cd60bc405883eb2a6e102438796ef0366348c26f84d90da61284175851b0002367414ec21919ad02c615083c52ad246bc6e9883b28ca02e470c811d2d361bb46e687611c363a345938d9d1a46357c1d982c90f6a1c6c12e969f016221f444085b7282e221444987ef053a0c4c1714b2799e634d46b88c170e3609741d98e1290772f340f58c588163097416483b3016203e4af6431983ee3162150c2a1063238041acc1f718b50c6618c82a11c060d64577940f107607dc1d88c3b064e1c64622483b86b20a84577940f0632380c6128de107ce185428b8fd1107637aa588c6850f050d661508e0306320d640fb83db17de1bd4b824afd8bfa04e4b864aef95de07f40fb8b5095df2e7c0f58c24925722ac60a483b8e32580a1acccfb1bd60d6437a87190a1a0e0c3a4883b125a03e443f892686b333ec6f586f52a410c6615082a39bfa07dc62b42a19d260a8c15082bd1d1a2c9c6e98afd281e0c641b78359076e33946968b9519110d664958aef1abe200c38d822f064e0d6461d431990062c4418c871b0a2e179c37985b5064e1d2407c837b28512c9e401836d06d22c44aae871b07ca503c18c85170de60c9ca3083b70c2a302a18ccc3b03e22c9a151c2a1057a0f04746840907d20a8c62d8d611ba21c6cb3d835885470f0420483e907a60e4c15e831905462bf4a078a9f19ca2df45ca8d2d0276509ca154b9590061c6c117835918162e5461d4b7d9006322463f8ccb197250ac2f18b7c99cb200c6b88d351b762e56a1585e716fb1bcc05c85b495fb200cb958b7d172a1c6c1178c5906b30384b70942d053d0a8e15e83c108120f4c1f4831910060edc1ac940f153e24ac1648aef06a20a8c6ab8d450bc61d9437995cf26f6047414681d895df200c63f9653197124ae4018d352ca636ea1acd72b16fa2e541a882a3845e0a8a18cc80316222bf4aae892b0e3608bca0782a306b22bbc59386152c310a8e40182a32c924c72150ce8d2ad20a841b7967b1d26348c18c8a9f0e2a335c6ce86f5043239d43b2930b2d5e500218cd72b2e6a5cfa150ce932ad23a34401831917de07ac1f3861516e20f0c54f84091a2e0fac672871b01c23b744ae8961283a222475682a119d60deca3783271f010c66ab48e8d2e765a3418c83eb2dd2102460583c32e790c661dd880306322a7cba28d711a6a370ca3795031b750c661dd880316fa0c645cacb9503d6305ab46d73b1d1a1bd440182d7057e0fac20483c32e560864b88968d06a22e52ba2c3191abd5ceeab483e9235e5ba41e1973b2e7f302cb9ec1eb17115ceeab491af07863a34401972b2e6b0864b468bccae63569c13b572b96ca07ac5f24b7d97fa07ac5be43dd84ba0f72190c16106412bf657e81f117c92c465fe81f1162124ae60b81f116390c6638d87b50dea097418c887d12565a7c0838748ae4705cc03581bcae430d6c6ff571787c205aaaf9d3dd2d5e56b43fb93792be55c4e2c48408ae234decb5792d0ae1f4f74b578450a0333e3c80c8d24ae1b03440ed5707851a0b02a96c6b52a5913ee38f84faae0b5484622461d8c3a175a195d457065557367c78e4b1a4a1bdc7474f8fab9a1bcc7c755cdab9a348226dc3cf09b55bd6344870a8537008c00e80ea845b0e14163822d05355bce4538f12adbb192c3be47578eae1df2b6dc7a12bb95b663ae853505a95b2e1698342ad93196432f8728ad73008400980d6acf7541c749553b8ec20b920b5c60d2a75059e38d9418801305ac00481669cbb0edc77e44fb894a141427d4d5d9aba59ec6b14d5d9cba3574b5ac7191a99397638d8e5cad5b192439556a585a20d12b48c69b2da53f467e88c24ad131d4c3d3503387e240cab3fc6ab0cc959ee8488e90a9ff1d4cb7787a69ba7374c69a83e11ac50f761ee871b0c1a53fa190c3e10f1a0c8460a56798d0608a2151c8030e364e0214fc2a307060a7ab3ac67f0da619543be51d184a64742b38c5eb02425a2ab31c6490ef9596e1f0963c9b53045416a403380a200ca6bcc67f0ef9227e12d889e86ab0d546b8835b1b510d561a883551af15956009801b012d594e28b9678aca30124a6a56378916163aa44c3cb291210223b6cdcf1d2a1e3474147698eda18f43b45633830206da78ec7251e3958be359872884f30eb413c562b860e0134182500b87c25482723ce332016391ab12c019001e0362b08c5f707ed57f601f8424abe717d427585cd0acd579e1e495e5827653d4a1555e38caa1b4a7c0cf811c8d3df632b86af1efa009a882c24f2209574e76f87c11dad573637c8e46ab97099c065948aab7b1a0c33f8308ab0f038c72f474d8d86146c3a655658dea1f32a49c42929255536342870caa931adc3d55547860653cc113553d8d121c32a9dc78d0fdd54de3de9632aa431c64286967eaa3b194c3864f658f763d92a8ac04700920c22a84c6b32cbd3c8e7918dfea99b17d4a665489a9123732a81c0c50dee17842da422d845a0d02a7ad4f32bca0c0aa67d6992b4e533aa79c3030d1a0c1a3e6c3bb04f2569c3e64275860a0e9c10b825b04e9536e05c9474a99f031437c8276a9973b041c996e8a9731a24a31431987ca221418c549fa93e) (ReplayFast.packedGroup 6 0x16c3dc89130e6208cc14b872f20461d9c79680732aee040c77d57358f72506a485c90b202d5be601586692df15cae25e9524ae43040c785571b9fea3fb47f8824520015c4602d894485131ef43db8288aa7b1ef43db87351dae0a26144953ca80711dca0156ff8cd25bfab86d07b08d63b3a22fd04908be3b9a84fc7bb0f72427aaafd01708ce404a5d1c1f703d62e8a577d55f15dd5c16b82845d08ce40d2b82d04f08e640b2b78d01300d23fa2b67cff500d2412ab5dc6490f495a7e3de87bb041e104c3478664ad2b19c429f84b5083d5a3640e83af0e155a0e34c869b1fe159ee80f9709202959ae83f970920cd594e336866b2085594609a851f2b7150b61e2942ca86317b4a184c9f80de327ab24c68b28455866336845d2b45580e1e181d8abdb14fc33b876aab1b15c43508794ab0f0b7449c558585ee56b208fc69b023d54de2b9800891330be4b28489780da0104b4a463f86220d8c44b88990e6218fa44cc899112e24d43989536a1eb161cb0640dd81ba1ff283ed07d049a091c87a55678a86321aab0c30f0e621ff2aa2c28702d13de61438f78aa871a94aa255378ed61904a745515aa860872889d2cf258214fc9635107a20e14fc88950fb848e43eaa85c4bd04e233a2a81cd190df238f2a65c1ff16a552de30b9628a7b74f249ed853f272551e68ed9630a8ef51dc878910f048e4402a3bd47704a6093495d5477a596092498b54438bea157a05ec53f017950ee1df91bb081131e637b8c78a863157c2e28632a85b206c22954238bda508a1bbc5eb0c5251dc1bb5401ade21c2c3de96baa7bf0d3c1fc536584320002810c6ab0899257e3da825d12be3b722a6cead0eca1532593c3e703cd22565938894844b088c112800f0c92597a1e7c3cf28f13b961b794ca901b20348104aaf84ae2aba1f9c02f1dc90f7e1ef83f29fe70f947f9478f80d21e3a98ac5f12d9d455603991548aef0f9c2bb530ba23611bc89952eb860a53241814f3d825e3cf2957c68b08754a7603c9584a4c701ec21b51db8032003c06a46878d721992180c5ff1c320c048e344df89be1a1a8e8d49d0b1909ae13585389e8b3d1405450c3a14a446c8619132a38f0f2c1fb51bb87260e2418251978042004c06c50ef8bfe0fda872d261039e465a871c013059a04dcaa350d588ee4e3a852d0a5272a117c9d750c7a14a446c861c45d22454296235847727091c4e3448712a1375454aba4f3d8a6a3cf280cc175237d400e0c483170f261a2c1844dbf8bfe51940558dbe9fa319fc34183049f731a04b424f818f1a37ea0e8c3e907d607427b2cc530b3231527b0c3cb0ee20fda7aac31319312b8610181f915c13d46166839f059e426a5a3c0c3168d1f3612e87cc9e831a2447f4f3d859a510a791c1690ac20c042af4e47878e3d52709c7730ac5380e9d393c708d644b26e9c9db06091a1e3438f408f370fc43cd96ca9a6b12f467e4ccb80e2327e021809a966f03140608b4a93c7019441b48bb917629244f1824b04ae438a524c8bb04b2093c87149e3a1ca094495748bb9176278c123825321c5278e98a8249221922ee96492b9049a43ba454c5df0bba310242bc6550c921dea3f7c20f042a198c32890c68f57177c2ee85db1c811c9e18387530ceb53cc7dc45f78036003c0a843f38c1e05840f34355a302073c92542a39b9a5a0cb4d423f8bee542c229421f9dba514477e4165a8a21f2a058c0b10f7220ec0e38111047e0b5c1e495612ace0a8c4f18e1b287651bca15813b0b76391c29283551e46332c93182c3051a09fc143826f0192033c1f988a928624f7c7b28001289615a401396170e4e19d43d5803900aa05cc908856b043e4a740f18869021a50440b24355847e20ec08881c701621ee41f882cb117508fe08880b1047e0fcc161423f822208fc42b83550fde20eca0782a3079a071c0588eb91c8e149459b837123ce29249b248578fde20eca0785251c8e0f34088823f0162071c1618eb9193e3c8c9b288571a6a484264fd7211b391fbe08882c4853705c411c8346847f327c0fb8be4822302c41f681112dd255a2088cdd301620fb441d83c3038e2cdc08882bd281e3d4411f8e470a4a3d848ef4111816220ec6e982bf0222186c69a829a82230fb41e181c70f721d7c2b482a9074e13ec01080130222501c0ec85fd01b10a6e41d80b107da374c14d81c707862cdc7468e0106e6335c62c8e5f1b9e3a0c3f7850d02c200048dd8525035e4baa3f7c7ef1b393806ad6937903b12cde3dc80f12c2e0a9ca9a8b370ff1215e3dc9617054e563442b4dd385360db4ab44dd1866e0aaa6a2c1c71a89355e0ee87809a8b17fc8014d35ab0e3162696c68d0ef933ce18c8dfe99cb1d4c3be8649296d17e62fc81de853702c441d83c320bd03ae14d80eb0cc9332e80c8e470a4a1c449ef4a499fa207dc4088c5a93c7278c0fb8a48991348743a0922298ff1cec39b921a98af033c09c81d88b6f0ce42db4c178eca048486a4b9f8022003c0764b958086025a5bed43f1e7a175a5a8c3511b9d03ae310802501d52c9e861825923a122568e391eb04ae430a440d1db238e092c8f5487d82ae1a34b8d444fa7ba5abc22747ef8432348a228c3ed078a429433f867d08a116de08a84fb8eb60b5218fc525233102c60588e948543184407284fa81630c64058416b87c2)))) (q (q (ReplayFast.packedGroup 6 0xba421e89670d76192435081e50b92173c81a858d0cda2aeca7a907f0e6a1b1448a891328fa548c4808fa100f20cbca698f73050a34b484254f583ca1ef43db87b92d1942de1d7881c95770a2472190350cda1a8420681e520fe1cd436f80a9122642dc8428751157620aa85bc1e51c8641fc054891528fa40d433689670c921eec1c887b7073e57447b994b300761e0ca9284bd1e0e0a1ca7a5045a03e096476b4e4385d241ea597c28921192b26128900892cf1a843c382e9087a10340f285c90b9e41ec81a858d0cda259c344868d20fe421439a86df0ea21b1448a8abb121d259e33681e50f7a1eec3dc820f0cca259c144907e92cf1cd436f896715922a943c4904485d354dc34185c10b9e0a24a9486d32c4e1aa4ba087e30abe59145978e4305d2411c85b90870a7e39e2721c6730ce2410a174c6df0b9210f42e786a90b1a1a4c20687b70f725dbc7fc908504120ba43a89089121e390c40f576f8ae23a12b22c5cf0b82157c2e4843d0b1a428481e907f2e360032597c5cf0b821a0c3f1855f2a6e0a24a9486d30d525d04349962729da103436f8b2f208640d47f690470ce208243fd87512c892cbe39b86df0d061b4c35486932c4e10343db87b90ce62cbc842908721123fe43a8881f0412243c721c40710ea593480b4b2f8e6e1a0c36986a90d26589c72190b720122cbc3fd95d7118a4094121964d849a5932721c7b70f7214fc75288af2a463b6438c8e430de63a02597c5c9087a173c2c680810f6e1ee485b90b91f0615c440f854103422cbc20381beae8307948209083213a42cc01886730ff622f4a3e95e1109242bcae88f7e995b12f43ec4c7b996632b438d8c7aaa6f54dcb96c4950db154de341843d0b9217042e78ec32a6e3b7c36986a90abe3b3c2c68ee32e3714fcb2bc5711cdd54de34187e38f761edcae894b30ef50ba63f187b70f72595a0f2c2e903c953b62e985c105123de427544e58ba61704272805f09c50796a9b94ed03ca5b16769905308d25c32a9bc1e529da54dc76384671d9d54de235847f209d53b60f280432a6e59e401994ed2e0a414aa76c1e52a6e00cc0219679044653b403582872d8a11747a180f91e155b16b829038acd709140c4553788ae02840f295372cd60ba4829566ba9da01b40f28f9b00de3fc40358f3507320e7cb35834d049e3246188834117be038c6485537a9da060c16b806d00de54dc233966b1ff23e84188824f01b959ae0f284570b82173cb82955f026a5404ba05537a9da01ac2e4806d00de01540f285c10f6e1ee41748f431ffa3e94b3582972a6e406c17b836f1de2207c3198aeeaa6f1a940c18311046e21dcadb81e32a6e41eab35cfa51ffa3d0c1cc85c90f7a1ee41cf85cf2cd61cac16186af06de0d2c84b8597203615e4189972cacd73e947fe8f43211e13d414c81e317f153b602184570135248e23c846120a51916827907b08c659aa0f2c45703ca332c32242458ba617040ae954509d107960f2976d2ede40e42e48415041e17043de85d3074a1a3ca9690970d0e3ff422b8135031200cc83d8923048a424a491c2d72ba20be47bb901b0c8f068449f424585ae173c3b094ed05ee406c046893e83cb5dbc22b847d08fe191c12286c304b209440f295df1fd9079620a843d0f7a174c1d285c90b82083c02881690d1e00ccb4f8189026a09bc343952d05ae1ac4257853b2e363fa4806900502ae021480489230ea20792122d0352d3e1ac4841969f0d260914b7f963b82ba41fa122c189095e05a41378915123e0914360c6df0e6a1bfa122c2450d7f05748374245848a41fa323d76f082a10f43de85d3074a17242e0820f0cce1b0433486872a5a5c6cba48399073e00ccb1d82f90686405c7aa90868c8b5db476986450d821afc66d4645aeda3b4cbac86470c8a5dbc761969f0d623b6c107868f0d0e3aec22b81350a761a4c01982d72eda3b4cbb98923123e54f449b89150d8e093c3b58ebf05f23b7a323c20f2ede3b0c34786871d760824b4f86b11db6172420a85c10f7a174c1d2952d1dc61a4c01982d708ae0144bb68ed32d8a3b2c12297731dae248c49086df29a2191c3a88edf2ba2055c75f8eaf049e0c4c1b181a31d9d5dceb4f86b11db60624257816904de5db476982451dae54f4042576faede11dc22b847319963b3abb8c2891dad5dbebb6976b1da6115c665576d841e1a0cb3f576b88ea41eabb4c7bd0f722672bb3c0590326500aac3d0932072425c7bb87512b0d5d9601884dc8d0f1ef43dd84150d0d5d8e48f8ef90df55d8676f855f1c455d7e3dd87b90d6e1e92215c04d08555d76ac18ea4a1ef1eec3dc90f6aeb7117414257599d965b1623c8eceac7719a433590a120e6091482e4d2d8f761edc6965595a8d257da8aac8432a4658ecaa14d2d85f234b2851d07b0ece3d0c02d8f772d8a210c0df915492931eec3dc87a50f4e15ac18792ee805315ac83d81ab08d2428c3b38029006200ac0168f4320723c2c7bb8073050e2524aca52efa5de550ab3fc7bd0f761054b3f5757895e5d5602482872ae95d4e0d2894caea30694a01574f8f7a174c1d285c90b82411c81684152a595d3633686692e930a2481e478f805611ac4a6818303561e3c07b80731e7d5d1e3dd87b70ef5067e0d5819f1ee55d16334894cae7f00ac0168eeeae7b01cc3c7573b88d6) (q (ReplayFast.packedGroup 6 0xe441cf8f7703770c1c16e8c8680eb0cbc174843d03ca1eec3db8315093a01d481c8ed300ba16a434695d129663ddc3c1855d0342150417c81bb2d42406c84b824d293a3ff22d4c2e900ea40e418a832f087a12740f285c10b9e157c711909280eb1a6418a832f03ca01d476182511fda24041449041207a02a448995230ff656a4823949d1f2d01d62d4869905d20cbc21e8315093a1eec3db87af00ea1a34ae882f929661e0a03ac289065e173c2e0855f0d320ba421e8315093a07943dc807521423b5c29f8251152e3a947139001115e2404a91909d0e323b6203ac32f0b9e17042af82e9062a10f424e807512b22b2476f495983ca174c2e087b70a7e38944ac86f50de633fc55d8e0c80eb0cbc2e785c10abe0ba421e849d03ca240403a8edb1dbe54f44acc53f1c4101d62e785c10abe07944ac90af01522454489947d2a465be442a8f1500ea3d4a4acc1e51c451ebe75f828904a241147f487af204a2a5c39a890120451ebe0f285d30b821a34ae88f0929663da427587af1df516a6174832f087a0c5424e81e50ba6170412c8ec32ee20a242d4868d2ba23c24a598eaf09d63a9c3d7c541097a38322d4cec3087a12742e085cf2ec10c563f1831486c3068c2b8946d2d410c56021832f05d207943dd83910b821ee41cf85cf0abe0c5481c90930cee10ac80d85a91f4a1bfc1838f772b0e08a442481a3160a0b7432488b51f9e15ac3d794d1061e08141b046ff80da1a960d68b948b53406c29f88eb0d4a1a747fe94e5211d10ae33b81e52ef23ddc42488b529523be47d285730b510c5619785cf0b82157c02181e50d32594c18a9043085656a47d88fcb062a0cbc0f286990b9e17042af9653208610acad48fb1008640941279009293a0a24a7290a10a7a1bfc857442b83ca22f4461947d123621247c19779204a093c804828929ca428405490ae862b0cbc2e785c10abe10f42e483151cfa10ac0aa85730b1e3bac19781e50d3256a4461891b0b9e10f42e481550b1e1eec1cc87b9073e0d043d786af12b2093c81180a90512407a4accfe91fda14fc475442b9cfa0c5419785cf0b82157c0218391073e10ac4ac8e4300da2ebc7f48097035a0c1ca038f6704460b741438b85039e3bda5d7c06d0086174c1c885c1073e093c8088289203e025c0d683071ed2501c111828709d63bec25e81cf175d390e7c8824f1f252566021832f03ca1ef43dc8ea31df2390cbbc8f5f115a51f448a80a912b23eb277cc0431f953a8e7e58f96885714fc2a18f971fda3db412781ad0856404273ec3152ca60cbc2e785c10abe079473e8ea30a7e150c8238f971eda534c0d8842a9d470c5473e85c9087a0cbc2e7858d0b82157c0218ea32cae3f2c7da4ea38b9210f42e7858d0b82157c77c8e6f049e15c48064e7d865e173c34c85c10abe0794ad488c1116e39f429f8f209cfb411c7f68751063a563218ac32f2ca61a642e785c10abe079473e8ea32b52230445b8f210a7e150c8238f6d0ea25634187831520aa404432489669e4315cc2e4843d0b9e16347374ea38b9210f419785cf0b82157cb298e7d0b1a010c7518fcb1f6a15c4775c7b71d1239bc3b2853f0a86366417b8f6c9d47172421e832f0b9e17042af96531cfa16340f2828929ca3bacb2288c3123602a47514ef98b9210f42e7858d204e5c6c8084eeb865e172421e85cf0b1a17042af804305125394b22853d0dfe3a8e859971b20811bfeb29804303ca0e441cf80a90e6a215436f8915123e3a8c0d683070452088c324826f050e002c37f8eeb097a3cc2751c399073e0d1479082ad1e5d39f634c832f03ca1adca4e8e7d2b5253940058fad10aa3c8273ec32f0d320794461891b0d8a3a8c77c97490a7e39f277cc6990e6a39f429f94e520813a8ea4e8e430e6a53947d64e7d8322473a721c2891f5123ae0cb91ce865f07941978e7d2e82390c81a9017210e23ac12c824f1d9e3fe435b828929ca002c83f90831e8a3cfa475d017210e3a8c3358699087a1eec3d885c90f72173cb6a89151226246ca3e87312a46571cbad88eb1ee63b3cbb3977c940f281c77c8cccaecf01a442680e92a863e84187856b02f9591e4018cdaa9b31edc81494d9203d32ce25e8cbc91d71a6401896472ece5c5476c95250a56182c25285e111d527fea9187310f7a1eec3dc89ff1966199435b86af1fda41043ef871f064532b62e985c90b82173c1448cacaf0307e457a577f8f761ee435b83310f4d39f619782e9087a07943dd85c90b821ee42e7907b206a421c34c8d2d0abe421473e8f7312ce19243d295630f4d39f621e87bb0b9e1ee42e48ca91ff201a41428547115e1cc4a9187df2a8615ac96d87a921060c3c11b871f0e3a39f2bbecca91ff15dee6588ca70eca3212bbcc04305ee06ccb2ad655029d5dde1288caeaeeb07943625773922a02a2656d07f1e1232b2ba0d0850fc71a343f1432f865e5a360f282eaaa6f1edc3dc881ca9eb0d0c126951ea9a73fb4a699010a9af1cc44899618865f0cbc174843d03ca1ee483d90352106127402194d72a0242143a8945712ce08a47b982d71271535e33681e50f7a1ee480b94d32c5e3fe2a69c06912892c0e7fe878707320e7c80d8343049a0c4c64b4abb850e13aa480c7bd0f7258ba197ce43065e24024b3c04d160524063dc94d721110cbe72187870e2e) (ReplayFast.packedGroup 6 0x3dc42a38285037622d449b876908431bcc37a8d0a857301d4825976d20d60124113868d00be41bc272874705710c56378882a857341cc81885c10f6e173c833855f0a7e32dc63886f919a106ee3368285127251f4320957280eb01d427281bb05720c54210906b0d3a41cc55d84f10e663c0c02495ad044e1d1c17b8f712eb622bca9181e50f725d5479d88550f13515c83847478092089cad68391073e4054a7982591d961ebc1bf473380ea13940dd82b9062a1084835869d157613c4837866d0d3207943de87b90b5251f448a873326f20bdc80a824f1fea02a4b1790708e6719b42d4947d122a12f483985c10f6e173c7b885670a8e341472086f50d8913c613782b900ea0c54210906b0cda079483784f120e21b7c39a82871e0612f437fcfb30b5113c618a807509e21bbe1438f0289e30c5403a842120d606ec21e87bd0f7258bc7fa82511d9613c407c8f3a8d3b19b40f287bd0f721a3455d8f0920de3c0c25e85a911662484377826f0d8241c4b178ff504a2093c34e46ef8d1a089c7588043202a0964765469d9d96540480a442180ea139455d8683062a0ae403a84e503ca1ef43dd820f20de1084838869d0dbe1bbc33286a90d5a41d47fa86ff1ef23c0a37fc2090ce610343dc84bd0b5222bca91882b2a861e2472846ef862a01d4837842120e21b7c15c86730d0613940f287b9002e49f41378f091e0612f42d48a7f14d222cc38c90c488431ef435387b90e510c563de87b9062a5c6418a82b9084212d425b807509ca1ee455d8f0f28ae3c22210c315057201d42728421157642343dc86ef05661cba377c9011ffa19cc0f287b91e86515c42e8f09117a3c2ca3e85a8884301d4272843d03ca108418a890100ea139455d81bb0f6e1ee43a18747200242ac127814b203d15762728aba862b0c5403a82b909ca157484786831576427433981e51e123c442d488af2a461a0c7848f110ba617242e085cf0dde03eca6146ef8d06079411a900500d2420cb0d96612165157615c831500ea139455d909d096a10f40f286bd0e86108624b8e0e862b01d415c84e509de108418a8abb211a1cf471a807509ca0ae421e842109de079418a8abb211a1cf470b849b0b8212dc787804908570a1c1bf8223287a036a210c4ef0f7a1eec107868308561a0c27781e50f7a1eec3db86ad0e160c5480087df117a51f47848f0f006e12dc21095250a7619dc3bd90a0862b12d439c8e34857301d427287bd0f6e0ae481c8683062a1c2c81e4315857240e403a90310f7a1ee418a87392e32410218ac0752062157482084ef0629157615c90390d0601d481884e50f7a1eec10786a70cca157477f84b914e5157615c8f7920710c5615c90390d0601d481884e51c6a12e418a442b9516199218acf091dfd0ae603a903109ca079434c82b91e620c54461891b1576552c81e42b988561a6435e81bb00ea10f40f287b909e23b0c24d805d04a2504c7f688c305720ab448d90411a7a387438d974d0d8913c6021806b092e026a215c075206213bc27890412c2e3cc2197c73320810c5603184f1282506ee03a81bb09ca1ef43db83152dea40f218ac075037640c427281e50f6e0c546588ca50df212e463682871dfd0c56215868300ea06ec81887bd0f76083c66d873920821a9cb9a8664837701d4272832f062a1574341832f0376047403a84e50dde52ccba346ef823a17043db85cf0ace41cc2a38cbd19a21bcc666455d865e06ec01d811d00ea13940f285c10f6e173c2ae868d0ace1bbc34c86ff20e6151c6688cb70de6505237fc4dd28d22562377d06b212612d42a38cb68abb0cbc33981bb007601d4272840d03ca1ef43dd87b70f72083c2ae906b096a32fc5018a011982549465d86ef0cca22bc39c86930e62423c415953f0d5e3ff484b878b0ff91576197807509ca157425a874319751576197867300ea07947848f0313fe16a2197c07509ca1ef43db832f2dea41ba197c7e303760474a598075087a079419786bd092e329c2a0854721090cbe0dd811d296601d4272843d03ca0cbc2ae8547194e125c37f8abb8f7a1edcb7a432f896e32dc2a390a1065e471484949ffa8fa2454b0c49598d321d0ca06455da142017c78a4315896a32f20ddc1bb00ea13942ae831512b23c0c02680bb196641ba4acc07500be41bc03a84e5087a07943db8f09050e1a0c24d8cb1194a1be463643158aba06ec026807509ca0c547818287044605fc3d7c13b01b50c562ae80750376070483784bd062916a601b972a8abb06ec18a84b5096e16a42ae46ff8d063c2478745a9809a1a0c78480bb1e1d1576b46842b80ea10f424b437f850e05fa197d0af09de32d218ac07505d106ee03a8f7103760ba62728cbc837712d425b8f7b00be3bba03ac7e3062a1a6403a832f05d210f40f287bb0b821edc3dc85cf041e157cb29837f20861b2c48989192a465344ad48f970376150c7b686ff093a3b0cbbd87fb2e2a0b5c17b90470ad6167480889ff06c6192496a41bba086173c2e0855f03ca0e441cf8ca7093a010c37f8f6d1f9606ec808437f862a01d4197837f0d320794215853f0a823b7c7c186ff2a263ec448995232b5110ae2e785c10abe01d4667431580ea0cbc174843d03ca17242e085cf20721f8c2af90930a7e329c24e842b062a1bfc2c78fa50ae6332218ad01b2126))) (q (ReplayFast.packedGroup 6 0x1a0c10687bd0f76083c332832d0d0601d481694ed1e12280c25e8f00865b1a0c03a824d1fe208d47848f3501ee3c02149d01307320e7c35486ad20c253d47f84057814e5db402b8293203609347fe976d05620ab407e8f42852703bc106976d014e5da484786df207219cc696909320f63a9429f88b3116a248449b80bd21321cdc3e086fb0dfa1da425e826f05ae56b478540bd8f6e1ee40a54057814e5db481c80ef041a079402b8d2d212640e42e087b70f72173c83d855f0a7e329c66887c12132101c66688230de6147c65b4057806219ccbb681e52036015c7fe805b20f63ba43cb8845212651f434695d10b522124784915e80af5db480d81e5041e0ac434382ad0d1a3d0c84980570f2e41ea053c0750526029c81697692081029e14980ef017a0cc4106832d0e8219a403a81e50b821edc3dc85cf1d8e416c83180431202413c7f89683014e404c69684071f96157c4118f9b2ef2187c0c88fcf1edd029e25d893102c63e6c0538f6e865b01d40f285c10b9e0cb4198905b2026413c25d863b122a51f44568f6f2ba241742af853f199912ee12784ba865b0cb4198c1bb2ed23b6a196c20d0cd201d40f28ec7065a51f448a86c50d2e5a0c3a79060817b0a4c0778075017a0cc482d44bb92023fc2198c031041a19a403a81e50f7a1ee44808ff12d06094402d83312026251483086af0e560a5c4a781ab209d0cc603a81e51a5a4174110904e817b00c414980ef041a07943db87b9097634b4bb490af06621d0485a84072106208c0d3861f01790cc619890050d3613c2198d697066242cc34b84f1952e420a08fc25100b6047a25dc415052603bc106866903ca1ef43dd85c10b9e083cbb4902309e21994346855f04b207948419023035600c410787bb0f7a105433484f10cca1a3485780bd0c3e14fc3db87b909761d0485a822119a21a6c37a9005104631c415e82b089e31ae435a90052e2242ca25dd08303ca1ef43dd820f09761a34ae886651efe1a4c97944bba1065d74857429381de13c438986f10d2a083439a86ef0e6651f43a3820d0cd201d40f2820f0f120964364891312361cc4ae3829320861a34343974f2c9a3fb2149c66903ca00c42d48293097642143468cac897707940188293095e09640d588ad1dd2500c02b84bb1e2a5d547a944bb841e1a34ae884ba8f13404480b9025115a57447b4474781de083427887350d2a1bc4377873328fa1b7c3a390111d4a405a3a3c6690f6e096467087610b9e17042af8a0b140d1cce34a87350cd20794ab946ef841a19a40f295731d86083433481e50b82173ca3e89350b523a9c1438f092b5a1a3476782d71dbe14fc3b4855f0ddd13c638986f10d2a083439a866903ca1ccc48a891328fa1cc469684f10e8e3b0c76f85a9050a3a9c3c48eae8e8f34b4a3e820d0cd207943a384231fda40242d482851dee3d9c3c4c2872b091d1e106871728fa1e2c69686950cd207943c487910412094402d8a992da60c3c3a347919fda3ca42d480772aee3bda3c5c66903ca0e8c1cc829705762a647f685a900623bdcbab82928f1319a48048789052e2a623c4d0431ea616a403b95771e291d1e14b86950dbe43dca3e86690e8e1d44507890e8e8f411c7ab85a900ee55dc78c4733841a19a4bba47138de21a5410687350cd201d40f2902d1d8e1c4ca1c81e50b523c0414388992b5a417417b82851edd1c4e01886950e6a19a40f2901304b2503448a891b28fa571c2d482931e0212bcbaa8f3500ae5d42378c20d0e6a19a403a81e50b82173c0dd902d209e02a448a947d126a16a44568f011ede0a1cae895ad1e46417416b853f0ed21bbe20f86f91a311a76a3e97728c83010c38b81e507460e6464f8fdd1fe23cd415d82991a7a038c5fb44f18b92173c4ad44bb8d0e3d9a196c075205a07942e085cf2a0241741428f6f0abe5de2106c075041a0a2482b42b9ae32416a106d76d165e1ef43dc899d051240f484e869503763b5c018820d207a079483f82210fc64282110d5e128d2544a106c28903763b5c01881e50f7a1eec107904504a2400435c96970dd621f418783311f524284006907f0aea56820ddc48b199503be27280ef157641ba077c1bb206201d4825976d20d619b40f286ef01de405403a904b2eda41ac0dd90310cda07943de87b90d6219043958287055e3c0c7fa95950b5103be03a904b2eda41ac15c9073037609bc8188ea103ca1ec41108ff52d2e01f4187833120ea03bc8e6907081df1a5c3a8866d08161b7c39a80a90f22245448987e70fca247ca3e890f12761b0437e820b000a08343ca84b109761f0c07796d6844301d482582b920e606ec818832d04421a7427846efa0e21bbc054469daeda41ac33681e50d3a1bbe48a947d0b521bba34ed5f704a23b2c03891b689e30cb4bb6906b03ca1ee47b8828528fa24540548788865b5db4835869b041219b4205841503ca1ef42e987bb074a17242e0820f2a5a259c33290751ee21ac43a88285065a41c215cc07520965db4835841520621ef43dd820f0d1a574434386651ee21a4c6968ff5202a093c0b19066837713940dd8f0309e20ae4837464184b2093c76594e51fe913c63de87b70e250ae681887b7097a393c81884bd1a161bd472641bb80ea412cbb6906b206213940f2805f009256b4837822705ae1a3483982b905ee) (q (ReplayFast.packedGroup 6 0x91600280572c7503fe1228105000a1a3c2e085cf2a0203fa196c105000a0ba624394be8573015c002815d20ae15c4006424589fe021400241bb8ea2586caab876a8063041402b80050062124c0dd420d800a121c66541bb82ba4232082c057000a55140ae8ed7020a3c3a08fc78d19c503be421956122a9015e02b84ff000a5a7cb359545048a03bc249976d0d4e3b1c7538edb09721ce42778e3481df13fc2e485c10c62001427f82450f6e1ee440e80ef00fb14047464057810213fc002803305ae5a7cb3582452b72047c02b8739014e127c358807c814f1a9c35486ad2166420c811900500eb06ac49f4057800a13fc12295b9023e5514b3580752d3e1a3c20985c90b82083c053976d0d4e18c402b40a781021ef42e983a50b92170424f86872a5a2c0c84b407589fe17242e08631000a551400285c10ba6020427f86bd0e861bb43db87b909d256e408f881d00ea42b4053411f800a1a3c02885c10b9e5d0a07fc9670ac503be3a187452131029e3db87b919be337466a8cbb100a12e478d4085848a56e203ec7430e72423a02bc7b90f6e207403a8f1b00ae12e471a40758f6e1ee474c94052a0d015e85a84ef20c500c627f966b000b015c27f8005010200c4bb680750942577a03ac07500625db4002805709fe139407f81051e865d54785407580ea001402b84ff09ca07943de87b90e8619a403e8fed04a23bb408f8913052e1cc404284b91dfe3c24baa86491e62108c197408580ae13fc174407d80ae01d43a1800509fe13940f284b52eca51f448a8eed00fa09647f48d2d041901f60f2800500ea015c3a195832ec901d6196805700ea40f425b8f0f000a13fc27280ff2eaa3d1a03ac005010200c4bb6805709fe1284018976d000a015c27f84e503ca329455d908d04a2577c800403180ae13fc272807500622aec82b403180ea40b4018905300ae13fc0028081093613940f287bd0f7212d4bb28ca528fa094448a8ff12c5e02a482d4031800a01d4816803100ae13fc27281e5041e1a0c19690570ce612d4a9288b31242029c137808500fa416a042c7390109029e03a902d00ae0cb482b84b5000a00c40f286732a4a22bc398868308161ef43dd820f260e49f400b86650d521ab419890611fe24174b2682f9202501f63de87bb0d4e29dc3324005800a01d4bb68ec715b609bc816868300ae13fc27281e50f7a1ee41078abb1e12415c7808673096a16a4459892100fa1ce415c407d8f7a1eec042905b0d4e29cc332400580ae01d40028ec701de041c780400580ae13fc272800500fa029c55d8ed6814f0cb40538f0f01df010c02b84ff09ca170421540a781de06ec196907f041e1eec3de8415213a1ac4332868d214214fc053805709fe139425b8e3e865b015c27f855c837710543de87bb041e40f482086890d621992077c05709fe13940778abb207903be0f2869500ae1cf433686c5122a51f497680710086105427f84e5041e2aec1c885c11e1e03bc0808f46814f17042e794b32ba2157a03ec00500ae13fc2728abb2119001620a805709fe13943de87bb0b82173c107800500fa029c81c908f096a1ac4332868d212641ec2af853f20f613fc2e485c10c62188c71d40a7814e410410787bb0f7a105435886650d1a410c02b87430cd201c40f285c10b9e40d42af94e51fda1a6c3628919295206ec808824f12623e5c352901107220e7c7b694f305ba559a0ddc05703ca5de47b686230a8606742d640a780ae01c427f84e50b82173c10784b503761a1c346855f239a42bc0539082837706ec02b84ff09ca04040838f4f2eaa3c420ddc057096a1d0c334841509fe13943de87bb041e1ac4332868d0376083680485c10b9e157c7fc853f1c7906ee02b84ff09ca1a6c0dd824f197906ee10787bb0f7a105435886650d1a015c0f281bb2872546a0ddc1e5007650e40f2841f0a7606ec29f8f832ef21e220ddd0172ef23dca03ec005082a015c0f287bd0f76083c7698edb1d861ac4332868d1dbe01f4aa5891528fa5a54767407d9da61a6c75d807d2399001602b81e5000a3b4c761869503763a9c19692ec8377015c76184b509fe1394baa8eab09e638da077c0ab2ab6025c013812d280d0016077869500ae1ce436f84ff09ca079400280a9122624940dd8f312eaa041c77f41bb89e61c8c14b829905623fb2002c1e500ae083434680ef0d2a06ec0f28057000a12ec2e785c10abe12d433480430e7213fc272839f123e51f404292ed115a09bc78a8f8304460dfcbbc8ec101b512ee34e9694800b015c25a86950cd207948428005083e0cb6a3e81ba800b12d420586950cd21ce436f81e501522454a3e9763000a1372106c0ef0086089c1438043044e09bc334805703ca083477f84b9050b02a448b86c0841b010c113826f0d2a19a402b81e5096a1b0448f81bb922a552a077c04300ae1ce436f81e5207219cc25a80ef044e3c2413786ff1e1503be346909300ae40e425a84ff09ca17042e7907b0abe029e29f8e3e80af01d407780a700ae083482981bb1da50836341976d1d8e1254484864120b5015e05380ef041a01d40f28057205a414c20586730d060cb4aeb8d2d1ede417414288af0da60cc634986a70d521ab482d90611fe21b7c3a8820910550cb603a8399073e404c19686a90d5a41847f88343049a3d52196c0752026) (ReplayFast.packedGroup 6 0xd8435b8ee281df029c014802d028e07943db87b91c5638c46578e2f2a6e09644028ee6814f00a4002803300560be402881e50b920e641cf8491193e332c04d813500da32bcb1483411c8638a46d98161186100a60a38105000a01440f285c90f6e1ee40148491041a026c09a806d1c5638c471796292a6e2014714906300bb15cc7db4029805a0414002803300560be4ae882d72d3e1a3c20981e50f7a174c1d285c90b82083c014805d2eda1a1ca968f771da63ff4323909680bb3b1c829848f052500a60028029026a56e424784d5014d00a60168105000a00cc01582f92ba25a7c34982d703ca14ec475805d091e3ddc7698fa506c2425c35786b7211e3ff41268029214501760168147000a5a7c0f287b70f7238ac7188caf1c5e2014a9b90990d5a4252016c105000a00cc01582f92ba25a7c0f28f6900ba3afc01681a120365db435486ad091e0a4c81396f1026a14ecb50405d820a0014019802b05f25a7c349805103ca12440508ccb013604d40c1901300da14ec8e78f92805b0014019802b05f21a3c0f2820f1d7e00b4809868709065ddc7f4402d80565744002803305f23da475f802d020a0684347841303ca1ef43dd805d01de409c3fd96a1118a230c29d884b123656e4276809109a63fa4822953f0152408a077c02b2ba2001401982f91ed20414b4f81e50f7203ba0a3c105000a00cc01582f92ba25a7c0f296510a76051c0c48491091e120c55d818b1ed2407c80d8ebf202600b40d0805d2d4205dc813418b8a76187c16b818b048a3abc7638ed703460d842d68ee311ea1abc48d80a91db509160cf8259032750dc580418b9eee3b4c82981a3005a0174b5085ad212e23dc35b884b1dd23ff2077c6b71fd213b412880ee828f17242e083af0c65041600281e5020a051c28f84d3075e41fc36c908920f61d047164147805657447b9800500660be480b81890922123c241818a820b00ac0028033020a1d84018816903ca051c292418b9d9e41ec8278abb033e00b412c974520fd051e0a387b70f7210a45d48e2b1c6238bc303880506ed0416002803300560be4ae887bb07221edc1cf86748057001434785c10f6e1ee42e7802b12ce158c09a96512b72124424784d509a6029c0c5908520fe2074082908883170014019816904de00ac34789670b82173c2b19651026a124424795b9095e135426980a709065a7c20981e503163b7cbb887b70f7220740828ee683175cfc3de87bb0316428482e8f830cd206844a68251201254fc14290ae83175cfc16b866b02063bbc7808543034201740dd894d1e32094435b8ef6820b1d04b5b40a7ae423b4a015c0052d3e1a4c01982d70d1e104c0f280a7026a5944adc8491091e120c26a8105203641ec7698f0b035600ac0c58ffd049a3ba44a78847052e534422182c28317414c83d87bd0f7617243db87b90b9e54fc35b908f0b1a425c40e8571018e4262082c00502d2029cadc8135095e120c248965104de5a7c347841303ca1ef43dd85c90b9e041475f8ecf1d8e5dc40c5824f1d7654fc35b8edb0b1a3b8ca9e976e83173b7c3358ecf0d2617242e796d503162454357891f0d823b6a082c005014e56e426a84d3026a120cb28969f03ca041412c8193210a413c783866b00565d4a0c9c1e5000a5a7c0539651026a120cadc84d509a6041412c85c90b9e062c35787b70f7220746628ce319c2336cb2387192169062e2c68ccf19a6166466b41058b921edc3dc85cf202e404c77d901f005605dc813858d103a15c481487411d09029e002969f0d2600cc16b81e50a76029c248848f0906041475f901b202e4094809866b00ba06ec81386b71fd2094448589132a465cecad48f9282ef1a4c35786b720463fa405482512e765cbc7c94105800a029c241848f09220e44019839f060e04dc0a1853b2d3e1a4c0f281050d5e1adcaa2817703163b7c7678ec71db63aec33588eb049e1d9c759973d1d55062e12c86b7160206ac0c99085209e3fe47838fa10cd61e3a0bbc0052d3e1adc83d8ed31ffa06ac1268b00820b00140538483091e12440198391073e0c1c0a181050b92173c2c6907b1da6414c84b81ab0ae22cd2082c0050066029c214848309220e441cf8307028614ec0828259034a2c02082c5c90b9e1634002969f0d2600cc16b87b72ee23b7c7718ecf1d8e19a43a8840d0ae21dac7228aa71d120c5449940a7800a00cc1c8839f060e050c0f287b70f7206240c580a1014e04140bb8caf1c5e0964ae990b7215905de81287b70f7242dca6c40a7800a00cc1c8839f060e050c0b4818b014214ecb4f869305ae0794bb686a70d521ab40538ebf2026407c80b9023204e3fa420686df0ff6082445e90250ce21d4448740a7873e0e6435486ad06861ee412280a702ee323457c8c7b06ae0af464e42458b92173c2c68ebb1dc63b1c76783130ae236ba0bbc6ad0d520a4c126805d1ff240340d596a0820b0e441cf83070286406c83d8ed303562c9207fc0a90d7d015e29d8084806300c402b80052d3e03fc08286b705723314002969f020a1abc35a805702ba415c277909c820b0014b4f81e50b92173c122810519a632bc224858c820b0914002810500ae13fc2e485cf065a59ac0ae848720ae42742c68176865b03fc0188057000a5a7c35982b982ba4004127901e848b09142b5832d0571)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c469a4443a15641dc0028fe50746174c1c885c109d23c6c14a84b904e233f2215c52d0abd108e3dc881e883f086413b44198af242ea20bc6190ad90dfe1f4837e882b0da4a6f44138c0e3b721d7c8170ebd0dfe1b4828a864f40ec12482572675005e00b8327156d0dde1b796bc86eb0f944af436187da1fe21abc1b10b250cc68cc810322610cbe25b91a282cb0594b70432d921a2684b99432986f23bf2193c1f913dd0c56165954685f30da420442938bea050c2b3428987a207820c9c3bf0325091677e86f312a6234426141bb876e2104756419385960da4183418b85960da41f4834082fb172c3194147828e430407e915a828f040c07c90ca818f12942828576812f03e407e90be80c743240819158804b519c5598a08802f005c32786570da5007e30b858c802f0a4c031865d0c9e105400b8413004a125c28f80c70e162b0400f8097147e2954379808303161ee40a3817d0be6035c18a89908317020c521865d0cae1ca452b871927fa42740be40978a3e1974327870b09fe025c0c58193151e06ecb40419387b60ec410081f703fa064c534899b12f63bf47e48957144e281441f967283270ec438c832713a5062e56b8a7f152a0ec42f386f3094a3bf478b81fd12a6286c4dd88d11ada165204bc51f0f7223840a3817d0be6025a00fc063082a104c24b851f018e2b0432e864f0e16195c00f8025048a071c2f981470e5203b40c988030315091612286cf1399091640881fd1369031e5608e1500c6031c0c9880b14a1031e70a8063018e064e52b81f713f5031e03181930e32031a0c9ca4303ee2762063c65d0826105424b86571c2a1ca42f887b709fe018c00f84170832009447085d702fa1804076922f018e290c07189cc818f0f6c14487ed2d362584376945280c7018c2f98244812f007c01280ed012e27d40f589b4812f005c01280d703261bcc4e981eb132d018e03180c70cba193c04b8ba70e1e3ae4122c9ef03d626ba04bc02500c618cc00f80c701da1864a0d865d0c9e1c2c04b818b1582200c569418b95ae27d45628a8f0e32038c644409780c618cc30c80c70c6e025c56b89f5158a06ec54783e72a41025e063802500c618cc00f809701da186430b861f0315064e8d880f92451062e32e864f0e16064c32b84150cc21e94122818b158109169bd93c527d648a400681a91f29031e03186370a3e0a4a031c193082a104c03183af092e0baa031c193082a104c063881b0cba193c38588191002195c27f862b0c5a018c0be81c7010606ec17c82bd0e5a09144f481eb135106ee27f8ac5037629ea031c62d0c56206c40c8801012e018a17cc2f914e61be450b42f98de61bd4509406389fe1974327870b0cae007c012872901da018c5608245804a007c0768417083206ec4e98a6914fe038cb8e41bb8de62a3c56b89f5094a1c641f380e3290d018e002841508263d1c82b903d1fb6423484e901f00c613d412a8ee0812f064c20a8413012e031e24b8a60812f193c20a80170cc2104c012840707f61004149849d0a3e025c7e5836f06da06cc17c9607048a1e0401481bb0c66501c30c80c683770be401285bb0be615a4063d237135e2b0432e86570e52031c06181eb13a5031e32e864f0e16105406381bb065246548da857123410ca63a087372349031e8b2919d001a46c48c891ab0ae6031a18ac0c32361025e20a801f002e104c04b849c85f3105420c82b98c2e163a149c19314c10a260fe81f7130d0a162f98632848b104c20c91d8841b15e48b14193802e007c22b809b082610540c981e508ae195c32786d083cb4294234847f08ea4e1a0d0c45b08ce44720c9c413082a115c32b864f0326431c36891328327193c32b8457082a068422d8192837729bc55286f315590686327865708ae104c88d8415222e119c368911c833f11cc892419388e61b44892418b8de629da0bec417083218ac31685d682ef0dac80c415d8bd6599cb9b41478f721864a1f4127839e066c093410586520dd207fc6490ca61c3a077c679007a5454af640e98cde1b22054c3bb0dea177c3e540a798aa166c629408597ce1b0c62f405789a61a1418b85590aaa1f3ca00862b0a4100c637096ad0e1500b666b8e8d0d8638aa015c03d2dad00a62f8942c800b00140148057005200c4016901520ce0014b4f869300660b5c0f285c907320e7c2e7802b20d65db435486ad209641d42c683432d9e23acb5083611f3a06ac7b8817d1d9500ae0148031005a405483380052d3e079401595d11ee2068c04290710d621acc357904b2d9e5a8483a4085806200a4833802d202a00acae88f710346001401982d703ca55140ae8f0320de02a448a94c5039e049a015c0290062419c002969f00660b5c0f290730cd600ac83880ff006200a40f280052d3e00cc16b906720e619ac1c8802d073e0c1c35e90150d26245448989352a461dac3a890750d6a1adc8258ff52d9e23ac12780e92a863e74187856b02fa127cb35402d80520014019868f0b82173c17c89670ac60212015c6b10d661abc82596cf037641d2014c00501de0a2424180a7005200b40a38105000a00cc01582f92ba25a7c0f287bb07221edc1cf86750d260b5c3db87b90a7605dc66b8ce319c220140c5819f0325062e7578ed71dce068cafc882112320fd4617417784b2093c7578ec71d76) (ReplayFast.packedGroup 6 0x3a67bb80051fae0e8c1c880452e12017484684d51e160a540e7827116d902f683d9053000a3f5c80d83910b920e641cf85cf1f4a163c0dc82eb0ae6010422d842520720d047fe94c906220c1484982db1add027607e81031e863c2c18686490145024605e802a80cf0014337866b1fc10186bac847d08fe419a02ec5c10b9e1b3202cc05900ba356438c8d5a80bb1c7c38e8e8680b3396c6a5871b1cad00ae0028fe50056418c02c909900ce12dc7c48061209219ec844845b109222bca91805d201e01a4aa1961b0ad6024485d405d81de00ac83180592132019c84484b71f1200147f28061209219ec22d8849115e548c04e8ee70a82173c2e08561056a01743a78fb70832387a04ec0051fca09243fd900f2efe42ea030c0170056418c02c909900ce03bc340945d21761a8425b8f89000a3f943de87bb0b92173c844858d0ae203a40308a5b11821994adb86ad201e09240348ee7008a02747db831d2d6103a68448059213200ac831846908c23b9cb96907680cf016484c802b01de17242e78067213e558c0484067805617242e7858d00ce334a048c7bb0f721aa43d240678056418c657843f198901762e485cf00b90186aa18445201e019c15a8fb680bb0ad4bbf859680b300ac83185c90b9e4224233809101de00147f280590496095c807874f1dcd016601590632112119c07787b92efe403c4a4864900b21ea4187833300ba4bba02cc02b20c6018485a908908ce00147f2869901de17242e7856b0b1e550c0a68059005e3b9a030c02b20c642243dd85c90f72173c030900f195200ac831908908ce17242e78091a1761634991406188ce00147f2866f049601a403090bb2e1657acb0d4061800a3f94125846709b901660028fe50f7a1edc45e88c310d6246c47e80e904de1cd438690aa805700147f2802b00b2426412581aa80b300ac25b8f89000a3f941c885c1073e173c35586d721720c2c16f80592092159c2a38d9480b3005c7c480051fca42e416f839f07220c2c3de87bb0b82173c34086652112158c2a18a288057422402c90bb0b920e641cf85cf00c241240158fb70b2215d46e4900f06960c746d7847308ea42644518ee68057018402c90bb00562bfc84c402b800a3f94824867b007a03bc3dd87b70d2e11cc11081632a2642e47c4891505f6043c0d7947d113600ac023853b1622126a030c05901de018435c86ab213202440f0847f032a3b9a0f0c05900c21ae43558091201e0d240f08ee6812342ec80785c907320e7c2e78fb70b220d2c2ba831d1b95018602c90bb000a3f942e485cf0122426433780612e16244c39883531f6e1644aea8dc9201d0d4e02c809100c203bc0f08ee706921bac8074349800a3f9485d90990cde5c2c017891b2b8e016c57b41e181de0656022809c80c3016485d809121321a5c07785c90b9e11fc23c8ee720ee01c445f9709061a10dc85a90ab1eb61644b7f96bf1226403c398829900c208ca048c7bd0f761a0431094a280b30bac02c909921121ad41a487bd0f7601c43108ee70d0211d482440598d6a01649748ee680b30bd47db80ef211200147f2802f04ae01640ca847f0122210c398977f21ee403c18796908357577c80740efa052078477383f301de42640d58443000a12e47f241aba17603bc84c83f303c23b9c81480051fca06ac8319697205200147f28ee704a63d5480741ab8cde094c017846b155e568c6d9835314b903be81480051fca0784773825307220e7c84481ab08be42ec25e90b9060a0b6c3a88d81145a24fc0778469201e412483186810d0d12f600b845f217607847739029211206ac0028fe504a600bc3de87bb0cfe12f4332967f0d5a418cb80900e897b117c85d81e11dce40a484481ab07e600147f28211201e0c4c49f8a3305b211d47c494c92091117e84f83f383c23b9c25e909907e6084422f90630d0e00147f29029005e094c18784e5110e42e43459559209113960f08ee7205206ac84444bd87e6084422f90630d0e40a40028fe503c23b9c129802f0cfe1a0485c904915f621bca5e8ea52111117e00b83f304221ef43dd84bd21321ab422f8664897b00147f281e11dce40a425cc1a5155d0fce1879029000a3f940f08ee704a60e641cf900f06860d0417a90630ffa0fcc43c445fa05200147f281e11dce094c1c8839f0cfe1a047e890b908be0b6c6424443a1ee418a1f9d5c707e642220f0c4b9201e110c8148399073e0784035806d1eb632447db41e1888640a40028fe5072217041cf963103c2026a25cc443205200147f283910b820e7cafe842503c33c6c0208f890606078416c81cf16b5110e2219029000a3f941d185d3072217041cf84b72162091c7c48303201e0b64afe806f0baa3c6c22390ab052a13aca8590488887001425c8443216212f226ec6af129112f683b85c90b8218bc84486231955110e00b84b9205200147f287bd0f760e442e087b7073e173c221900f048e27f425e90bb0d52199433f8fd10d0242e42af977a897b0e641cf87870686547a221d5fd0baa110a25cd077097241242369088897712d464744b9a0ee12e4022908908c220d483144b9a13211e484444b7800a3f9425b902904a6091c773900f0082109225bc0051fca12dc77382570db2426225bc1b30141126e82490ab000a3f941d185d30722170478d829509d6)) (q (ReplayFast.packedGroup 6 0x5c11f4133802e04ca10dc0171e39078600b82688357005c7d54197802e1fa20b1c0172e49054e00b9494829b005c3b84103802e34fa077c0172aa103a600b85b281bb005c0a940bd802e1992013c017004d0276a5186530959024640e80b080c32e2c0f58c0e80bb178c2a64057808a10d2017d59b068a08f2015c2eb005602740178091013a00ac02b800500ba3f4c12a95df0d7a413c34c970d0c8a018443589152dfe24048414061a09e1af4b8680051fa6174c2e485c10b9e086cafe87d880bb015c002847f08ce11e4aef8fc71d8e412c12a970920ae240482d86952dfe2454435821b2bfa3c0202bd5df2abd00beaef970480570274048802b000a0e8c1d28391073e02f402e80dd00c203a4077802f029a3adc7678edf08e63b0c34594c900ae028c1818eaf1dae3a9c14a8102829b00141d185d3074a0e442e485c1073e173c23f84771fa6421481a868b2992015c05183031ee641fc14a87d902070b641388c6a81df405c23f8ebe81d33aec23f8ff8805f00141cf83910ec20c1405e8399005e3adc76782db08ce053476382f506823acc1888c82805f00141cf83910ec20c1405e847f08d63f4c827802f03c22bec081886905ea1cc44268fa081bb02740488caf017b001405e81ab1f7d02f60028255049e3eea033d3e90b1d017604e8091005600141c885c10f6e1ee41cf85cf00ce02f433781ab01ba225c18180ef040e01748068fe91ece1a5c3eb81a302c621b443585371fda52a448a83f5008a1a2c36588232d0a119c30f853b1fe203a42d3405d81ba225c05e80ef03561a6c0cb8333008a017417584792abe4054b3d976909aa408c77d96fd2dfd065e1cf83990b9e1edc2e080dd112e00141c88303040e0d0c05e80ef03560e8c15a81970616011402e82eb08f2119c7b88f6f2e125da426a8f7b1efe0a54777873504e233d2185c69b0f7617043db85cf1eda158423989a328d61e0c6da8db10d0a1bcc7bd42078e2a564c2b041978f761edc3dc830f0626516c7c340ef800a0e7c1c887b90f6e225c18181ab0f76405c7fc8f730fae0b6443694d101de0c3c189945b210d03be80b836304020d7a06ec0bd03561ef42e985c9073217043db839f0b9e0d0406e90171ff23e84188884d10ea21ac3eb8f73299240d436e826f2a9a41fc10d87d905d603bcb8281e300e2555479f40dd817a06ac1038fe91f22065c06e8f6729920b747f640dd8f6e1ee406e4207873e02f40d580050f760e443db820706160c0cac88333800a0e7c1c883030b821edc2e785610e290c2ea6482dd2021081e10382b51ebe53247cb82dd88e60baa15ac7b70f72068c06ec0dd0a6d081e3db87b9032e0c44426887729a20d9406ec3f5103d02f60028391073e3efc7e98fbb049e02f418194c9112e3f0c7c6866d08e6278a05ec0051f761a6c7df824f1fa61eec3db80dd1f1a225c7b18163017903a62b5922681bb00143dd87b7062201944d180bdab223f0a033c09d012200142e985c90b82173c03380dd1f7e3f4c7dd824f0d3603a405e88971f1a0c44032884d134620dc3988fc308f2119c4898001290a1b1cbb497091fbe1cd47ed40e9800a3efc7dd824f1fa603a47c681970622583a074c0051fc23f4c1cf8391060a17042e788970ac63d8c2a18d9481bb02441cf80dd112e02f404e81ab000a0e441828c8a81bb024404e802b01ba0bac03881ab056a13fcbb482dd08e603a47f4902320223e4cb3d869b00ca5bfc48a891310d61cc410d82331df60a5c14c95771e5903a61cc839f068206ac1038067000a0e4418287b701d240248028f911fda0b6c0d486952e12400439a96ff0dbe368c6b98a2b181a244c48c882b02c207e4a5487630b4d03a6002839f07220c1434d80e91f623eb47cb82db03525c247d487352dfe303448c81f7185d03a634d8197062253a443b873129a2244c1b180e905b65c2485796ff21410b761cc839f068206ac0028391060a1ee480b8ff91f420784841869b031e0c44a888d770e3635ca15ac5c90b821edc3dc86311039037604880dd013906ae12a824b1fd1037617585c90b9e163c1cc839f068200141c883052abe09540d582b51ff2413c7d0818f0622037215ac467035241747f88f9b0c7e0c442cd8d6e8357078423381aa83c3405c16d90848357417416d901282070e7c1cc8343202e3fe40819086832b06540d58ce90de633b20d5c6f90dea36120cacd8919e21bdc6d1414d9dc6001475b8ebf07320e7c75d83430207091cb81409d8db20272074d01105b6410a05ec005017a3efc7f082dd1ec502f6a9982db05be3da204ec0bd05d63b4cb62809d2ed640e204ec09d20d611ec83d40bd8142024405e906b000a3f5c80d83910b920e642e0839f01d206b41818f77280e41ec31882d90c4635fc5c48923039e0bd478590972bfa3ff41a183131ae103a62e482eb012202f483580051fae406c1c885c1073e03a481c907b0c6206e431194c9060a424c16d851b1b3503a6835846d20f502f60028391073e02f4bb48071211e040c0748303027e026a081c071000a3f5c80d82d918663dda077cc190dea3072074d07b072217043dc85cf01de06b47bb940701d240e42b085411b26365c38c8d8a81df30cc0dc40bda0a600147eb901b072217041cf85cf20f602f40d683031eee501c16c80e92072158422d85411af9) (q (ReplayFast.packedGroup 6 0x232c25f84c10de602e452592ad0d951bee2f794988de31e842c946ef90f658f2371c801038a10442078a9d149e2a2440c8613157e2b4420c895d2ced1b863098a888dbf184c30a8a928daf0c4499246cf953e1b2e36586cd8bd6179c4ca46cb8f660714208840f116220f436286c783d62662362c40d081e038c27c46c18f660714208840d081e29ac54085e70c26038c99f88b082bb1bcc0ae46bf83e225fa0f9c60f03e604a40e2840b08221a843d98aa114a6152c0f4811d294e26ca359c411081a05642be46b18ec200a22d8c72f23e9130e2058ba7078a1bb426180b9255a267c4b483df235e26322a9c3bf2a81153e2a785b10aa51a9e35380e501c2311a353cd4f01c62ffa352d375228e093499d46a1881e104441846638e0202f232fc74b28aa5b821fbc5f107ed19666ce8e750eca3a4a328c3d11b7d17e68a8937f049a4d022efc5750ae24a022d9c267295d15b62b6910b04924b1a2b6c247049a43b22b3d2b704a64c4a0a4c0270292053c06485f88aab0134b3c41df879a077a2a2c5e306a21486164968a8a130e4ca274365a5024a242b8928285bf0b7c1b244fd8ea255f21b2d0370439007600e836486c700741b14017803a005a1a9c01d06a5037600e80dc89cf0074b3f4269803a09a2272c01d16f908f600e823c826700740994381803a0e0226ec01d0b65086e00e821a87a70074b934153803a054a0a6c01d0299065e00e8196820700740814397803a240a074c01d01d102f600e80bc804f007401342838506089a0abc0652c590146028815687070f94a1943278be656ca117d45f045e4cd4124913e845f095c1259100842b1bd428485df2841084e1cb85cb0a89084683e931d25a2092488a41ef848e4cea075d375263a092c9684097864e40ec95f82512605008e2ef88db1d59007655e801d03de2b2a00ec01d03ee27aa00eca4d003a0f0c2b3401d93d603ac11781ef0ca2197c15e870d003a008c04b821501da084410984e6812f071c04b808281d708bc35081ef0cbe1964328866301d60e0c07081f907a6137440c8f590429137632f86590e5603840f584dd2896071c2aa8f4a89bb13947a743d381c2198c328865f0cb203ac49e821528961cac55c871b1e9d0e0e1c181f9143d0e0e0f581f1131625c40e394a70a4204f42b6944b070613747a9422f8d42198c328865f0cb20fac07583ed07d213f41ff822f0d4a08444e289bd07a62702352ca2101c21c6c917422f842228dc4fb8a251422038411791e28d43200c5678215038e159a34ec169009a1592343d69723a10cee2fd83f6866b0f6c455963c84830cec19a83a6841f083c013826701de5234120467580f6523a338c7cf1281199632d870e8cc31a3c4b3465d815e132c3ed46578a3e43fa327c3d121dd191e1b687a88c8b328c320cb6903da2f9a31dc61b0c750a0e0028282834311a40d0463f88da5a5231dc1752db5104e4048412882b0fa420a442b8bda10aa268c615164d06ae1ca81aa856b134415a42f38e0a0bca317c48b11e518860028fda8bab001477940a9901e02a21c0c7b71a8908b61c0822c8b671adc7be45a9878a4c521eec3b307b916661ce8f508b2f0eec7ec4591869a29220d5c3a303550d8e30d83630ad115be66d880919c50d9630d83c507da0d921d7c2d30add0d9640b8365075d157629885608ab30b440b69588842b084c10a87b907da0e9a272c71b09c913f632f865907da2b72190c2c90641139638e8a9087a71c6c117934283df07bc27e855883df13f40f784e50b220fac1f683d30bfe0f14328866303f2080c4fb89c113ca25ac303871b101214740ee8e1b28c21bb42ae459187fe02c20f7c4fd03dd15de2b284328abb1e041fb44fd89fa25f4100857689fb159c1e885f10ada0fdc376857709fa157427283d3157a2b3ca908a868aef15dc40d8a4c8aef29342b384e507d63ae415f456d8ca2198c7e48d568acf27ac0f589aa8abb2b3c4058abc8ab315644e4820513c115660fc81f7148d15564c589a50e3626da2a6c1b10b2114861b7852086070f1c181417d8b8605f2290c215041e0c0c0a187ee8a031dfc2f693fe89fb20546e642898bfe0a2227ac8031db9039e38f80e728310fe6248856487072b2c5168765153506761c1819d034e06a486743838706442c0cd90d0870706940cc9248830b0e0c0c2818d033248c20c2c38321a2061486c4383833a069c0c890cc84f3254c4ab8883107e09e41c183f889e717bcb104097812e07ac4f886f5137d025e4d886f51311018e04b806289db071430984ec89e31fd497292dc89df178406344ed894a5282274c51f0c6d139eb6482ba89cb071c3db83d12895137626e89c101c6287226ec0e101ca275225ec6090c2a184c73144b98a06588a25bc0c501862de224dc51d0a162caa22fc51d0a16311a221c1a1222d10fe00c800f01ad10de165836b060d10663d985e310610fce21f84fc870f19fca41436581ba15a2063c1c5018d0d8e3cf879901790d7e30c881907da15a2148c5f32dbd0a0e1418291074d0d4e04a8093004d0d2e336805b04a257eca0140178156011c00b434982d23d0427340dd8d5e51fc37080dc866701dca52430b87ce200cb1e42f58c2e001a025c04b09be10ec34583f6856b1b8c05784ac802f005c1c34271802e391a134c0171ec108fe00b8f8a847b) (ReplayFast.packedGroup 6 0xfa40aa84f90bca070c2dc836d235e30b41c58ad50e160d121bec4f90bca070c3a7840b082210342be86cb11d21ecc0948ad50d6215220f9c60f09f217940e1874f0a76102c208840d01d20d7c3c3857b0d9a23a43d9812903e626042a58d01024228c20f4c4f90616166c52f41938616297c27c808d0ed21d3c2cd89f9098e0d7c38b87870dbe275a046c74f09f2102c20887b50d42183404681c30bca1c0446f81e906fa166c366854b0a921e3408e81210ec2271c0c989c286fb0c2c4e741e986160bac04686a10c1a1ed427c85e5038607a438088df118e07343b4874f08161044206859b09021b14366854b010205540b08787023a04843a381b506de28ba046c9ad06fa17bc2a786a10c1a16e43b4874f09f20c2c20584112892047425f89cf0b361d8c2a5896d011a239225fc74f06fa17bca24811d0a9e1a8427c830b081610440e2870111be1afc2a5437d8a9e1a8430685b90ed213e418586010d8e0df452c89950b3617cc3b189d10d6625e21bec54f0d421d3c27c830b081610441be81c5097e233c47189850be651244e7811d0b36152a25fc7690e9e102c20784bf09821bcc3b5437d8a9e1a8430687b50ed21d3c205840f0e020df446584c10ed702e495689a68d8f1d3c205840f14f226cc95680b913e613040e2870111951806350876909f20c2c30086bf8b360baa300c74f00521d845d386ed09f2102c208840f0a92237c472870111a2071425f89d08a9f2a24350860d0ed21034207854f11be235427b87190c02279a2a7c6a10a9e13e42f185e10b720c2c2cd863714c6264c6d68a588a9f13e42f185d90e9e102c56680290ec2153c08e944913591a863da85b909f2057435f899f0d8e1a842f085e314da2aac37fcdad0c6d1a860ae89dd038a1da435088d70c022a0a35fc7b50ed213e40ae840d081e070c2f286bf0d42235c54184f70e322a8a35fc15d0dfd16e60ae8aa90b7226b435f860d0f6a1d3c40d880109f2070c2f287010d42252c4ae8acd157e13d447c8a23057a286235fc6bf0e9d16e63a788190be6512408e8ad10e0a1b1c27c876b0bc61ecc185840b0822103c52f89ed0b3607142dc476b8e9e206c56647698616297c28d8abe8ec71d3c27c840b08221034a2483c3023a46bc2a588df11ce1c042bd81c50f1a271a3a3c74f09f225a44ba812106fe25ca385c7b30f0e1b32382c15d15511c06208840f0f6a183445044f98e16293c27c8a9d15a220642f696de8ddf0d7c3c384c70e2e2a2436fc411081a103c30584f711da15ea366c411081a1c1235fc81915a113e63a784f9153a2a7c35f89ec89f313e44d646c782ba183437f44f98e9e1b1c3f0815d061610342078a5f15521b344f683e70dbe18dc27f8a89157e13e438c880309ee2b3441e8c2d12c25c5c51a46df8386200440d8acd157e17ac3778a888d8f25fc0f489ec8d8b1ed430686ca8c2b206c26d46018c261b1227cc615081a103c28384f886fb102c208840f0bce1d8a122c31d1bd1057630b86c702ba17cc31986310e9e1d9c53a92ad0172206427f88010816104420786010f66179c26088cb048a1da438089e6848b103c20585e709822344208824506fa1b3636f89ec8c032b0c4f98ad50c022a320aec6c70c2e1c2c185840b0822103c366876b0f6a05744c78a3b147a070c28880c30982232c4508611148105763b586170d8e0c2c3b389ad03d61d1c4f9880302b91dae38587710efe1dac3a389ac8eff26e40f589f88ee3263c0f589ca8ed7185c36386cd01d2206431b84ff159a29d44d681c30816104420787b30de612fc4658a891142184c4f6476990322b1a3b3c5f1103618ca3b1c6f321511b362ec86330e161b3440d898f0bd228f2366c6cd136617a453c46c78d8e27b23a7c70b149d1b1e30b85ef0c6618c455f870b0d8e293c40084ff10322a24362883d12c259dc568474783d6279a365c411081a1b2a3a2c6172bb910c60a9802708621582399c02b0bad0236464808c8e471134a528649001e0c6a389c31b08551c3e35a830c8e1b10d418b800f29691c2e0fb89ec8e0b1a84ae4408d8816103404684808e03071430a88a08dff184454145b98b72152a377c7b50822103c30886ee82bb102c20789cf13a22614287815c8dc70ec440885030dc51bf62f8881e8dc71c744a346e185960dac76246cf8a06521a365c6a111d215f2261c8190c6d0c2e4f6830b1c2a2b44261880107ce103c54480e3157e1b0638c850d290d130e26186370a3e29d2300c615081a103c28184f9acee1c64b0244c3895e18543da830b0be20714206840f0d9e180454484f911ae237446686a110ce17a42f081f103ee1b0440d93f309851b064bb8a452d26263a359c60f038a1044207859d083223a4359430b83e20c2a300c0e315110c2e56681f70d961b0427486fb0b8e180430c86e10616529c371813d12fd0c2e28f87b3038a10442078abf0dfe0c2c2f588a112961bf237fc7b3038a25744b086a1107a17ac4cc850d0d891bf6b9b86ed1e561b8a185c9b906162662370cacd03ee1b0428f85ef2b491b0636386c10d9f1b3c282850d14e11b3e533851715091b060e28411081e1bf451e8a6712f21b3c36286c10832235a363c6130dbe2904b7686c68d97200431b84e909fe1b8437e8a3d14e21b2c40196ed14f91bf63d981c50816104420785e71142)))) (q (q (ReplayFast.packedGroup 6 0x22be3798d668dd31ba425648ab8de61bdc58648878de61bdc5fa46e98dd20e9a3d8cbbf16fe1c7c5eb478997f21c64602421f9006087a34ec8010d390dee401837a842b203c10a44c58bce131219ac80b06690a0e34482828d430bf43d8465786de1a822a9c3e90aa50eb6214865684f30eb413c453784aa221a110c47304410f6612a853687030f441c043d787ae0f6460044ab87ae0f6c1ec8c0488ef52bc01342898e3637b2135c4ab04d508ae115804d00920a221a5c47706950be61f482f889f713ec3c448a19686202459e489b9cca359438f8e9a90db21b42c947fb8ff635440718c0086c70fb41b1489987d21792029c1b1035e014c3c5486f847621ba447c0e517c51bc60ba86f090fb16ecb0048738b7a16ec2c7461b8c3640ca438c49f09321a04a9446db8c9a1b6a437c7a3068d21b629987a690d3098ca574867808a01042b0486380da01c4b1448558a66215242ed5df27d20d1a42ac79d075d212e10385629093164c299956a907b038441e4821909203844104849989a0394602482f837e276c24e456d800215b48848249262115b612990fa8acf20bc2b68566908f211c424882f1096091c87c853f2205212e879853f21cd2126129824d257a4adc29f92b0908f444c423856d0492441a423d31b262614fc98646b3808a4aba075c0eb03df07bc1278255257d1a9635286b3222a094498e48458002210e4218255048e4cb2421d35f04964c420f7c1ef2605210632494fa90471744411483d81c6354a41bc1c910e120d607080e515d920cea1381d8905f15b487e482b80da45aa411c5cf2db20e9a410c0e31aa9077e13181de8ffb00141e0827d2bb51fee07280e118911fe623f847322311fd670588091c0917ee296858d00f65772134c5fb04d11fc63d083468f1f1e3c63247ef808a013c0db47af8f5e033401347e382e605bc3f147038e064fec32747e9889612723f3cd5301c6300a3f2cd7b1c121d946fb47e3819e51923efc2d50caa597a3edc5bd298d1f6632486a9087612723d7c7af004d13ae4aa84ea8f8759e4019849c8d671acc35247b1800a422a3d7c0ef29151e7e064878b82e61e2a067c0c9019d1e5e0b9858f00e206da28ac5db0bba30da285c50b0a2a30d20a2c1f903fe05145aa47918c3e55a20a2c145057a1daa3c7cc530eca303a3c5c16f004d05160a2880103f23ae43c1cc65101e317a302c16f025a06e20a2c76b0c3e1814ab4814503f2503c30f856b02760dbc79e942b01921dfc01382eb02e614640da806f00e20a1c36c8529010a00049d4932d252e4d7c93082472b5d181630f956903f21daca0786052c7230fc0fc8c0103f21e0c633460583f231940fc940f187e1dac54f81f918a607e460081f9181e07e4756894b11aa317c3028c488f1303bc1d34783854231223bfc02706a6587a3b5c2050d6307e461441df819252bc2df81de8af701643778dcd0e0217fc5d2857b153e50f4358876b0ee31bfcaf8476b80b21bbc75c46b18d6202c23b4c1712cfa0a6c16987a508665bbc15a864e8ccb3dd405683a705e202fc327864d0cc91bbe02c870110361bba15ac2b50c391d8e020965481fb485c07e91368e9f1c64a4347478a3e10a424c45518aa2193a385c8151d7102360468878819f033c01347058e3a567a302c60501ca12e638e84b889ef59a43ad954880b33a2427b80588d8b1934439469d8bde18ac28f87328c1301b40c0454b83d6310a27bc1eb18a90166377870100b22f24b76940f0a963a147458e5918aa347c071959880b32f24377870100b215ecb7685f31f920f0c2a584f7057a3daa27bca9f0e2a182415e87050d8a1c44912869d1d09016637787010e162f24377857b0e022a7c7e487151f922a7c30480f109ee1cbc02c922a8e175bb45e44705988630e478b8bec8e031c046fd45518ec21542380c1f718a91bbe3588e828c1318246cc46df879a315a366d5a7124d1b2e06894748d8f514475646c581c63962304c7651cdd10b6304842c8d7f2e4c5c3835116c513ae01984ea89ef13dc5fd80e518851ace12c91048d6307e462a46a1827606e234ec6f30dea341a300c139019e580a2f2c7bb29c1023604688328b730234417437981ca1c741bc457d900656622bdc57b1669131637984c486f71c6c1bcc6f30a2e251c3a4837b06f250a22bdc1f118a9153e1dd8f1e8a973a144018e8a89f3123c2af43298de6179c4018f1311962344a0b8953065258f227bc0e101c6352a260c71d01ca565a25fc429092d0a8615088d91fe508561dd8214890314543ee442d8c0a310a20cd5cb004d0dfe1bf929d082910464478c4e881f088c9ee869c881b10b4b71440b8d160c5a11ec3c504790df61e2881708a50c2e817859283e71aa40f4c1930da5034606580d1004d03763f880dc832719fc33e864e82b309741c1408d82b202320aec801016105660fc89ec811b2ad4382819302ba02342dc87690e9e13e4185840d081e07a453289b913f20f0c54980e310c62c8c51c8159235e260a0f4c1930ed21bbc3a7419382ba02342dc84f906161c142cd8a650522264a0aec1e903260574541861313b907a60c9815d0e9e023455880e91556131c38b81c30ed213e4208840d081e106446b84f71505064e04681930c1e07a40f9837d081605644c1440b8e9e02340c981e903e6183c1be81611472) (q (ReplayFast.packedGroup 6 0x7e43b58085153e1b3228ec353285e009a042c1f917e607e40428c528a3307e463244df8dee031420f408583f2317c3b5896b09be02a460780850e2a0f0c7008be7126e239ca6d871089bf0214632437d911a1e22115cafd28ea032c3bf4085810a07a60fc8c5e810b07e428e80a90ed602144b5837d0c3e07a42ed8c670c0e137c3148f650c3e02a43b581e904561f7428c44df8766519405c8e19023a241c43f889117ce1f74139c41f04e61bb41c2953b0c9d0df60fc8c0e83d3519470c85ff102e3aa41be969b03665bbc26f8f3303d2128228cc0010a4a386409694650eee032c06884d90efe3f9c327836d29fd021617581f90152021428c85a318ca303ca058022810b07e44b580a90456168c60786d9010a1f7497a496d823a3c924a3c1f9299525069bc8c95037d005e00b81be926f319462f87dd18a61bd43b2930487ab0f549ef461d886618723a7cead18c9188e1f3874e823705b408d44a9839612a22fac0851861144e0a881c92bfd12a62fa85d7095210c2287d29b279a15cc9d6416b86a205aa1edc3ab069e0f6a240c93717b50b3609f8095037d09d61668352815302a416241a1834209d2054c79112d604ecb0180b928de25b40fc848112822fcc5c680a918791206a1e85bb0b7a04ecb01946f1ce20dbc1df83eb2bca143c1cd8bf30776502c24086231eca317c61f8657128e1a1c38b82bb2b8a06fa240c513090230f2289c513187d25b64b581f91c3631924b5c1f90d9925a61f68ea9102e0dbca4495048cbf1c6432f48b191622cdc5f54419ad2e1064b2f495f8596507c46a812e92b7520c7cf48d5839623524acd42b28de465cb1281808d6f036ca57442d8c0610b2221d69720aa106635b859284d31924325826883cb0ab411c841883430014182419fa186110c0f281a1033d119623293ae92ab3f447cf48ab91562d0a4a7d2950af24e9a4a6c2cb077e0aac0c5486d90da163a4a4c2672915085610a8ae285f30efc17c481398be204c614488d911a1c7c38e8c62911b22346264017802e06f2366c1ff16a9085610a8aec8153097436680a8928b080c57a488d8e36311a407c6f507762232289c80f0a2525060fc8c008d730dac0ba87a3068e1ae42c9402f805e062a49fc6552cc524f638d815885ab1d7416a46a5877633ba108c211260e1a9249cc6c30e950a2638f8288926f1e345cb49358e3a37ca450c203114124cea8c8e6a926339b438e8e9c9257098ca4544318bea10c2173cead0eca0484173492782da5a92124c24921e64bfc12892bc924b4c2420392ca922f1fe448b4923871653f2009c013001e06020ccd10f03324932124c2490496095c8814249a67209248a1491f923e248c12a82472669248e97d824f2575247e9b792cb04964c5a126c91f049a093c12c9100849b4cd4126913e92432484491825304aa44fa491d10f04ae4dba490d2cb25f6096487847f992421fe4476492188da11e423d911c923f4dbc8878251262d119e8978e0308ce448248bd30b2259243e027831a8a0f2fbc2838c0a842700bc1a040dd8b86172c06e821285f706f417d81b68e5b01e40de41318c361b8431d96ef27f61cb208dc2d10262046a486c8bb19ad03fe07f963e92170da41658fd10da6589c3548414921324248488d6292131c6cb5a450784322f921f9c50707e515a636c92c884d31c1c13440dd81ba15a2115c3d10bfe5a9c115487b86d6143a41ac7b50a5621ecb8b43db87b624aa287c2cb2bcd04ae287812a825f04bc09f80268d9f17fca1e96932d3657c46e641659672059459045e78c2e1d9a0b2d57102ca2ca221cc6f31cba179cb794165a55a02e40b286790d9e200440d8b2d094a0a8421c8f1706522c2415e8b1288732cfc57a83e708711b3e30b82848d831c6c32f45b5906a2c3c0718ae48a07038c38c94188873038c360416596522cf4ab884390a0616d45a092ad017239c4194880315da05941db8b168b6b19e4ab84503967a10e428180590a2e2d043d985e70de62ccc56f8b2d018614ac0e186ce8a0710e495696ed01722cf45a18b410a06229c15e83290b6a2c3a455c78d163d10e6ab8881b1d724ab40148ba70d0a206c2f883c50f6e3dd407f964b015a10e415f41658de6179c0b287191659229e4018b408a071ed45a085e7167a2cd45798b2d166622ac295850309d91b3e252860b2941131625287190d9d0ec61d884c5114e3bf22d7c5170b5d223638d81648b6b179c379837b01f216d2309c5030c262232481c6ed174d24062f6856291fb0e341338f7491e73c3415d4439838e0fac20496251ed610e415d45af9a8216bc2da48eda7224f1c23a912e8887430c0f2844291d7128435584988cf35bb45a142df8cf20b7a473c6f501522396ad3841e919323245ed48e186d2567246fc2bd01e1235613388d4860f0e6c1c683068827317c2098c0091bb3e046d548db98021c7c62448cb9196319a46cc0e31bdd230669588091a4d201640288c091af2fc437c8c6091ab0fbcaa0480d96a61bcc5ab47f58c3e1fd440688131d351f765f3821917e5144e28987dc842b1c7410a48d183f2080c575488d84ba0f8c252871d1119233e30f8af09197202462f48c990122f4a463c1f915c5231637b8bd491833a6c4078e9e900b20244028e98917b03140618b74803b17fc00e48b384ba5592458c0c5168d) (ReplayFast.packedGroup 6 0x37fc7468e75012219642f18ead07da252c4a8895710be221444983df03ce373c0aa836d045a229412e8d23281e06e47248cd7023a3c14ae7825505c9059e0118318821707dc63240e5821631940fb80e48217039408581f71801058e2f084ec825320540fc410b87a203941fa810b24de058c09481f71002317c8268965107e1b8c5f3416381ca042c0fb82d702c607e46334163902a319a094d7072d35042e011831901cb0b0c08581290512359c0b182c3021604a4144940f07861f840b391af01e21cbc128821518c22fd40728c1d1e920f7210ac2510fc21cbc1f2883d2832370467c8dd72afe1c1428f888b1b6a234c1f941678586042c094828918ca04a4161880102c6042c144940f0c1a038474c893d1a5104a601182c30216503c0b1860d02523a3c62d8d611a4a02c4070871b04ba20041c14129804617f4a24812d28ea2a7c3f0856b02ce04a46af41678f6e071c6e6969b056a1d5421941298046503c4008c59004618340708e8d127a348a085c2c3021604a46b382c3021604a463281630586042c0948a9f0786038410a91af02ce0944a0c8dbd09de3702128c71b0e3e399a0b3ce7b02ce371a10ac1630586042c09488011c9e0a84734412990363ae4367410b80460b0c54f81630c1a1ed40948e4b1d1e316c6b08e770bc202c438d8517038a0f9c070852b10025b84360946112ba2584418884f111212cc085829f04a23362094c023153e357c0118c590046392401181c50162200470c811d28ca02e430687b504be14ac2f08e8d2dca16bc4ae86ed02520854418425f804639d2105c0231bfd057ea4b82c0811b13b46f7408781c21c6ca0c80e107ce1834b72871b12c2258c1c182eb109e222449788650416097c28d893902160a7c3a581e7010e56fc0af808c842b12c42a84163842a058a144c81b0dfd0856a0782be8407008c73141f9a8ca5a4c6e6969b0d0a17fc0e386190c6a5bbc9fd87810702545c32e841683d3008c058416385ae058c0f481f904050816b76814484072a7c078860b040a31a46b58e531d3a3a04410872f038a24c4101420580462a7c07896ed1c96316c29286590e2a141441e920c83f30b5c54f80f103f2081440d8ba700523ae4af8420580461cbc2928e912afe358a0fcd63903f107a6704969301e2182c0f48e15185634ec6fc8de51c0e208439781c50512080e29585e1094a12e47a6960883d3008c078860b184a378469b8df51bfa14940e280e30a0a129429585e105aa12e20b1c16303d20b5c1018e6d00461c4454f96ed2b9a392c62d8d611a4a1c5432c80e1018a46b47e2922484072a7c16b81f90b5203720fcc8170d9d07a616081638046058c0f48e612dda39b20f4d6391cd5058e0118deb1be21c2c6f9414580463a4a06ece950047081401140a986a20c82042c2cb078246bc1b6959d037206fc3fe817102c5008e4b586b100461e4406e8085057a02a454f80dd010a05140fc86070a1607a47b28629120a505c209402383f2008c63341f58f1a306a0f4c5dd0a2a2a7c60f41cd8e3a331a072c4bf180502a606e940f0109008e3b58023057a039410180dd010a02a431240e585ae008c06e861f01ca0f1440b82bd010a5c3c5709505003a5a6ca32857b1e6607340fa859f08be4f3a0e6c0dd010a073424d9364839b037404288c681cb03740728791010a0514a02842d03f222a436694971eca18a4483941d0e9e314a072c0e5281e25aa072c0dd0c3e0214ab440238406008c40b80dd0c3e07a407296390ca250142928085039907a6011881701ba136c04281e91b5a03c424d81cd8b6a4842072c1cd0046205c06e861f280a14940789211170203840728b4c839b07340f48023102e187ca02852501ba03c43fd921083d3008c40b80dd0c3e136c042955c8047080c0118b15042a07a401180dd2f02503c46888cf03f20de457641e99d2e008e10a896b153e503c3d580dd028a0164301851903f207a47b2850b0c52241ca0e8c53187e008c3798c0f0f8a50ac3b0828706ed085606e80852b020374042861f15e207e410a89448c4b07e4573456f8fce12fe07280e1189503760fc80dd1025114627b850881bb07e4465878312d2037216acf392c1103760fc80dd181d07fe0f88b1a81bb187c06e82d503fe037445041ff88a207fc06e8801097e3ae446044bf88a20f1440081ff235e03743fa94650172386408e969b0dda5a3c2b741ff81ba07fc464445181ba20121b9c48117910d8690792050ae247e206ec0dd03f2204a06ec8010f06037475c896a81bb0fb4400878301ba0f143dc82d71d5211444b585ff1b9a5a6ca0394650d0a0bc41d386e5289a0aa41b083730ea62a7c3c044518c4e18941e288010c3e46bcaae8ae108a25c3c2ff969b280e5194799880f014224740388763097e05fa3c1c1f90f05203e9e3800104ae44b20edd5ad26f2076a404c7b50f663a7a3facddb10123752327c64f1c151f7600987ee86fb22341be8bfe85130a2449a46e38756549a254c6e3189105ae164816a886312a421847d99006203a3c4c36b12bd0b9e1da82e687e7182c1f94777877e242a1d8c811076114862f185208c9f15ac46e44f7aebe13da2edc9472a550f561d583d485ab1fd4a4f40dd871e037208cc11905a90336066892a8b470f3441944f7873613da16fc6b50fb100e601c82de810b))) (q (ReplayFast.packedGroup 6 0x151467140a998ca33846ec80a91d3d01760468a9f00aa021c0858715294e04b409c811d255a02e4b7683eb0be60af41b681db0246017462f8be718a605745f9405d817204a41db83e7045a017473c86f51756395202ec3e70c1e01542b5852b0eca3ab402e894b0b36217ca0b82eb0fda1fac28e87170aea15c413380cb0156134438882bb01c6585473286f5278108b66938d1b1d5a252ca0b963d1a2904a674d8e7f19c605746954123878646bc1b68055057a529c0968139023a5bb41f58a9f0ad631946708e9f1a520864094822d0d960794a0f829b07360b4c3d281230d520aec0358590845b34a474c92ad078617cc0e38e4f11fa1c447ba85170dee226431080af000210cc31585d68253338415e8d2904320ecc1b681290d96507c14d82c70f0e104417041299a523a6472787110dee2492085ca9f10362e9c01482bd0ee1023611c808d0216023411c8dab1c1630544b1886504be30a2085c1f718ce0f6c60d408d8472021c2f980550ad604a430c808d027a525c42d95a509fe094413981f71836317c5f9834f0dea08b40858c3f09aa1592085c7610f8e254c49787490e2e3394a7b408d810e04a411c810b011a07dc6298ead12ae20fc1ea8c1a84bf23641ef410b8216382211cc25f075608e41448c5f18ce2f9c1ad833518910a260fb825f8472381470582c51852503c6f18def02bf0f9c0af423984be08e213cc1f718bd08e6043825104e60b1430c87b900aa0fbc2f9856b038e0f3413081970b2a503c06485e5003608e405c84330bae128ca2284ad29ee0aec325958f050e01ac3ff88bb19b60ec465e4273811a097ea4b82c4811b021c6148e0504a20b142ca940f011a02e46ef84391bcd094604381290216021c0948e08810f008c0438d9c847f008c6e18dd502bb3ab437a88e481631d942f181e6810f008c04387bf02ce2a7c38a865907860944700823f043e02c412e8219080e2d449674087804605740118251047e01540b383eb04be09e42fe9475289202e408e821f01ce02441d9856b010e0374627895d10fe224412e821904e509e601180b1014f54dc40e80a71c31097e0118167028a205c058425180aa0af40b3423f80aa059c11f80230f7e0f0c8d782bd1c020db454f856b038e54dc32c8715103a087c12885fd28ea2bf4a24812d0d960794a0f829b0f36048c3f996c708a2175c03584cb04ba08642b6810921e509760118cd684a3008c10f87bf1f1e1c4414e9304847f05140b38e19025a51941b68ea90bfe0f0c8d780552a6e2a7c2b581c7047e1da4365423f82ce2a7c02a83c3057a46bc1b68ea928ca386409685ff2a6e15ac0e388fd1eea2264057861c845b1be406282792d31087e0118d22842b43a47ee91ca83f3209c0f4415f81c61312073c02318b1015602a815f1f9234bc0af8fc900aa07e4b7680e7181e369c6d08a9f1b2a178c070837b0fb2361ca078cee81cf057c0fc96ed1f92015410a8c0f1b4e35d40738d8e842b3f246168da483f3057c7e4805503f208160fb8c0e83f3057c7e480551af5079e87587c883770a84622415f804601540dd87bf02be02420ddc023200e03920b3c02319e5057e011805502be059c54f8e7482cf008c07283c902ce07dc0ee8c5082cf008c7c2415f857e008c29d805502be1efc0dd816704161804072813b06de50ac17185a3050e0324167823f06ee06e43bd806d0cfe24320ddc0230f7e14ec1f88d9d079a04ec165836b086e1c9c1a188571f7a0a2a0afc15f2c7208120afc02300aa082c0728e1b06b103960118d9c81a7540c37a86f31a09029ea3283d10bfe071c332405580aa0394053815f18ce300440380d318a6525c5f9827b1891034e0af80a718ce18340728055100e12ac756894b282e236c3f640a782be079c07280a7292e0a444008c5f18022fcc2608c48814f057c02a81e70c3203942b58c5f07ae300462988110a5606ec0538c310df612a461f40a798a63ab44a9888312a2238c2f18765014e01742a4811d05b210749628597187e034c5f941e7804631640afc1f700a9055601180e301c23532063c0231abd021e011876c80ab0154600805502aa021c6b280c701ca5bb46b483b719ce1bd45d58d50818f03946b2940f2dda35a495680b91a8e0ca46a840879a7201560aa8055010e317c06392ad01725bb454f80e518ce18340f38c52818f317ca0780e5076e031c306821f187d031eb768c66810f30a402ac15502be039406380552dda0f0c74d8d27010e20048d78dd501ce3992043c27b1cc9015607280c7294e04b495680b92dda2a7c070860f03f2034402a81e71cfe1c6c4018383010e097428f80f10e5e55fc68841e78eca178c45981e71a5507e695680b92dda2a7c070860f038a0edc0fc82150e36087c40183831a0a0e141ba40c7953e503c1168e792dda178c7268e9b018e3992116c19700aa4ab4064940f294e04b409c80b92dda2a7c070860f076e07e410a871b043e200ca0c80871b720db428e4215adda2a7c73f41f98c1e079c2f1852b0f66394428b86f309da39aa0afc15f02aa03941608df71c0a02362f1852b0b2a02e4a0787b31bc6145c379808c83cf13d440186c682ab008c62c80231abe008c058880101ca055454f8dfd292e079a0aac15501c9079e67d84c11bd5055601183e301c2183c0e280b110020edc3df87b305ae) (q (ReplayFast.packedGroup 6 0x545cf81aa89b7030413b888312a623e40a244d181825cc4b9b44c581ba0944805810a83570fac36284bf03560aec2a9965e898307ac5bd44bf8c92547225bcc5f18ca1bcc61f44b3896e03045dc43b996de1bd45db432d910e2fac37a8c4083af235c61e40f596e623145d9407783ae0ee407a836f097e0ab436c84b328ce0bac03b806b13be00cc19644bf81ea172c2e184070c6503d61dc8829057a03d436c82eb2e5205a425f8ed500d60f4a25fc1c709732da40f58be68967071c194c2b503d60ca21dcc1c903960ee401380730966101c0bec17d03d112ce0e481cb06a606f20ccc40703310cc6292807d0661097e78b825e8963010401f960285ef0bdc0ed41a5880e07a20cdd13b21c215cc8944199833206940cd90d280fb38cc03e44aba81e5572254c1fd02b9128e02a813b0daa15ea24dc4950a4511ce24980452d09068e0d1841c88bf11cca3888ac87970f2c16587cf104a0da4b1540238046357222ac0231211059601181648897008c32c402d804600b221cc0231f1d10de01195cc885b008c840441d8046190a20bc023160d104e0118e8e8823008c72543f380462f3a1f8c0231c910fb601185a487cb008c2d343e3804616aa1eec0230b590f6e0118dba87af008c71d43d5804631421e8c02316610f3e0118e76879b008c61d43c9804633aa1d8c0231b050eae0118b18870b008c6c843838046367a1c0c02316390dee0118b3a86f3008c5f743758046344a1adc0231a110d660118d20869f008c68b4335804631ca194c02317c90c660118cd885c3008c5b842d580462ec2167c02317110b060118bc4856b008c5b242a1804632e214fc02319a90a760118e608523008c5de428b80462f2a144c0231ce509e60118e8c84e7008c622425f80463632128c0231cbd08e60118c5a845b095412792bc840b4ce497f824726e507e67d2907b0ae6414a0f9d4dd0d324aca055c0ab246d079e2f9943d010d077e373872883bb185c37d41bb8f761ef405e4197832e2d640628b5e832f03040618c6e8327008c62e81eb17a1058e011883a82bb008c5e6412ba44e5294a5f85f7036d044608887e48253319461f8c491e2e2fca088c1f70f1d042649688f2810f006c162407f82ea1fc202ec4d52b75012e48b87f9009623b42389394809711f486a401d8046141a00dc04b057a012c300940f00aa15ec00e85f32b66065c29180550af605cc00d80191fce112c049877f01e201fa00ec01d0122008c043801d0212012c300940f00aa15ec54f83cd0fc63864a32870303e600b409680c9004e0174a7f83ce80bb008c1b691af0f465c8c400872b00b9021e00e810900961804a0780550af62a7c04386db08760444048c0230121044670c946503e604b406480cf06a61fa2043c601079a0db48d786050efe021c40e401d804604240258601281e01542bd8a9f0f720fb43d0801d0252101c0884129879a071c302877f003213ea00ec023003a1c5432c81288213012c30080550af6048c096812b0046012c0848a9f0e2a196402a857b1fce1804a078a9f02510426011815d281e01542bd87e31c32519409680cf1fce14a42c9802d0db201c46ae872f228204249e9405d9aba017495481e324390576011804b0c02503c02a857b153e007438a865902523f9c091812d0257009c07881de8253008c21a8529005a1b649ea939f05d6116423893bd12de450a091c6df079a501c0ec879f0fb501fe22a807e8097059c02585f300aa15ec30b8633032e006c00c86df281e56cc40f81230a460dc43bf41238f423f9c291404b80aa15ec0b38197079a17cc36f940f03ba1654ad9861700961c0c3db801900aa15ec0e38523095a3f9c225809305be12740c984e4810f0324a32405d80462ff461d81bb18b9015602e808700aa0af443d856b12b2195a085c0231b9d021e043805d1f9207e2043ce1b00bb0154043805d024604a4607940f02165bb46d28da707ce33bc6d088030dea54846c7412980aa021c091810b2dda01740948c0f032a36946d38cef0776363c5d58da08253015415e812380ba08146bd40b198222fa46048f17180d02360d6834080bb021c2f980550ad60174400808d07862a7c1f592ad294e5bb408591af057a102438a81db0172047409687a903660a1431b85c9016213a426c84d50db2048c094878d001a0bac0cf96150256200c3e0824919b504ae74c8c650a0639a2094cdd910063752091ce9f1d36376c69581e719c502c60e388fd2c4a3dac054c3a7017e1f7ca2c8508811b017404380a9011a200405881290246202c13c4129ad361bb4a3280b92d2636ac3278e051852382c6fb81610c1e1ed429581291bba166c2bf88e9119a04ac37f8de282535a4c6fb969b0dda519405c84e90c6e37bc6f184ff02c5048e0fb8c66811b021c02e88010152015404680b18162048c40888071d35048e70288031c1502c674c8e9f10163822054c05d10020a44043408d87de17cc0e383d12d263734b4d86850f02179413086ff11f901760438055011a2a7ca5396ed023a042c02e80a9024602c4094947b183614846294129811a2a7c02a808700ba5bb408580a9294e047409180b1255a02e41f38129045a057473c8dc503cf1bd4b47415d876e1d942f18ead03ce254c6ea88830dea107a058c3b7193202c46674129857a0152091cddb1cfe) (ReplayFast.packedGroup 6 0x1184892425988fa11ec232423f88ce380c23f84692751073638d81cc84733204661871f19bd06660cc8e4c84574dc41259318844f3ebca944225844a06a40c792a2844b4da40c89286842f16f48e442118bbe4d6a0f6c5710ae64aaa0f2d31b049608120ecc3891ffd074e0d490d68357597403d96e28343354438c8d68833306646a4871d1c71066638d87191a8506560f68c5e83270dacb8f415dacda10d4a1a833a828b16fca7340eb8fb656ca072c2412d65034e2968535029d031e24592e8818b1c6c49940a78c6e1bf43184091880e443203fc4c72b560d7a03bc5ed0c65007600e82bd012210140538d291a4e33bc6958077128201fc38a8d1b0eca4b3c125931b055e4df438c8d1480ef34a467783b71a4e01dc7828d0b018a1d9468d807f953e01fa062c07f255a529c54f805511f6032c096871500b21dfc36c9372814f01dc6948cef1a560d4467b8bf300fe4ab42f98a9f00aa346c02c8ead02ea56cc4a581bd282e28541854091857a0facb54807e80ef349c03b8d2a80ff2dd40f58bf280ef200c6944049a0aa1cb4b2f401d9032186400e85ef0c650076b7682bd0e22012426382a9055e206430c83eb113a1ee426186330b8617b438a807f1282007403b849b123e0654693832d0e8207ac102878516ed01fe200836d074e1d6cb0340778e2a1c444a088bb28ee5bdc03f4049898e1c9415482b3055e1864b7683eb103222743dc82bd03a65aac1b187990e2a130c31985bd0b7e170c2f7871101b6148ca578049074e10044a08077037a06fc031878b009e01fe42380d31a3901de049849b088e1a42024c0bf0b6e58dc0db401d9282084424d80ea802b012406382bd04ba087c09981a5002a0af403b8279003a01fc0a280e5012203040ae40918dea07a4400841f1106254c47c815c80ff07a4400807f06f605941d583810dea51d405c809080ff01fc0a2409186a20864b478925023a1c44270944880ff07a44008a9f00fe015402c86f50122029c4a9892f0e9a0bac302822b032502460f48801043208fcb47896d012101fe05c80c528ea580c20883b107ae0f6c08e8544803b01dc09981a5057a00745748a9f00fe066406283f0833305140f48801012208640c9c25f076102460f48801299e068200ec27900ee0af40f48801003a06ac0ae407f83d2101402a88fb0bfa0164a24812d03ca01fc048407784f2058c0f48e71026610140d28015057a54dc03b814515d21bd4a37942b06ee04ecaf387112c4a215cae0965f2b7a247a053cda10706153c1c24049818e04cc12e81e9102e1edc2028801034a005415e83eb014e2ba4024810b02c6071c70c805528ca04742bd80b902ea076413c80dd043e0664073819305360344128815f07e1064e1d987b703d2101440081a507d61e1c6e88c4f06822574163887f11220b9426f841f0ec21bb40c941d98092039203bc77700ed042e0e485591ba2249a00ec01d03d60b8410c82ce814f005415e81a503d2042c40b83eb043e2ba40b18e191c36029c02a813928ca04b407280cb0af608643bf802d0ad1042e216810b0383386c0b1410b82160d440724199843e0864072413383e2039a03bc8d52b3a0b2c0e38133129a0aac03688ba80931e24ace4015834a0af400a96af2b5a4c1c9bc8c9527ba07a42028e01009201dc0e0835905163684060819902420a24af99611086d0706b5793dd00ee07a44008c9526f24c1c10b81c10dea10e417083c92be60d3c1738765182e048412c926a8383087cb5793dd00ee32549bc93072b5a1bdc0c98383086e0fccaf980c1079e04840ccd15f22ba096485e419386760fc203bc29f066a1bdc37a82a106760c62024c2bd002a325498395ad2d5e012414f81e9057a0054ad696af080a4de464a819903264c1c024880127ba01dc18c833b03820a82024c0490499064eb578083192a4de49838005066a105c12681b5044a0426152824080ef1efc7008c95260e5abc10b8077049a136c15a4077ad5e3254ad68049855a018a00ac193002a0efc0028217057a07a4400807701723de40248f090c921a34084955d0bb60ca406d91db01aa06ac46a82e107e6597c37a83bb049a09dca3c88831e4e254c7d182c0821305a410b8e7102120d641a7837903e2105ca37843706b6145c29293da821302e40f4880107d60764209823903e20dec09d887b28de0c1c21b909b2c4a104413b965f0a2e21fc08441d99ce207a440083bb299e0684a378af10dea09dc44189530f96178c1e881f107a906861dd843707ae09dc2f196c280ef07a44008193002a0efc15e83eb00ee06840e3942b2c0651d40b286a103e2096c1bc823912520f320d0c1e9100205a410b955d0bb606ac17083f30dea0eeca67808300c60b5447f83491fc6252434682930582178c3e589531106068413a852680ef0efc1f582a700ee1a840ec8162835706ac0f583790dea08e20c9c015077e0af41f581e9102e09e41808193095e036c10f81c18a2e12bc37b80c5063d064e1808005032609cc134833b1e12089c47f82ef0382003c5cf8025074e1c64154814684e70f340f582d483830a440f58272802b0efc15e83eb00be5b440e0840903b2200400a881707961bb426285da802b0fac1df84091002070402f81d9057a5b4400786890dda001410b94b90356005415a41ab83d60de42688238802b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5425494a700c2096c0648bdb068239fc090926a819306c425485e710120dbc0d982070e2a529c1b6825b076e200c0648b55178e2e5c3c281c507ce3ab416493f707a6252c1fe8403113e208a12dcc6503d62f62103c5ed284614b410387448193179c1b7836d036206cc401802b01921c5412d8dc502421d94935425b836606c4401802b01920ed40e184a90bce20241b7836d069a0f84164967107a616f49f983fd0806208c12d88a512ca596c72a43d38362185c22f858e8193185c2f680c910c614b41e98560894712840d880cf034a11fc25485e70c2e0dbc0d994a706da0d346718c8b16d2326467088030592128cb3893e92bba333a254c4c709865bac31785bd0571128e30b96290572128c66744a1834a033c23f85e70c2e0dbc0d994a706da06c41a68da117a6375474c82c909424fa4b1482b91cf2128e2de967110024fca250c407058911fe0d281b3019e529c23e81a5019e11fc2f796eb0c8e52fc36c81b103da033c0d281b3294e31540f58bc888ff0694203847e88fb17d423e849f83d62f4a23fce11019d11f62fa845908f707ac5b4447990363842162c7db27e507260e581c906a503ce07982c488eb4fcc239c5bd0fb64fa415c44718c2e18dc319848b1fed0f2e38c83ca88df185c2238487042e163a13bc1eb04ed11b60fe838888d749440e7918888d30e24233c1f7169511965ce81f7169d11862ba916084172e8c105419588c206545b34463a5ea4b7c20692d687ab4e7c9f2840d277906560ca83d488c3116432243d58c8a116470240678c2e085c03380ea861716fc18540c98c2e0324b1441a5834a2e8c0d2820a855f30840fe8b4c84ef07f4611420b96aa07f461441a583ce033a09dc36b06da09da067c1a5041606cc25483f5055e0f5402a943d28de1c042de85bb02763cf4067445fa7d2153222ed36b269a10349ac445788ae1b221f6c45707d90f8e22b83e288b7115cb6b43dd88ae0f72222c45708890bae23a82ea88b31b0c175408f811e0baa044c08905d5114628882ea889f146c175444b88e20baa21cc46f05d510d623d82ea885b1684175442188d60baa20fc46905d5105e23182ea88271184175441188ba0baa206c45b05d50fce22c82ea87e311fc17543df88fa0baa1edc47905d50e061ce845083db07b41c0402f86d200ba1ebc26111f90cd677a833483e71af40f943d587ea021a1e8c39d09ed0f3e340847286a30d448e343cd801e10321e5c60d106909c60dd82708793085ca4940c98bda185c3a2852d28461ad42b094a3001e03221ddc46d05d50ece7fd959d03010ec63778701174a01621d5c52d0bf657740b78430872f2e840f58c268713307c0f58b98870b07f40fb880d16950e0e3418f9883db07b494f857927cd0e0694893af0aea4efa149c29307021cdc63f913f01ee468a1c0d141243a03dc8d2429385261cec3a0922301ee46aa1bdc6e90bad0cb624e823f0a3e276a17cc2f9111e2f7217cc0e101c631f2148c61705210ad638882b300c50a9e21082b482c32cf459692ad02ca058426c8ba70cf2229c33c8165281e0a9a0b0cb2d02ca503c33c8b3d0be60584b438801054f0cb45854161854e19e42bd878d061e05ec59e96ed0f522bcc0b0929b05f2305439f971685f3258c432810107bd0a9eb768b43165a2cf40b2940f0be60a9c1bd8801163e0be44538b01089e2c6c2868dad26c90dee1538b3d165a0cb638c861115e60f9c071850d0afa51844818b40854f0594a078b0a83af0cb40eb429d917a0a9a094c12903d62dd45ec8bdb178215f45e9413b843e0fc407381670702070409d801504f2184c14e413b82763bc42ec942b01721be41bd88011dca00543b087cc87030ca4577437b971a00521bcc6392b650a9e1538d0e845708ac966417980da05e21bbd47f0c665c24978419d837e06740b2435b8e362f0a0c2c1b7030906860d081a70322437a0d0d2a3031a44da062c89b018a0682139c2730097012c25082ea86b30bac36c804a86a317c40e0434f8b9a14d44348026869300140c48135099253321a0ce7f0eca369a11fc49f047e0baa19dc07b2a61067e0cf82ea83830704ab44335a8e6021a194cfcd00290c7e14b8154863309541594185830a0592185c5c70c650c1e09a92ea836b0c6cb248434819350d4345839729de129c18d402f85960fa4017402d82c61804a07801b00aa04eca15836f057a15ec0648f3d0f161dfc01381b500d61b64292802d00fa055490342c1877e23820ffc78f060e04443c78da11b4a112cb768da703fe006c67782c10dea2eac6c741ff83fe1e3a183c1eb17150c066d08e990eca39e20aac15501cd097e05a83a6819f1e5c067425d852e005212cc36b0945056e0ad88aa847f08fc12e825904be448a173ce9b2bd23752163c2c719c10b96633880318c90b863c28bd885ab1934b5d42cf927e5a720f0c1bb03c10b1e667876519150b061db86a4856b1bdc72742b385660ad463c8cbe856b1bd43798c6e8567393463a86f919b90abea158086854f09bc25942a18e260a7e215804f28450a4e14991490e76453a149c7350e82454a148c82d0c650a2e34a86990d364ca2144c54108bd09de0438aee84eb1c1c33142738da623ac36c4269a6c209a49bb874326e109a69b082690e7a4dba134c73926c1097e12e84632265097611f825908f2) (ReplayFast.packedGroup 6 0x1b54b1482b90082058c2e685350a260dd400d833500ba148c36c80d12e46076c079c0f30bea05741638459060105760ae83891a621392079c46301e606c41ea40f388ba4a148f581e30f1d021e0b380dd0c5a20040158175037a0dac1b686d9010e062c0c980f30a45064e0db86170572067c2e687ef0a2503ce0b38175036e06f41b5836d010e062c2fb8023117e186c079881e831705d40b380dd037a0db430b80230a5a18eca5b829f08560a3c29184c9103e0e3c27b416782ce5aac08d416781ba05d40b38527038a4fcc16281b7037a12bc26887a30bee528a0b3c17508ea046a0aed399276a10449f240dd81ba053631b81e882370dec0b340dd82ea046c06e81bd06da12bcad9816681bb05d403380dc82634d4c1e7934481bb059c08d86f1100200b4128821f01ba09ec00a411b82ea046c03f885c823705d4aef811b068e0db449180eb036e0d6402788250c760574413411b900200ac0ba87a30b0e1604a518019001e1b64025811b037a06dc1b68131099a1eb4279816682631e4c18d82590ab5046e08d813120d20fc47644131886a0f6c768411b89da3b32011c023023630b406381308237062c08d81310c76207a098c02303162004015817502621c5208dc02303ce185c0c581750be21f3c3e886310a46046c0c98275029a0654b7792e9057109d6022815c832b14d40a68fe3007e05441ee419382ea06dc17d86d9299217dcb7794a3033d046e011818b0c2e17c4318852303ce20040158175023614b43a281932c521dbc3ba84310f461c3c9f495df017a1b4400784a7045253344ef81951a663b420a6c02303162004015817502630bec0a6901c804705d40b3801501ce09e42938297089e03c409880230e5e0fda0c5c1e92d56062c1b5850b0e29062eb37817508e9058e0b193f302ea0dac42e81632b66164c3ce86b90dc2148c0c584c5103d062e13a8350829b05d430b836b10ba163c2e6859308ea1ae437082ff2d9a1e241b5872f20b246fc0c58395103e14e40a641938c2e0dac0ba81432c5221740c9450b8be24fca063d5b50c2e05d41b694b72bba06f435a80c68a0f22f468180c117590dd640d81e684073f2400d415986ea0564101437b805a0ca20f2c1e5259d040ea2c810286d3206482f42c185960da41df8dd30581097e12f837a88a3071c1df83e90596154cb0580ad1ee90e16a55902a865f4e7419793d08403113c2288e4c81eb03d40f581d683ef0e1410081f70de63822281c1d703d607c407a813d02c913ee7d3855285b70b6c6c7434d8d461d441a64465ac86583213bc27708c913de400862d0e650fde90581e325310e3e1c783f689eb243c2ad84ef8c92096400c94a289db41941ef907889cb078c949445fa44e067a175c45f05d603dc8f944df89be139469884212269139689383f12761138630b96970d0e0ae226fd13f27c2107c9dc44db889644d488f82dd227d112e225939707e24e72225d55905d64f8212fc25f0bad0ee62258435272d06760ce87930095047e08f8cd284b3192c21784ac81eb03d45ba86f70771058e0b185ef09a217b412c8ad907d20efc1b4900301421024316835889a3058c0ba836b08e606f2262c36b05960efc0c58727037a04fc212416384b2058a257c5bb0b7a12ba12cc5fd0be60964259c13302c912beab1858c84cb196c05f826489474624206919a806f19b401b845a8943143c4a785750ae24a32233c467094215d42bc91fa89431c248de447fa93a1062233d203243215cc8e1445f85d60fc48c44445888a117c903841323f9117e1ed8d3123f1111690291fb082e484a220c44123e247ec2089212888311048f782dd23f911062068d3123e5100e89e91471a6244aa1fec41f07e247f21eec07f007e3f521cbc3972336463c2069188872f0e5c8c3841123190e5e69882dd23090e26900921f082247da02ac0550af507de1cb81f707b90806236820107110abe15781f707f90986133826101a90ff60f58b9a87cf0f9c698840d27410f9e9f3841127350f863508150823f047c64c43dd83fa2d4a121c24311ed0f4e42983e28797185ca6643658a7e3a9445a94a907b90d360ab831d2cc908061fa846703ce08040b243219006338a108c2d512b506461b2819126a215e49b641918ae608420c6c191254a063489d4191834e0644870416982d2543c02f9480846707c40b041c58be601549f9857a836706cc22881c383d62ed20d9c451187d06c616d81fe834b0efc1b7971282431cbc14b80690d3208cc43c88c3088a15ac96d40cf878246ba03fc1b3019e0694a53807f0193127c62f407f87a6033c0d280c90366529c0d8836d07c213a41858121098e0d7c03f9607057a110406d83532c2e16ca090c637092a122c27f81b3059213a41b794a703620db41a686470242070c0e281eb17922f1c5cb8bdb176a2f042f084a50795070e5aa8c6718aa30fc6298c4903861ed430681ed018617a429584a50e825282090c2c900c20c845aa8c6718363154629878d024249ca190c1eb17922e5c1908bda87c3101c0d243d3819e069406481b1080e11c21dbc37703d62f6c5da83b582be2f021bbcc67183612dc8058c488683164c24580ea859318dc03b84910b8a476212dc5ed10360f141bb8636840f122c24391d68193069406786d908fe128425184590bce0dbc0d981b1040e)) (q (ReplayFast.packedGroup 6 0x2820bcc6310141059631680a082c318ac050415d8be602820adc5f10141052e2f780a082430eec9a2401f803e0282076c6492d0902a674f878d1bb1009ea559050800b02842e485c10c66174c1d285cf09ee001405480a10f6e17242e084230c65001605085c90b8218cc3db87b9029602842e483a50ba6173c2e0863309ee1edc34e80272802048440080050f761ee440f80ed037a06fca1b814f02ab35e427c414f8292248445d850300f20af4ab687fb112905265f3801b8036336a076c0a10f721edc2e983a50b9e17242e086330d3a13dc400800507320e7c2458495092252cc2af81ad0286163c37782cf03f20d140c884f1025a095423d4027814204842e483a50ba6173c2e0863309ee1a7440087b70f72207c0138093092a03b40a480db057a1cbc0a741498f721edc00283a30ba617242e085cf02920a5415e832b029d05263db87112812175477d8f0f06323c2a076c0ed01e20af40a4402781421ee43db85c10b9218cc40f81bf004e011c5cf87b902aa1cbc0acc0c5028d05563db82bd28120ad475385d504a63bea096c37718bd009e05081bf037a043c3db85c90b8218cc3dc881f100200143de87bb073e0544182867110ae1dec3948fd1025a01ec01380050ba617242e087b90b9e052415e956d029f03143fd94c282930e8c2e987b70f7204ee06d94af0267037c094412d837e06f408780f3105e013c1828150824b14fc13b4121814217241d285d30b9e1704319869d03f6059208dc2e103fd0416038953081e712740cf40e7aa72414206cc7470141034e420963e815b00cc2aa804a814304cc08d8ae8802f530482840158276022c0b081f1015204ec045809102c2005402c842d002e028436c85f522650246054813b01160584b768017002a02b405086d9046617d406590db228e063c04840ad815204eca538897011605842f9801703e21b6430b85f50c6644cc20381a9221902a609d808b02c217ccb768017078602a415e80ad01b2185c319872f06fa101c112882b01a5036600a8059015a04ec95680a904fe0af40458161294e011cb7680170786071c06c840707f60a142e4954f2c1620dc0a4814f01ce0c940bd40e7850a172431b96ed06fa03c439794a70786071c0d08071092250c4178958f01631fec23340ad8276022c11940a98276022c0b081f1027602a400a80ad00b2022c0b094a7255a011cb76801707860afc0799713100204140588e7101cd02c60588be6820b14f48b58911024a0d1cb3e92db070102c608280b10a3e051409040b18e2202c2090c429075a012c33e8272820b314c38a878f0b3a44e2058c1d701620d7488740f3827617cc0e383c3002a4ab4a5396ed011602a415f8047080e0bdc5f384e9050a1c44aba817f07ae075c2e4914d020a515ca94822e81cf0dfc165821081b31cbc1be8225021e05e4069d13703524442065c2e518bd02a615f83eb0276529c95680470be65bb41e181c701965aa427482852aea465cb1283d70b92553c05440cb815a022c0bd801500b204ec0b094a7255a011cb7680170786101c3d480cb02fe45ac488851f00e2119c08084a0819706340ad81d321b102b609d808b02c2529c95680470be65bb400b83c3038e56cc30b81dd29f218ccaba80d92c4a0ffc20380ad019605542eb83a72936034c17682bf22d6106415d94572a5222ec0ac40cb82fe3b3c0d48ebe811704eca5392ad008e17ccb7680150786071c10181c51f922a7c02a95b3025a0ffc203861729f200b40ee877f2aea02b404580e702ea0d0424a8491091658dc2e781750e2a2154388840707fe0afcad6886f0d2207846e8850901960374159933d27e204849e040cb857e1c4420382c706020074153891e811701540238167104601f60d69636805b1c5430b840707fe13dc011805d104602b43c58027037a5c8c038972d192a03ca00bc08b0102005406584b30a4a00b403e81e9086e1c44203833102ba005c90440cba81e0ca4045c08b02c2071420380ca82cf1c54a7c81c71eea1c4429180ad02cd032e0458161010201542f995b3038a039c31592ad294e011c1018a9f1f925bb400a83c3038e06f43c580cb015a1c4438a804729f2020429183ff02cf208c2eb839f000a059c2c684890892120c34881ba82cf1b6c16f81bb0f4e1d6412f41638d4e15bc40188208117022c0acc1f117cd055630b92ad294e011c2f981c70bae114406940e780aa0db4b37401b997a338c0af8cc4802b00540f4969b28ca218400a9465003617fc3db83c3038e19447ba82a3015a039c1f496a9229a0afa073c0151c32519400d85ff07863dd405684530f6e071c1788589074d006e75c80158036206cb0980148037206c12e881b04f2070440b880102aa115439781330036005407384bd02b255fc0b185248037006c0b3816482c7206c0e0816302cf006c255416390360ca20aec31f0029032ea3a8f2511f6032c0879579004e05cc02a413b802a0a5c15f802d2ad1031e29a82b8805f057409d816302ce207c011817507d206f436a80c701260254017821305a20afc00d815082cf0db440f41638276057440c82c2827705d40b187a10de204ec158834682c720740aec02302ea07a4161836d08e206f206ec1e5045a0812043c46d08d1008e011852701b9008e0b388010056037401181750c2e18b4043807f10ba) (q (ReplayFast.packedGroup 6 0xd4245807d00fe060c12a815f042a1fc40a4415f864a200424585930326094422187a102bd047639a84568013199c0c9809b0916031c03f81b904a200d424a807d0ad6060c9c39353252204740f9932700ca0c4400494e904621a7c14b8faf2775002601e887510ee21acadb86dd043a2bec004826f05ae4ef40f181510e2a19448fe41f389160c9440085930326094422187a102910476245807f092a4d4c06383530572173c2e683250b26072412393270886416419e8337055a3744202835e81030c94400848b018e0d4c15c85330b9e164c01a8495039213fc03e807f023a02049c393af26a64a4433d803d03e64c9c2219059067a1e84133826d277a14fc6298e551cf2197c73f41f3848e019418881f329d208c434f82972c6a4eea0f9c87510d6087457d82d70f024ef2040c3250916164c01a807d00fe060c04081f3042a4d149a8930f007a092c34d822126b25b34a41957b26aa0cac0e993570e6a07f210ac2b90a66164c2b5956b04aa19bc1458027270a4ecc0fc803d192e14dc39a93b52d9a4ec20fcc6d7251d07ce192880109160ae4299819304a200d403e807f061e1fc40af866f268a4d44940930f007a092c34d95bf044221d49ac886b2bea1e02040c3251002122c0638353057214cc2e785930326094401a81c900fa01fc2219059067a1e84133826d02be4d149a893590a7e0204629415f84aa052208ec3251002122c0638353057214cc2e785930326094401a8495039201f403f856b03064b4c96e92df258649d412183e3256623bc2219059067a504418787a104ce09b400492e30a7e020672a8e3f1cf2057c73f407d832606440d4852d10c6219c17d807d013500d60c980350352218c2234035808a00d434781f904f500d61e78369008a01fc040803525be4b0c08e802306ba026c10a878b00de49d4959813183c6093cb9c411d83260da41e7803525be4b74022856b0306024c2488251063e00c410b827b00021acc0d6817525c21a1c333874325c648d40f9836a806b064c1b4841b00fe15ac0c1803526a204c4337811d01261244128831f0062085c9a786b3035a05d49aa86870e864d64923930f0d360daa08ec41b06d201fc0989351008a3f741ed91e5269e017407c917c806b0f3c1b48045023a00d4011835d1fba026c3c591fd00de4a440f1974b264d00d608e8035079e064c1b4807f01261244128831f042e1acc0d681750d0e0c249de925706e24c9a08ec035079e064c1b4804500fe15ac0c1866f04aa04747ea86d5037212441f1821711ea1a1c48d83750d36414208ec25506d201140d682b9042e1244223805d00463f74037811d2a1a45cc07c91dc823b46f407c9160806b0f3c1b4804503064ebc08e9255035a0ae494782170922111c02e943500de46349da8035264904761b483cf275e0954022807f023a1f5c7ea886b0922245401893a727621d0cb7d4375a64e48fc95987d729760f8a1b8c2d9048e559a013c02707c5090e426824307c50dae2a1838507d90da60228071090e026a11bc5b910ea08da1afd64f0b650d4606a80db015e0a8a1a2c35107b60d121a8c35108260eec9c3435186a24e421aec0110032026a1acd35f05ba4d721a8c40d27510d160508d3105ba4e0a198c68104f50abe0a581cb288d03ae29682fa806307940ad814b01a607940d48031068a012c1ac8217032600c40d6858f01d61ad40f2814b02b609d438882bd005e1b6c9d187a6810f021c28282ae806b00d4188853683fb32840fe8b6680630d4403f81b902de07940a5815b028a034c1ac82750e22210415e8031066202543bf80f1051a21a2198d2e906610d66147820a86a306fc147814d080e082a1a2c04f0e410d060a68279091221ca129c253042607041b886b503165a22196c19329dd04861968341082604821a0d347081a4d3a198c0c506620d049e58d3127550d061ed841727650cc69f193bb08264f4a196d35126ba0fcc9a440a181424e3c9c284172729028605093a708224f1a050c3f308724eba016c02d0141031e06380a086570dd4050432986d202820fbc1f70141080e10180a0864f1384050432588e2028218fc46f0141081e10380a085930b24050425b84b6028218cc473014107160e280a0861752dc050430186820282162c2c5014105a60b480a085730ae405042fba3b2028217bc3cb01410bd625480a085bf11e405042d1add60282165c61501410ace1e480a085630cb405041dd83ba0282033c06701410a9ea4080a08547543c05042a19202028214fc30b01410a4614880a0836b06d4050428f864e0282142c2a1014103ae07580a0803b0074050427f8bce028213dc3790141085e10b80a0828b0514050407780ee0282053c0a7014109e69f980a084eb130c05041e783ce0282139d6ed0141097634e80a084b31d9c05042538e8a0282128c6fb014108ce28080a0845b0d7c050422585ea028210fc4e90141084e21580a08423508c05041fba94e0282014c029014107e6b2880a083e350c405041e99f9202820f2d5b30141076e61680a083af340405041d3974e02820e3d2ad01410706b5580a08377385405041b1a58a02820d4d5b501410686b0380a0833f18e405040e981d202820cac4c70141064e30b80a0832317b4050418f8c3202820c6c81b0141062e40c80a082ff147c050417b8c66) (ReplayFast.packedGroup 6 0x127a013c0090006085c0c9802709ae01042c6402789ae064c004800302f2056c10b803500fa01fc2c6858f268a4b4ca4e8387035a4c7c9c58309048e0b1a00bc1930012000c0bc815b006a085c147807d00fe005c013848d0b1a163c1c381ad02ea010418491d504ea09dc088925d0a824ed2020c6832cc1009e0138095051e01fc02081b90f160194105807f03721e2c0a68801032605e40ad814500620a8c1478275057a0d4409985b280cb0514078805f857e0a1c4344041804e00ec24b8449032605e42e1814d035a0c0402082c304ea1e9c36d875b0ffa23fa020c0272ba2051401882a3051e01f40208c95057a021c9e3812527a901060c9817902b6170c2e0814d025e0bf41768267284900ee04a819302f2056c2e0807f02ea1b5401783010f42029c15e822305fa1e22013c497089202540c9817902b6170c2e08031051e01f403f802702ea1b54017830107de1e843ce80a7006e0cdc01d803d89f60bfc3c4403b829a1c54348840503c100de1f7855902ee0542013c031006e125c0c9817902b60514151814d042e01f403f856b03060c9c013858b00be010401d853f07da23c4a3e845b0c7e00f497d403b828a0a8c0c9817902b6085c193805f26ce4bd499882470075017e9e8935f108a4cb494b8311192e323c3798c9a8083017c01d8041123e4ae493d84b5062239342868db680bf4dbc9b984b52af609a472640418076091c48f8205096a55ec7268739266d00ee01d84b5065e4a9caaa96e717be0c4499a403b9c9a143465a4027842e0c9c0188037032605e4147807f0ad6060c3ed81ad004e010402f85410075017e9258081247501069b392f526624f9c9f08247062612ea01dc03b08b622d445c94a910720fb49b392f52662091c21340378cf619cc97d4027a6be4f1c422932d27ae498418985411925005e0048003028a00d401882a3042e0a3c03e807f0306008c1ae809b18660c9c91b80430372005c2c584d7040200049af932d24c2439407740178ad6048436c8016801300d403f806d2e4601c4049806f0046002436c8441264e4a440f193530622306a004c6bd0882002401382dd251604c498f4027a51e4c940fc81e3049e2f7a004d34505ba4d42001c03500fa01fc2b581830006025401f80430082008c013805f006e00249608289258d017e92392452492135c16e924a801306c42b580370d7a0024b4b805f22f64c340e7824b16d1017e144917f01f251048f44037806e4d1426b934a806f1b640d893670a820d545e3402780fe000c02081b9007e06c404a8023008600d403e8183004e5a5c2c584d700be019407280bb006e039c077c24716ba2d84189854127cd039e9988541178d00de01b81cf0a82466a072c1b100ca02ec0d893a108d64c841898b968177095432083d880cb020412a80bb05ba494c032923c8177499c920806586260192040d26d24860c4c123806597be07ac5ae405f8362020402f923324760b7491c405f80ca073c02f4081a2da45bc16e916880cb4ac495b841d2571017e032808125ae017c96c408185ba150498083131721019697a92f900bf093c1898b5c804f5cb4013403783d6314a013c041007e06c404a8043006a15ac0c1847d002f4e1c9d7846324ae463c16c8541024e531447883e4800700d403f856b0306026c2458495000606b40048017270e4ebc92b854100760fb4478947d298a116c33d80e70ce64b7ca6a93b905ae017c093918e802f060c2b5807f006a06b4004878b02ea05bc0c9809b0392005c9c2924f07c623c443587d725a6009c127931f0d0e415479782ad0b9a192478485b2804f15ac9c283e311de24ec8168193006e16349c68697004e18f433380810cd21e5447f822927120c4c07783c705de017c141931f01ca0adc1a74037a93a4c7c34d80270cd202ec9c44017830615ac03f8035035a00240ba809b0cda00dc92a803b00ca4c9434d824f002e109c96e9051122a2464a3e94d108b6151c9da94d505ae07a41b383f50415005e336801680cb06b40c1856b013605d403f8035001200dc92a866d293a415479786930c92019496e8255002e1f5a032c8ff02460af410540378cda0a241f188f512363ad491f90552a121a4c92d802720561cd412a9259017648d2004d34526a24d4c1449246800700d404d8495091601f403f856b030606e400495d101ce0474032934526a24d4c94093590a7e0f9447888ef28fa504422d8037000645f4ae1955523c9047604d848b0572173c2de80c70b2601fc0dc81c908860cf4107966907c2075419a40e781024e1c33b93bc810319b4335938a80cb15ac032932726564c9493f931f0a7e0f8c47888ef28fa504422d8037000645ccae1955523b901960409387275e4a449de8065062214fc1f183d311e2000ca3e845a81031a6c1278027251e039c426400981361254245803500fe15ac0c1808103e6002495992dd25be4b0c1219274801300d40c9809b010207cc324832509160ae4299859304a201f403f800902be4d149a8803d261e092c34d822126b25b349aa811d2ad65a240dd819503ce07da08ed30f0d364a04333830f0fe256fca2b873126ae244c08e41f38916031c1a982b90b9e0c942c9807f0372064c1288495039201f422190590f42099cb3481f30d221f4c38882bd103d07ce17f955282bf0c94400819304a2)))) (q (q (ReplayFast.packedGroup 6 0x384a072c3e701de4e3416e93be81af039c07240c7837e01147ea40a5847e12640278330813b06340a64089851e0152041c52f0ea60a8202fc191026e157202dc03f053e037c10f849501ae0be4797805f03dd014646f82bd044e1b640a6972d091e014402d801501fa1fec86591f5034e0d94ab7922b00bb59d4a71836f018d016e1138195018901460a6972d057a089c46f8eb903a63af40ca815880731c6438e8b82803b0b54b30400f801e1b6426f400f801e106c36c84da801f027401c80f700ba577c076800f266a082402d8083011208bc126813500a21984aa2821124d2468c226922706662164b068693254e486c00e800d063a043405282368107577c99a814b01064f8421a93d10992040c00680fb244e0ec42ba92a681f71a8c041856b0326175c2c192a7063a055c43b95b7116e061c27e926929924fc2007c0ed013a00e407b8083204252c40078fb905ee13240d440ed80721b649ce409d807203dc02e8083013a148c1dc9392813b1c8c0c980ed036a004400794a3013a192418b94ef050903de846903d0d02139a02ec039223e44fc34086ab00ba214418d405d8d561a0476b8083204252c4186800f21925a1417b84c9099e44c407d90be8073020c35e805d223e3b5c89a83db226200e48a594c921a604440a584c90206577c006910101ee15ac0c983490bae08bc2c1824521b90446345840b063600440078723013a0cb201cd13507b644c476b80830072003487a81030d6a583407694a3001e06d2081c14b0992119201cd13507b644c476b86bd01061d4401c814b0992577c88080f70ad6064c1a485d7045e160c1a690dc81ef0ec4913857521b900e676b86bd01060624878870d0a76577c117803921a61c8c0c980ec80bb017408140ed89ea1e4a02ec3df07e24f2402e87230666135490a80f7233901761f883df279241fc041819306924bdc12b805d032214b42eb84c909de0c6c008800f0139017638695df266601748ce81930ad641fc041814b0992175cb218583001a4a8418e815710ee56dc0c380f724ca485402780ed0619040e35e844a81df0f9c9db40e781ce44a4698914481cf107c1f893be81cb44ec9f38421276d03460e6823881430d14050409b80da004c04d40c7a86e215a018c571006102ee0f5837c8057000c21e8193029609440bd8009100214b4433830b044a00ac01e40a79006188a043c19304a201fc04a82d105ea0ca413985bf0f160e341e086b6810311fc36d88ff123d01f603e819304b208b40eb879903161d7c10d8715192a1a42038c1ad03f6064c12c825100cf2004030c3b7019100de01b802d802e0254001843d0326085c13a858f02ea00b201dc003087a124403e803702ea019c148822d007500de248807d00fe072404a8093000610f40c98325018e0ae40dc816506a617342e78267006e10642a9808b0a2500de03f81b9092201f404a8061011600da030c003087a031c1a98267064a200417a82bd07d6064c12c825100c20aec06f808b0251019e248807d012a06b40ba878b293a019c0c5803a80cf064c128807f057a07ec06d826704b21c441f58017053e5ba4a578c952c2e01c406d94092352468c39b80c8807706b40fd8009012a1e2c00180170326094403f80930306200401d806728ae1cbca8482bd01b623fca04814922de45d4123918080cf10f40c99659100207ec12c825100ce0af4133813a80e34dc48d292fd266e091c0cb406787ea03c402f80348077000c21e8009012a005c01681650f16064c0e480930b0a11fc01d806720da03c4062921c80cf1b6c133810300cb0fac0b282bb0166101400285d68077161404a878b02de0724049819301be1fec1f58267057613740ef402d832605e410b8497033e1b6c2c64017800610f40c98495042e09d42c7858d02ea4752004c003007600240d68065087a1b64a2083dd088211f407c84a2801300b4004800b0046064c12c818b000610f415c80670a4621b436c803b002e12fca3c8fe2802f0af400b406f8ff61102016c0090016064c12c8003087a0ae42e885cd00ce031c18c820303d20cd41e184b1005901960b7806d035a0a3c0d880d10a450026004814c80c3212415c403d83261e2c2c282ae8077002c02b814b03260114b4286490046000c21e82d10db621b41ab81ad1fa900d607880c50ff646e48f691d307b24872018c7fb23fd007699a921b05324fba00bc7fb01e21102005c1e70415002613c814b0a45000e0c1807f006a0024001828f00161af400b801d013610e461982dd00860d6492f80bb00010076032814d1002064c0bc815b0b8617040a2803105460a3c03f820b04ea052406483b70daa00bc01d803d0002018410c801c80cb051401882a3004f009c28685171c6d009e72685051cc9005e0048003006a005c0a68801032605e40ad814500620a8c14780272726082c13a8041896e07ac5ed8bb5076a2f4a013c095029a20040c9817902b6051401882a3051e021c080810704ea009c8ab80f1057a04a2013c2752aaa0d4415e80c50b61005e005800900060a3c23e400b8012000c0a2803500620a8c1478017004e4e1c9c881b300824b5c224939100fe4d2c0a68801028a00c4151828f041609d40a48101048e47cc00593208083332c018939d029a20040c9817902b60514151828f041609d401d84b7076e) (q (ReplayFast.packedGroup 6 0x33c8d7821f0716036c3888343046a0022015c0110006015436c802b02fe036410f8499079a101c2028681037e06f4b13810f030205440de8073037e02740018055003a08b4438805d01ee0af4284895480571b64001805500560534247802d00a2069407f81d300ba07c40048b9f2a6a00bc0a88fee805f000c02a8b9f2a6a0544b19402d80a2036a015c00300aa101c01581bd2d7210fc0c0402b880e06fc0de810f031a034c001805500560af41c1818100f2007a015c01d045a4ad40018055013e00aa00ec02f005a000c00e86d902fe00dc35486d3044e065416a403786da06f419f81bf03b6000c02a86a9057a1ddc02e80d30da6155407a80db05aa51dc0c5819703e20b1c8d6402f80063d74b30402d803a1aa4ad8401d800609d400e401181161aac00180110cea06f200fc0f528ee12e200bc10929d5004636c8489000606ac36c84850912027402e8233028a1aacb1f82a306de000c08680078bee523a001c0030db2000c13f80070322010c0d4852d0912123c0aa801f0ea6084a003c00301d6001c1b780112cf2101c20083fb02fa0d040738051005a16dc7f582be8023000c003836f0022005c9838407005b07740e2814d0682036c2478052802f000c003840700a1001e001801703ba09fc0df80070912034c01786a90d5a08b41488801006e04e4023804d173e00e407a82bd005900de0018007091200bc3548291100208b4356827f03ba034c00b803724fa00e404880f4807351dc0a44037800600bc354822d0d5a005c0df81bd02de080c15e88df01de0542017c003002e06fc0de816f02ea1b4c024864d005e00dc10183c1057a237c0a8832905ae1e9c03a4037805e000c00b81bd02ea09fc0ee8007032600dc0ae81e904e6071c1e18127038900de01780030da61a0c00b81bd02ea012413f81dd01a601740df816f02a203d40eb943b28ee20040a4402f80061b4c3418017037a05d4024827f03ba034c02e81bf059a04e40238b9f005e03d4a3b82c7032e46b2017c3c1057a0ca4016c72f0057051c011c0bb0071002607a8062800f000c00b81bd02ea07740df8027042e02943558007029a200413a8148800f1b4c19386830ad9000e045803d04fe000c011802f02ea00da001c03d04fe0024001843d03260644021852d000e0c2c0d6884a801300f4004807f005600b405580db050e021c15e903f0e5e1fec06284b923da474c12391e0805b00f400480950126015c03f8003087a00ac13f802d07820af419480f1069e0ae43c5886900ce0a7a016c03d012600b403f8003087a00ac13f8711057e01f401b803b00e2018414880c909721d040404009801200f2016c03d000610f401680a080af00ac02b8491005900f601e836f04fe101c04881c1020600f4048836f011200cc1b6840704f216f4193827f03821c5412484b88113044406581b7007a09fc079836d01120dbc129961d2d2e03ac00a840708020fec0be82c52d821ad41d396a302360af4140827d2c160994348824900c602f41b195ef028e066411c80d1115d046e06d937904920ad2088c03d01e60db41b780cb04a609fc3c781eb002a046a065c0f30b1609fc01e81af06da07ec044822d0192018406581eb17b2200c5ed41038f1e03f60ff81eb05c1022601e814b080e09e201ec0eb032606fc0de8173007a010c1df812f0112052c0ee82af04f2160c07e80f307260c1a044c089007a010c08181bf056203ccadc91bb01fa50ea044c03d03ae07a416b81bd02ea09fc2c5806110025ba41f581d101e201d201ec111007a06f40ba81bf04fe064c092815d04e6071c1e18089038a080c09c812787fe059a092c10f03260544027804d01e6160c2c5822d0d0e22ec0a48cdb06423382088c03d037a05d40df827f032204f41688067038100f60de8173037e043c075827f03261b2c0ee8111028200f2088c71502a2013c023804d173e03ccaef88bb058e11f49f282eb228503f60c581bd02ea05cc0df80eb032607a409f812f039604440ee82af01fa160c13380f30d425a14324965f024722ec25c4111837a07a40c5880102ea09fc03041038a46067207ec19303ba0abc39780f1018a1fec2c1921707fa432a075c5c1000a079201cc7b100720d6c5bd40e7829a0a44aec82c4810b1fec90e405f86e607ac62a81f518cd010e0f481430086040c086811103ae0dbca1b82cd004e0b24049820704b62004073844707f212540b0805f01d61dcc3bc80fd06a6047415e80850e5e0b8c0d086bb017a09ac376812305ce120405485eb077a0314a1041238e5e0314090d27127ea4dfc9f681a3274904761b783bf062a1822073c04302220dbc1669437077e050c081810d03220794073831521c61822073c04302220dbca1b80930286085c17d92790322158c3bc80e703ca081c0e482c903ae040c08682bd010a1cbc17181a10c121aec1ff811504e104360c2807f037100f601e83aa808707a4021836f0415010e0218143018d010e0a180eb021a01fc0dc806d1faa010c08883bf076504460f4820a821b050c07581b70db2117a081c17f056503f6380825900b103ee3fd836081ef17dc077c2d700eb1cbc3fd80c5219647b490b922d00ea4782060c0ef117a03045db40ef917a3432002c391000903b607680ef041a4632077c57108c103b68b3919f0ae6464a073c1910286) (ReplayFast.packedGroup 6 0x1fc0098029288200b415e823b28f2007c223941f05361abc284402d805a1fec00b8d31003900b639787fb018a485a014c0130caa000c36c8059003600b40d08028805f0fac13082ba805b028c0038655000652fca20809b034200ae01680ec803b1cbc011921c802f1cbc01191fe8027000c00386d9297e016400d8013003a005c014804501464b9c0764029800e000ca5f805500be039200bc00700fe1b6400e80130006148ca5f814b00b20fa449394410052007c26584d92bfa5b2c1a18415002e0d1c04c80bd0efa0e740b081ad0a7215dc3734029808a028c264842501da02640368476803b148c003801b2882000ca5f86d900fe4b6c3d487a507d200a400f8441099657f400e82bb0ff500a616980452d0a109404680828027001ca2086d90a4602e4003800300b200ac00994bf003601fc00f80450992109400e92db057e0fac15d401d80060e541c683a108121e943ac825c8027000c00394bf0db2006c03f83c1003a00a4179801f017a011426484d30eb2004c14a81d907420974204402b8172000c00394bf0db200ac00f802d800e03e4233806d088d00aea2080068053001c15e8a0c804b03b407c8466803f110407c8396803b000c15e89428037000c003805500fe065407482d103ae0ca4a72862f2e5a052c1e0852301b61c4424882bf192a0a5c00cc0f50023247c0cb91a32322462c8bb94d70645003e3888027281201048cc400981ea4672003c00900060154003801906de0db4203814d0a46052c168817b0c8e1714007801101e6510c2268333127e074c26c805f08fa488407c91a68023003c0018019000e101c0a6852302960b44323800502fa0fec200836d06de002426984d5006610bc0e98011299224fc0178757036e498c3758729074e035cb51811f05ce0a4c04b4011800e0064203814d0a46052c00184d307620dbc01984d5001e05ec2e282d10c8e0db402a80090ac606bc00888590666017c064847d05264fe2007c0030032001c203814d0a46052c168864706da0dbc02a8009025603cc06b84d3023e0b9c0e9800f0762116404787150152450c3e084028033001c0018055001206fc0de810f244e08fc079852309921354a64804f0296004c00c8151077e0c1ca1d81610b3100660048003000e06f491380f3037e155c11f8523000a043c00c8161003610c200cc0070012000c0de922701e608fc29184c909aa06fc027801309a6003c0e9810f0036060400c80cf214e22ec6708cdb0dea31da00dc0070012000c0de922701e608fc29184c909aa06fc027801300aa007200cc7af02a6252415f4013829604d402184ea800f0024003823f01e605fc0098407080a05840b2882f037e06f4027810f00321f0c004800701e6004c20381bf000601540de810f009e08fc0bf840502c20594417801902a2155c0c5818d1002001400d81710a3a072c2ad9401015e02cc05a8063052a03d200dc18100f204b445d801a8033000c02195b908760c14160864b0b3212b400c818080270024003823f02fe03cc009804306de5ba4adc882f2375004e14f8009000e08fc0bf80f300060154009836d019e46bc0df81bd01b61fdc1c6804f02da1474a5780f1055a048a009c009000e03cc00180130f523d7416887dd033d004e0be8009000e08fc0bf800501e6000c02a8033003e06fc0db840107f6004c01492af004a074c3b78da9074e1b943ea4025845a08fc0bf84ff004900a6116823f09fe00a4012c0c900c20b940e181eb17822f6c5ec80e3094a029a00fc22d0012000c02a82b10052016400881af021e060400ec079024500460f684f10972017c12b819a800f000c02a80090022053410f8483003a0dbc1b68025021a00ac00f80bf05e219540f8800680570dbc00186472922063c03b85f6803f0fec200817d029a00141d396a32c2a08b4015948f087e17dc0f8802d278600bc4ce801e805f196cb6e402d83a61b9411e402b87f60534002817d0c92194c4b3802b03e224fc3ea81d2805708b4b778029019212e403082e501fa0922012c3fb08020db41b7814d000a05f40018055001206bc03d833b291e065432a8da9074e5a8c0c081172d720becb7780291082007e064829300c1007600880032c2a06fc0de810f00f652b40c0801787d20d0c1c591ae8023000cb0a80550012101c0df81bd021e01eca56801102fe012c1e68181085210540a840118006101c0de807b291e52b419d81bf021e10141ff818b031a2004b0a80110302210432481bd037e000c02a8009030610541a180170a1203143fd808523c2432c1a591f4802f043c5cf81510452053a008c18d0006101c0de807b291e210432481bf080a062c40080090906013c21d8043015a053a004c0090b7a17140bd8407037a000c0df810f080a085c02a880104b2016416885d10b9e1b64a78801104a2007421992b501a6010c2aa802b02e2005c00f82bd2ada05242b38023006217e2008c64d2bc50026008801d00560db40df86d90eee000c02a83e9124e00240bf80d9079a0542004c02b06da004400e81db037a000c02a8171037e1b64004805d004a02641d787770aaa1014400805907d2249c11680d3004e00e407a82bd11be0a5402381510322055407d4025880a53acb1382a5057a1a0424c800502fe090406d802480130074015836d0db2000c02a81db07d2))) (q (ReplayFast.packedGroup 5 0x90430440098006001413a80550e5e03c401182bf0ff6482c0048027029605e2004c5cb0b9216ec00282750006001c02a802301e21cbc0a686ef07fe05149059217004e041c066915b051a582c27182e9002e00ac209811506a50016001800700aa01fc00d8005031a076c0e983c5053e00647e097091d7a10241ca83eb0e5e03c4a5797131e5e0b2c16f849b0126122c0088009004600340f580e3002e00748f691f5242e478403480130d7e2dac4d1400d831a0f1420483eb00465c4c16580f10e5e0034a3d822a80271cbc00e825523a5003617c8b4517c2030c8ad400980460034004854b177500260048e6a802304bc181400d89822fe2004c00918122f8c0b58c12801303840f59419171d001600d8003000e015403f8059002605fc248848b092a00141d483c1077e0afc64a829701ea002445e80c1053a141c4588bab1c99002606d8711001246442b980110ae24594a4e800c800b00140038013092a122c248800300b2006c02a807f2e2646bc15e872f01e2007c0d680230056058c012805b270100ae3978017242e15cc8e0401f800e01fcb8982bd235e000c02c8055003d0096397816301f246ca00fc0f10f5200aa00cc38b24ed0016009817f000e0724002807f07fe10140b08165003e009412f839b00320d4c41b8115037100660b08005000e004c0e483ff080a05fc0b2801f004a097c1cd8801012a000c00d8055004200640a8855300c100660b08005000e004c0e483ff080a05fc0b2801f004a097c1cd80191002125424584910006016400d805500fe06e430482410aa60ce40a4802b057a1c4464a80f5123d00ae39787fb018a005c90b85710241009600381c900fe000c0128353086600a4a9740258226045c0dc401f880a0ffc0038013039200140128531003e0d4c1d3802984c6099c15f4025808600640b28161000e004c24584910392024c0018059003600142eb82fb0abe06b40a982cf015e009200fc39b008600642028801000e004c24a848b02fe072400180590036001402a807f0b9a14c408c8353295e036c75e82bd050e00a40d6801f2cd202c2014c72f000e01fc1fa81830069007e0a48041123d00660b0840507fe001c0098495091612440bf81c901260014001805500fe5a8c05583a701e2585ca9a8297057a0ab403287110eba10cc021840f0031004e36c85230026000c00394bf00b2510400f806f000e510400f801b28ae000ca5f86d9085e135409a82d50036001c03f83f5030600ac0d68034803f006ca2b8003000e52fc36c805500fe0af4a3c801f008a10bc09a868b088e031c21285f70a12562a009c003000e1b64a5f801b00aa) (q (ReplayFast.packedGroup 4 0x40407c8011029605a40bc80010b92172c00784b910865394b0a82ab054a0e042508241022a1822007c00504ea1b6495a800e80231c4406d80f52331003e0038095092600140a2800300aa0944153887d2c8200ba006c00300aa0034064850d178207ac624400d801a1c5c00482bd000a053420283ff04ea000c003805500fe0044156800f05aa23fcb308012801f000c003807f00aa001413a809d00120af40a683ff080a003438b801100d6555400782ad2a6a2e7ca2086ef1002051425081ad023a32540098493054e04a2009c8450971003e0a68801028a0ba4153800e802301548f380111146585490391df049e12e2008cf371e761bbc1b083810f520b541d3810b2cc200a41a98444801b00240018007000a0534377809d04ea015403f800d0022482c08292db06c1004615e9617055a4d8c99780110e2203d49ec4011828a05a40088000801b002415e8005028a000c003805500fe009c0838169001a01acaaa9617055a45c48bc91830023091c25c400d800a001c013814b02f2172c2e4814500120af40b4810700060534377840507fe027413a805500fe02dc00694e528ae0414a3192db055254a42718467074e11140228429035a0454ae084b90192047406e88810a1a0b6a006d15b007e098406a802f074e00841e8961508ce) (ReplayFast.packedGroup 1 0x3002a000c00095708007000c5a48b208007002c000c003000e00140a686ef080a02740a2805500fe002415e800d01be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38332 : (runProg 6 (evenMask 217) (s38332,get4 s38332 0) p38332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h79 h80 h84 h88 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3264,Z6432,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z794 8) 16),(R Z4277 u84 84),Z7142,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u88 Z1643 88),(R (R (R Z5232 u60 60) u79 79) u124 124),Z7847,(R u88 Z1643 88)⟩,⟨Z2382,Z5745,Z2382,Z2382⟩⟩,⟨⟨Z141,Z3530,(R Z6638 u108 108),Z141⟩,⟨(R u88 Z1125 88),(R Z4623 u103 103),Z7344,(R u88 Z1125 88)⟩,⟨Z1840,(R (R Z5336 u84 84) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z5852,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3739,Z6813,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1353,(R (R (R Z4949 u60 60) u84 84) u124 124),Z7555,Z1353⟩,⟨Z2032,(R (R Z5470 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2768,Z6068,Z2768,Z2768⟩⟩,⟨⟨(R Z564 u79 79),Z4115,Z6986,(R Z564 u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z5112 u60 60) u124 124),Z7729,(R u29 Z1473 29)⟩,⟨Z2229,(R (R Z5614 u60 60) u124 124),Z2229,Z2229⟩,⟨(R Z2996 u124 124),Z6222,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3313 u124 124),Z6518,(R u65 Z28 65)⟩,⟨Z928,(R (R Z4410 u60 60) u124 124),Z7161,Z928⟩,⟨Z1734,(R (R Z5260 u79 79) u103 103),Z1734,Z1734⟩,⟨Z2452,(R Z5770 u120 120),Z2452,Z2452⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3591,Z6680,(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1172 u24 24),Z4667,(R Z7378 u108 108),(R Z1172 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5369 u84 84) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2589 49),Z5922,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z478,Z3813,Z6848,Z478⟩,⟨Z1383,(R (R Z5009 u60 60) u124 124),Z7591,Z1383⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5499 u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2809,Z6108,Z2809,Z2809⟩⟩,⟨⟨Z580,Z4168,(R Z7021 u108 108),Z580⟩,⟨(R u93 Z1496 93),(R Z5144 u120 120),Z7757,(R u93 Z1496 93)⟩,⟨Z2251,(R (R (R Z5647 u60 60) u120 120) u124 124),Z2251,Z2251⟩,⟨Z3044,(R Z6268 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,Z6556,(R u65 Z63 65)⟩,⟨(R Z985 u84 84),(R Z4523 u103 103),(R Z7220 u108 108),(R Z985 u84 84)⟩,⟨Z1786,(R Z5283 u79 79),Z1786,Z1786⟩,⟨(R u49 Z2496 49),Z5800,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3647,Z6727,(R u8 Z261 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R (R Z4712 u60 60) u120 120) u124 124),Z7512,(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1946,(R Z5389 u84 84),Z1946,Z1946⟩,⟨Z2644,Z5990,Z2644,Z2644⟩⟩,⟨⟨Z500,Z3856,Z6870,Z500⟩,⟨Z1407,(R (R Z5054 u60 60) u124 124),Z7628,Z1407⟩,⟨Z2151,(R (R Z5548 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2851,Z6146,Z2851,Z2851⟩⟩,⟨⟨Z618,(R Z4198 u79 79),Z7064,Z618⟩,⟨(R u93 Z1528 93),(R (R (R Z5169 u60 60) u103 103) u124 124),Z7788,(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),(R Z5685 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3169,Z6362,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,Z6596,(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R (R Z4580 u60 60) u124 124),Z7266,(R u93 Z1070 93)⟩,⟨Z1823,(R (R Z5308 u79 79) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R Z5830 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3708,Z6777,(R u8 Z308 8)⟩,⟨Z1328,(R (R Z4921 u79 79) u84 84),Z7534,Z1328⟩,⟨Z1970,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z6022,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,Z3884,Z6923,Z531⟩,⟨(R Z1436 u60 60),(R Z5081 u84 84),Z7707,(R Z1436 u60 60)⟩,⟨(R Z2184 u108 108),Z5579,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,Z6178,Z2946,Z2946⟩⟩,⟨⟨Z722,(R Z4234 u79 79),Z7103,Z722⟩,⟨(R u29 Z1566 29),(R (R Z5199 u79 79) u84 84),(R Z7818 u108 108),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z5720,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z6392,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3272,Z6440,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4298 u84 84) u120 120),Z7147,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R (R Z5239 u79 79) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2386 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z157,Z3540,(R Z6652 u108 108),Z157⟩,⟨(R u88 Z1134 88),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7351,(R u88 Z1134 88)⟩,⟨Z1850,(R Z5347 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3762,Z6831,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1357,(R Z4962 u120 120),Z7560,Z1357⟩,⟨Z2038,Z5476,Z2038,Z2038⟩,⟨Z2780,Z6078,Z2780,Z2780⟩⟩,⟨⟨Z568,Z4130,Z6995,Z568⟩,⟨(R u93 Z1484 93),Z5122,Z7736,(R u93 Z1484 93)⟩,⟨Z2233,Z5623,Z2233,Z2233⟩,⟨Z3011,Z6232,Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z6532,Z35⟩,⟨(R Z933 u84 84),Z4442,Z7166,(R Z933 u84 84)⟩,⟨Z1749,(R (R (R Z5265 u60 60) u79 79) u124 124),Z1749,Z1749⟩,⟨Z2456,(R (R Z5776 u60 60) u124 124),Z2456,Z2456⟩⟩,⟨⟨(R u1 Z207 1),Z3615,Z6684,(R u1 Z207 1)⟩,⟨(R u88 Z1178 88),(R (R Z4683 u60 60) u124 124),Z7384,(R u88 Z1178 88)⟩,⟨(R u109 Z1906 109),(R Z5376 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z5958,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3824,Z6854,Z483⟩,⟨Z1391,(R (R Z5026 u60 60) u124 124),Z7601,Z1391⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5506 u60 60) u124 124),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6120,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4176 u120 120),Z7026,(R u16 Z584 16)⟩,⟨Z1500,(R (R Z5154 u60 60) u124 124),Z7770,Z1500⟩,⟨(R Z2266 u60 60),Z5658,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3048 u124 124),Z6276,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,Z6568,(R u65 Z67 65)⟩,⟨Z992,Z4536,(R Z7241 u108 108),Z992⟩,⟨Z1799,(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2506 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3656,Z6743,Z281⟩,⟨(R u29 Z1255 29),(R Z4720 u120 120),Z7516,(R u29 Z1255 29)⟩,⟨Z1951,(R Z5397 u84 84),Z1951,Z1951⟩,⟨Z2651,Z5998,Z2651,Z2651⟩⟩,⟨⟨Z506,Z3868,Z6874,Z506⟩,⟨Z1411,(R Z5062 u79 79),(R Z7690 u108 108),Z1411⟩,⟨Z2157,Z5558,Z2157,Z2157⟩,⟨(R Z2864 u24 24),Z6153,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4210 u79 79),Z7085,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5180 u60 60) u124 124),(R Z7798 u108 108),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),(R Z5694 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3181,Z6369,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,Z6606,(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R Z4592 u103 103),Z7278,(R u93 Z1083 93)⟩,⟨Z1827,(R Z5312 u79 79),Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z326,Z3718,Z6797,Z326⟩,⟨Z1335,(R Z4926 u79 79),Z7540,Z1335⟩,⟨Z1974,Z5434,Z1974,Z1974⟩,⟨(R u113 Z2726 113),Z6030,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z536,Z4051,Z6949,Z536⟩,⟨Z1440,(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z7714 u108 108),Z1440⟩,⟨(R Z2188 u108 108),(R (R Z5585 u60 60) u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2969 u60 60),Z6192,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4240 u79 79) u120 120),(R Z7121 u108 108),(R u16 Z778 16)⟩,⟨(R u93 Z1580 93),(R Z5209 u79 79),(R Z7825 u108 108),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),(R Z5726 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3233,Z6408,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3279,Z6496,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4310 u84 84),Z7151,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5245 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2396 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z165,Z3564,Z6662,Z165⟩,⟨Z1139,(R Z4646 u103 103),Z7364,Z1139⟩,⟨Z1857,(R (R Z5355 u84 84) u103 103),Z1857,Z1857⟩,⟨Z2574,(R Z5865 u120 120),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z3769,Z6835,(R u65 Z440 65)⟩,⟨Z1368,Z4974,Z7580,Z1368⟩,⟨(R u8 Z2043 8),(R Z5481 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2784 u120 120),Z6088,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 Z572 16),Z4148,Z7004,(R u16 Z572 16)⟩,⟨(R u93 Z1488 93),Z5131,Z7742,(R u93 Z1488 93)⟩,⟨(R Z2238 u108 108),Z5633,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3021 u60 60),Z6244,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,Z6540,(R u1 Z39 1)⟩,⟨Z957,Z4463,(R Z7181 u108 108),Z957⟩,⟨Z1756,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1756,Z1756⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5787 u60 60) u124 124),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z6694,(R u65 Z232 65)⟩,⟨(R u88 Z1182 88),Z4691,Z7491,(R u88 Z1182 88)⟩,⟨Z1930,(R Z5380 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2613 113),Z5966,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z3830,Z6858,Z489⟩,⟨Z1395,Z5037,(R Z7612 u108 108),Z1395⟩,⟨(R u109 Z2116 109),(R Z5524 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6132,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z599,Z4182,Z7030,Z599⟩,⟨(R u29 Z1504 29),Z5160,(R Z7777 u108 108),(R u29 Z1504 29)⟩,⟨(R u45 Z2298 45),(R Z5668 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,Z6284,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,Z6578,(R u65 Z71 65)⟩,⟨Z999,(R (R Z4544 u60 60) u124 124),Z7251,Z999⟩,⟨(R Z1814 u103 103),(R Z5293 u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3675,(R Z6757 u108 108),Z291⟩,⟨(R u93 Z1292 93),(R (R Z4727 u60 60) u124 124),Z7521,(R u93 Z1292 93)⟩,⟨Z1960,(R Z5401 u84 84),Z1960,Z1960⟩,⟨(R (R Z2675 u120 120) u124 124),Z6006,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z510,Z3876,Z6879,Z510⟩,⟨Z1415,(R Z5068 u79 79),(R Z7698 u108 108),Z1415⟩,⟨Z2161,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6158,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4219 u79 79),Z7089,(R u16 Z683 16)⟩,⟨(R u93 Z1536 93),Z5186,Z7803,(R u93 Z1536 93)⟩,⟨(R u109 Z2324 109),Z5700,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3197,(R Z6374 u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,Z6616,(R u65 Z118 65)⟩,⟨Z1114,(R Z4607 u120 120),Z7288,Z1114⟩,⟨Z1831,(R Z5320 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z5842,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3726,Z6801,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1343,(R (R Z4933 u79 79) u120 120),Z7544,Z1343⟩,⟨Z1984,Z5441,Z1984,Z1984⟩,⟨Z2742,Z6046,Z2742,Z2742⟩⟩,⟨⟨Z546,Z4066,Z6955,Z546⟩,⟨(R (R Z1461 u84 84) u124 124),Z5097,Z7719,(R (R Z1461 u84 84) u124 124)⟩,⟨Z2197,Z5593,Z2197,Z2197⟩,⟨Z2979,Z6204,Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4246 u79 79),(R Z7130 u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5218 u79 79) u120 120),Z7834,(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),(R Z5730 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,Z6416,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3300,Z6510,(R u65 Z24 65)⟩,⟨Z894,(R (R Z4359 u60 60) u124 124),(R Z7156 u108 108),Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5254 u79 79) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2411 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3582,Z6672,(R Z189 u72 72)⟩,⟨Z1167,Z4652,Z7373,Z1167⟩,⟨(R Z1866 u108 108),(R (R (R Z5360 u60 60) u84 84) u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2578 49),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3797,Z6840,(R u65 Z452 65)⟩,⟨Z1375,Z4986,Z7584,Z1375⟩,⟨(R u8 Z2048 8),(R Z5490 u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2795,Z6096,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z576 16),(R Z4159 u103 103),Z7011,(R u16 Z576 16)⟩,⟨(R u93 Z1492 93),Z5139,(R Z7751 u108 108),(R u93 Z1492 93)⟩,⟨Z2243,(R (R Z5640 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3037,Z6258,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,Z6548,(R u1 Z43 1)⟩,⟨Z979,Z4511,(R Z7208 u108 108),Z979⟩,⟨Z1762,(R Z5279 u79 79),Z1762,Z1762⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z5795 u103 103),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z247,Z3641,Z6708,Z247⟩,⟨Z1193,Z4706,Z7495,Z1193⟩,⟨Z1940,(R Z5385 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z5978,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z496,Z3848,(R Z6866 u108 108),Z496⟩,⟨Z1402,(R (R Z5048 u60 60) u124 124),Z7620,Z1402⟩,⟨Z2133,(R (R Z5539 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2843,Z6139,Z2843,Z2843⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4187,Z7049,(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z5164,Z7782,(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),Z5673,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6350,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,Z6586,(R u1 Z90 1)⟩,⟨Z1009,Z4555,Z7260,Z1009⟩,⟨Z1819,(R (R (R Z5304 u60 60) u79 79) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2514 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3684,(R Z6772 u108 108),(R Z296 u72 72)⟩,⟨Z1321,(R Z4904 u79 79),Z7529,Z1321⟩,⟨Z1966,(R Z5410 u84 84),Z1966,Z1966⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6014,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z519,Z3880,Z6896,Z519⟩,⟨Z1421,(R Z5073 u84 84),Z7702,Z1421⟩,⟨Z2179,(R Z5573 u120 120),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z6166,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4224 u79 79) u103 103),Z7094,(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5190 u60 60) u124 124),Z7808,(R u29 Z1556 29)⟩,⟨Z2329,(R (R Z5705 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3206,Z6382,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R Z6630 u108 108),(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),Z4615,(R Z7313 u108 108),(R Z1119 u24 24)⟩,⟨Z1835,(R Z5325 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2531 49),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3733,Z6808,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1348,(R Z4942 u84 84),(R Z7550 u108 108),Z1348⟩,⟨Z1999,Z5452,Z1999,Z1999⟩,⟨Z2754,Z6058,Z2754,Z2754⟩⟩,⟨⟨(R Z560 u79 79),Z4087,Z6967,(R Z560 u79 79)⟩,⟨(R u29 Z1468 29),Z5101,Z7725,(R u29 Z1468 29)⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨Z2992,Z6214,Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4251 u79 79),Z7137,(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1628 u24 24),(R (R Z5227 u79 79) u103 103),Z7842,(R Z1628 u24 24)⟩,⟨(R u109 Z2362 109),Z5737,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3259,(R Z6424 u108 108),Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3266,Z6434,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z795 8) 16),(R Z4280 u84 84),Z7143,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1645,(R Z5233 u79 79),Z7848,Z1645⟩,⟨(R u45 Z2383 45),Z5746,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3531,(R Z6640 u108 108),(R u8 Z147 8)⟩,⟨Z1128,(R Z4627 u103 103),(R Z7346 u108 108),Z1128⟩,⟨Z1845,(R Z5340 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2552 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3756,Z6815,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1354,(R Z4950 u84 84),Z7556,Z1354⟩,⟨Z2033,(R Z5473 u103 103),Z2033,Z2033⟩,⟨Z2769,Z6072,Z2769,Z2769⟩⟩,⟨⟨Z565,Z4119,Z6988,Z565⟩,⟨(R u29 Z1474 29),Z5114,Z7733,(R u29 Z1474 29)⟩,⟨Z2230,Z5620,Z2230,Z2230⟩,⟨Z2997,Z6224,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3314 u120 120),Z6520,(R u65 Z29 65)⟩,⟨(R Z930 u84 84),(R (R Z4411 u60 60) u124 124),Z7163,(R Z930 u84 84)⟩,⟨Z1735,(R Z5261 u79 79),Z1735,Z1735⟩,⟨(R u16 Z2453 16),(R (R Z5771 u60 60) u124 124),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z194,Z3595,Z6681,Z194⟩,⟨(R Z1173 u24 24),(R Z4679 u120 120),(R Z7379 u108 108),(R Z1173 u24 24)⟩,⟨Z1871,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R Z5926 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z479,Z3814,(R Z6849 u108 108),Z479⟩,⟨Z1388,Z5014,Z7597,Z1388⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5500 u60 60) u124 124),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2810,Z6114,Z2810,Z2810⟩⟩,⟨⟨Z581,Z4170,Z7022,Z581⟩,⟨(R u93 Z1497 93),(R (R Z5145 u60 60) u124 124),Z7761,(R u93 Z1497 93)⟩,⟨Z2253,(R Z5648 u120 120),Z2253,Z2253⟩,⟨Z3045,Z6270,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z6560,(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R Z4524 u103 103),Z7221,(R Z986 u84 84)⟩,⟨Z1788,(R (R Z5286 u79 79) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2497 49),Z5801,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3649,Z6734,(R u8 Z262 8)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R Z4715 u120 120),Z7513,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1947,(R (R (R Z5393 u84 84) u103 103) u120 120),Z1947,Z1947⟩,⟨Z2647,Z5992,Z2647,Z2647⟩⟩,⟨⟨Z501,Z3857,Z6871,Z501⟩,⟨Z1408,(R (R Z5055 u60 60) u124 124),Z7629,Z1408⟩,⟨Z2152,(R Z5551 u103 103),Z2152,Z2152⟩,⟨Z2852,Z6148,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4203 u79 79),Z7066,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5171 u103 103),Z7789,(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),Z5688,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3176,Z6364,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z6600,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4583,Z7271,(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z5309 u79 79) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R Z5831 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3710,Z6793,(R u8 Z309 8)⟩,⟨Z1330,(R Z4922 u79 79),Z7536,Z1330⟩,⟨Z1971,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6024,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z533,Z3885,(R Z6925 u108 108),Z533⟩,⟨(R Z1437 u60 60),(R Z5082 u84 84),Z7708,(R Z1437 u60 60)⟩,⟨(R Z2185 u108 108),Z5580,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2952,Z6180,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z729 16),(R Z4236 u79 79),Z7106,(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5200 u79 79) u84 84) u103 103),(R Z7819 u108 108),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3216,Z6394,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3273,Z6442,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4299 u84 84) u120 120),Z7148,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5242 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2393 45),(R (R Z5751 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3542,Z6654,(R u8 Z158 8)⟩,⟨(R u88 Z1135 88),(R (R (R Z4640 u60 60) u103 103) u124 124),Z7353,(R u88 Z1135 88)⟩,⟨Z1851,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3763,(R Z6832 u108 108),(R (R u8 Z376 8) u24 24)⟩,⟨Z1358,(R (R Z4963 u60 60) u124 124),Z7565,Z1358⟩,⟨(R u8 Z2039 8),(R (R Z5478 u60 60) u124 124),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2781 u120 120),Z6080,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z569,Z4134,Z6996,Z569⟩,⟨(R u93 Z1485 93),(R (R Z5124 u60 60) u124 124),Z7738,(R u93 Z1485 93)⟩,⟨Z2235,(R Z5625 u103 103),Z2235,Z2235⟩,⟨Z3012,Z6238,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,Z6534,(R u1 Z36 1)⟩,⟨Z934,(R Z4455 u120 120),Z7167,Z934⟩,⟨Z1750,(R Z5267 u79 79),Z1750,Z1750⟩,⟨Z2469,(R (R Z5780 u60 60) u124 124),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z221 65),Z3619,Z6688,(R u65 Z221 65)⟩,⟨(R u88 Z1179 88),Z4687,Z7386,(R u88 Z1179 88)⟩,⟨(R u109 Z1917 109),(R Z5377 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2604 113),Z5960,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z485,Z3826,Z6855,Z485⟩,⟨Z1392,(R (R Z5032 u103 103) u120 120),Z7602,Z1392⟩,⟨(R u45 Z2084 45),(R (R Z5507 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u120 120),Z6126,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z585,(R (R Z4178 u60 60) u124 124),Z7027,Z585⟩,⟨(R u29 Z1501 29),Z5155,Z7772,(R u29 Z1501 29)⟩,⟨(R Z2267 u60 60),(R (R Z5660 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3049 u124 124),Z6278,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,Z6572,(R u65 Z68 65)⟩,⟨Z993,(R Z4539 u120 120),Z7242,Z993⟩,⟨Z1800,(R (R Z5290 u79 79) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z5809,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3671,Z6744,Z282⟩,⟨(R u93 Z1281 93),(R (R Z4722 u60 60) u124 124),Z7517,(R u93 Z1281 93)⟩,⟨Z1954,(R Z5398 u84 84),Z1954,Z1954⟩,⟨(R Z2652 u60 60),Z6000,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z507,Z3873,Z6875,Z507⟩,⟨Z1412,(R Z5064 u79 79),Z7691,Z1412⟩,⟨Z2158,(R Z5560 u103 103),Z2158,Z2158⟩,⟨(R Z2865 u24 24),Z6154,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4211 u79 79),Z7086,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5183 u120 120),(R Z7799 u108 108),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3182,Z6370,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z6608,(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z4595,Z7280,(R u93 Z1088 93)⟩,⟨Z1828,(R Z5314 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3719,Z6798,(R (R Z347 u72 72) u79 79)⟩,⟨Z1336,(R Z4928 u79 79),Z7541,Z1336⟩,⟨Z1975,Z5438,Z1975,Z1975⟩,⟨Z2731,Z6032,Z2731,Z2731⟩⟩,⟨⟨Z537,(R Z4054 u79 79),Z6951,Z537⟩,⟨Z1442,(R Z5087 u84 84),(R Z7715 u108 108),Z1442⟩,⟨Z2189,Z5586,Z2189,Z2189⟩,⟨(R Z2970 u60 60),Z6194,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R (R Z4242 u60 60) u79 79) u124 124),Z7122,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1581 93),(R Z5213 u79 79),(R Z7826 u108 108),(R u93 Z1581 93)⟩,⟨(R u45 Z2339 45),(R Z5727 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,Z6410,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,Z6500,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4336,(R Z7152 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5250 u79 79) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2397 45),Z5759,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z176,Z3566,Z6664,Z176⟩,⟨Z1140,(R Z4647 u103 103),Z7367,Z1140⟩,⟨Z1860,(R Z5356 u84 84),Z1860,Z1860⟩,⟨Z2575,(R (R Z5866 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z441 65),Z3793,Z6836,(R u65 Z441 65)⟩,⟨Z1369,(R Z4975 u120 120),(R Z7581 u108 108),Z1369⟩,⟨Z2044,(R Z5483 u103 103),Z2044,Z2044⟩,⟨Z2785,Z6090,Z2785,Z2785⟩⟩,⟨⟨Z573,Z4151,Z7007,Z573⟩,⟨(R u93 Z1489 93),Z5132,Z7743,(R u93 Z1489 93)⟩,⟨(R Z2239 u108 108),(R Z5634 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3022 u60 60),Z6252,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R Z6542 u108 108),(R u1 Z40 1)⟩,⟨Z959,Z4474,Z7205,Z959⟩,⟨Z1759,(R Z5275 u79 79),Z1759,Z1759⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5791 u103 103),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,Z6696,(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),(R (R Z4698 u60 60) u124 124),Z7492,(R u88 Z1184 88)⟩,⟨Z1934,(R Z5381 u84 84),Z1934,Z1934⟩,⟨(R u113 Z2614 113),Z5968,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z3842,(R Z6863 u108 108),Z491⟩,⟨Z1396,(R (R Z5039 u60 60) u124 124),(R Z7613 u108 108),Z1396⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2839 u103 103),Z6134,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z605,Z4183,Z7033,Z605⟩,⟨(R u29 Z1505 29),(R Z5161 u120 120),(R Z7778 u108 108),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6286,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3413,Z6580,Z87⟩,⟨Z1003,Z4547,Z7255,Z1003⟩,⟨Z1815,(R (R (R Z5295 u60 60) u79 79) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z5816,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3677,Z6759,Z293⟩,⟨(R u93 Z1293 93),(R (R Z4728 u60 60) u124 124),Z7522,(R u93 Z1293 93)⟩,⟨Z1962,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1962,Z1962⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6008,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z511,Z3877,Z6880,Z511⟩,⟨Z1416,(R (R Z5069 u79 79) u120 120),Z7699,Z1416⟩,⟨Z2162,(R Z5564 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6160,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4220 u79 79),Z7091,(R u16 Z684 16)⟩,⟨Z1553,(R (R (R Z5187 u60 60) u120 120) u124 124),Z7804,Z1553⟩,⟨(R u109 Z2325 109),Z5701,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3199,(R Z6376 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,Z6620,(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),(R Z4608 u120 120),Z7292,(R Z1116 u24 24)⟩,⟨Z1832,(R Z5322 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R Z5843 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3729,Z6803,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1344,(R (R (R Z4934 u60 60) u79 79) u124 124),Z7545,Z1344⟩,⟨Z1987,Z5449,Z1987,Z1987⟩,⟨Z2748,Z6048,Z2748,Z2748⟩⟩,⟨⟨Z547,Z4071,Z6962,Z547⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5098 u120 120),Z7720,(R (R Z1463 u84 84) u124 124)⟩,⟨Z2198,(R Z5594 u120 120),Z2198,Z2198⟩,⟨Z2982,(R Z6208 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z783 16),(R Z4247 u79 79),Z7131,(R u16 Z783 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z5219 u60 60) u79 79) u124 124),Z7835,(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),(R Z5731 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3243,Z6418,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3306,Z6512,(R u65 Z25 65)⟩,⟨Z906,Z4368,Z7158,Z906⟩,⟨Z1712,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2420 109),(R Z5766 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3585,Z6674,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),(R (R Z4662 u60 60) u124 124),Z7375,(R Z1169 u24 24)⟩,⟨Z1867,(R Z5361 u84 84),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3799,(R Z6841 u108 108),Z455⟩,⟨Z1377,(R (R Z4988 u60 60) u124 124),Z7585,Z1377⟩,⟨(R u8 Z2049 8),(R (R Z5491 u60 60) u124 124),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2796,Z6100,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z577 16),(R Z4160 u103 103),(R Z7016 u108 108),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),(R Z5140 u103 103),(R Z7752 u108 108),(R u93 Z1493 93)⟩,⟨Z2244,(R Z5643 u120 120),Z2244,Z2244⟩,⟨Z3038,Z6260,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3331,Z6550,(R u1 Z44 1)⟩,⟨Z980,Z4515,Z7209,Z980⟩,⟨Z1763,(R Z5280 u79 79),Z1763,Z1763⟩,⟨(R u49 Z2490 49),Z5797,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3642,Z6712,(R u8 Z250 8)⟩,⟨Z1200,(R (R (R Z4709 u60 60) u120 120) u124 124),Z7496,Z1200⟩,⟨Z1941,(R (R Z5386 u84 84) u120 120),Z1941,Z1941⟩,⟨Z2626,Z5980,Z2626,Z2626⟩⟩,⟨⟨Z497,Z3850,(R Z6867 u108 108),Z497⟩,⟨Z1403,Z5049,Z7622,Z1403⟩,⟨Z2136,Z5541,Z2136,Z2136⟩,⟨Z2845,Z6140,Z2845,Z2845⟩⟩,⟨⟨(R Z615 u108 108),Z4188,Z7054,(R Z615 u108 108)⟩,⟨(R u29 Z1509 29),(R Z5166 u103 103),Z7783,(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),Z5675,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6352,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,Z6588,(R u1 Z91 1)⟩,⟨Z1042,Z4566,Z7261,Z1042⟩,⟨Z1820,(R Z5305 u79 79),Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R Z5827 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3686,Z6773,(R Z297 u72 72)⟩,⟨Z1322,(R Z4905 u84 84),Z7531,Z1322⟩,⟨Z1967,(R (R (R (R Z5412 u60 60) u84 84) u120 120) u124 124),Z1967,Z1967⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6016,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z522,Z3881,Z6897,Z522⟩,⟨Z1424,(R Z5075 u84 84),Z7703,Z1424⟩,⟨Z2180,Z5576,Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z6168,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4229 u79 79),Z7096,(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5191 u60 60) u124 124),Z7809,(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3207,Z6384,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R Z6632 u108 108),(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),Z4616,Z7314,(R Z1121 u24 24)⟩,⟨Z1836,(R Z5330 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2532 49),(R Z5848 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3735,Z6810,(R u8 Z357 8)⟩,⟨Z1349,(R Z4945 u84 84),Z7552,Z1349⟩,⟨Z2001,Z5459,Z2001,Z2001⟩,⟨Z2755,Z6060,Z2755,Z2755⟩⟩,⟨⟨(R Z561 u79 79),(R Z4092 u103 103),Z6982,(R Z561 u79 79)⟩,⟨(R u29 Z1470 29),(R Z5107 u103 103),Z7726,(R u29 Z1470 29)⟩,⟨Z2210,(R (R Z5605 u60 60) u124 124),Z2210,Z2210⟩,⟨(R Z2993 u124 124),Z6216,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4252 u79 79),(R Z7138 u108 108),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u88 Z1637 88),(R Z5229 u79 79),Z7844,(R u88 Z1637 88)⟩,⟨(R u109 Z2363 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3260,Z6426,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3267,Z6436,(R u1 Z6 1)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R Z4284 u84 84) u103 103),(R Z7145 u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u88 Z1647 88),(R Z5234 u79 79),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2384 45),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z153 8),Z3536,(R Z6644 u108 108),(R u8 Z153 8)⟩,⟨(R u88 Z1132 88),(R (R Z4635 u103 103) u120 120),Z7347,(R u88 Z1132 88)⟩,⟨Z1847,(R Z5342 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3758,Z6817,(R u8 Z366 8)⟩,⟨Z1355,(R Z4951 u84 84),Z7558,Z1355⟩,⟨(R u8 Z2034 8),Z5474,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2770,(R Z6074 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z566 16),(R Z4123 u79 79),Z6992,(R u16 Z566 16)⟩,⟨(R u29 Z1477 29),Z5120,(R Z7734 u108 108),(R u29 Z1477 29)⟩,⟨Z2231,(R Z5621 u120 120),Z2231,Z2231⟩,⟨(R Z2998 u124 124),Z6226,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3315 u120 120) u124 124),Z6524,(R u65 Z30 65)⟩,⟨(R Z931 u84 84),Z4418,Z7164,(R Z931 u84 84)⟩,⟨Z1736,(R Z5263 u79 79),Z1736,Z1736⟩,⟨(R u16 Z2454 16),Z5772,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,Z6682,(R u1 Z195 1)⟩,⟨(R u88 Z1175 88),(R Z4680 u120 120),(R Z7381 u108 108),(R u88 Z1175 88)⟩,⟨(R u45 Z1873 45),(R Z5373 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),Z5954,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z481,Z3818,Z6850,Z481⟩,⟨Z1389,(R (R Z5018 u60 60) u124 124),(R Z7598 u108 108),Z1389⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5501,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2828,Z6116,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z582 16),(R Z4174 u120 120),Z7023,(R u16 Z582 16)⟩,⟨(R u93 Z1498 93),Z5148,Z7764,(R u93 Z1498 93)⟩,⟨Z2264,(R (R Z5650 u60 60) u124 124),Z2264,Z2264⟩,⟨(R Z3046 u124 124),Z6272,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,Z6562,(R u65 Z65 65)⟩,⟨Z988,Z4527,Z7238,Z988⟩,⟨Z1789,(R (R Z5287 u79 79) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2502 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3651,Z6737,(R u8 Z263 8)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R Z4716 u120 120),Z7514,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1948,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1948,Z1948⟩,⟨(R Z2649 u60 60),Z5994,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z502,Z3861,Z6872,Z502⟩,⟨Z1409,(R (R Z5057 u79 79) u84 84),Z7688,Z1409⟩,⟨Z2154,Z5554,Z2154,Z2154⟩,⟨Z2854,Z6150,Z2854,Z2854⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4206 u79 79),Z7082,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z5173,Z7790,(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3179,Z6366,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R Z6602 u108 108),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4587,(R Z7273 u108 108),(R u93 Z1077 93)⟩,⟨Z1825,(R (R (R Z5310 u60 60) u79 79) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3712,Z6795,(R u8 Z310 8)⟩,⟨Z1332,(R Z4923 u79 79),Z7537,Z1332⟩,⟨Z1972,Z5426,Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6026,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z534,Z3886,Z6927,Z534⟩,⟨(R Z1438 u60 60),(R Z5083 u84 84),Z7711,(R Z1438 u60 60)⟩,⟨(R Z2186 u108 108),(R (R (R Z5581 u60 60) u120 120) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6182,Z2965,Z2965⟩⟩,⟨⟨Z741,(R (R Z4238 u79 79) u120 120),Z7119,Z741⟩,⟨(R u29 Z1568 29),(R (R Z5203 u79 79) u84 84),(R Z7820 u108 108),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),Z5724,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3228,Z6400,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3274,Z6444,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7149,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5243 u79 79) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),Z5754,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3543,Z6656,(R u8 Z159 8)⟩,⟨(R u88 Z1137 88),(R Z4643 u103 103),Z7362,(R u88 Z1137 88)⟩,⟨Z1854,(R Z5353 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2557 113),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,Z6833,(R u1 Z408 1)⟩,⟨Z1359,Z4964,Z7578,Z1359⟩,⟨(R u8 Z2040 8),Z5479,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2782 u120 120),Z6082,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),Z4143,(R Z7002 u108 108),(R u16 Z570 16)⟩,⟨(R u93 Z1486 93),Z5128,Z7739,(R u93 Z1486 93)⟩,⟨(R Z2236 u108 108),(R Z5627 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,Z6240,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,Z6536,(R u1 Z37 1)⟩,⟨Z936,(R (R Z4458 u60 60) u124 124),Z7168,Z936⟩,⟨Z1751,(R (R Z5269 u79 79) u103 103),Z1751,Z1751⟩,⟨Z2475,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z6690,(R u65 Z226 65)⟩,⟨(R u88 Z1180 88),Z4688,Z7390,(R u88 Z1180 88)⟩,⟨(R Z1920 u103 103),(R (R Z5378 u84 84) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),Z5962,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z486,Z3827,(R Z6856 u108 108),Z486⟩,⟨Z1393,(R (R (R Z5033 u60 60) u103 103) u124 124),Z7606,Z1393⟩,⟨(R u109 Z2110 109),Z5516,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6128,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z593,(R (R Z4179 u60 60) u124 124),Z7028,Z593⟩,⟨(R u29 Z1502 29),(R Z5157 u103 103),Z7774,(R u29 Z1502 29)⟩,⟨(R Z2268 u60 60),Z5665,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3050 u124 124),Z6280,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R Z6574 u108 108),(R u65 Z69 65)⟩,⟨Z997,(R (R Z4542 u60 60) u124 124),Z7243,Z997⟩,⟨(R Z1812 u103 103),(R (R Z5291 u79 79) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3672,Z6748,Z283⟩,⟨(R u93 Z1286 93),(R (R Z4723 u60 60) u124 124),Z7518,(R u93 Z1286 93)⟩,⟨Z1956,(R (R Z5399 u84 84) u120 120),Z1956,Z1956⟩,⟨(R Z2653 u60 60),(R Z6002 u108 108),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z508,Z3874,Z6876,Z508⟩,⟨Z1413,(R (R Z5065 u79 79) u103 103),Z7694,Z1413⟩,⟨Z2159,(R Z5561 u103 103),Z2159,Z2159⟩,⟨(R Z2866 u24 24),Z6155,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z671,(R Z4212 u79 79),Z7087,Z671⟩,⟨(R u93 Z1534 93),(R (R Z5184 u60 60) u124 124),(R Z7801 u108 108),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),Z5697,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,Z6371,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,Z6610,(R u65 Z116 65)⟩,⟨Z1091,Z4599,Z7281,Z1091⟩,⟨Z1829,(R Z5317 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2525 49),(R Z5837 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3721,(R Z6799 u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1341,(R (R Z4929 u79 79) u103 103),Z7542,Z1341⟩,⟨Z1976,(R Z5439 u120 120),Z1976,Z1976⟩,⟨Z2734,Z6034,Z2734,Z2734⟩⟩,⟨⟨Z541,(R Z4055 u79 79),(R Z6952 u108 108),Z541⟩,⟨Z1445,Z5089,(R Z7716 u108 108),Z1445⟩,⟨Z2193,Z5588,Z2193,Z2193⟩,⟨(R Z2972 u60 60),Z6196,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4243 u60 60) u79 79) u124 124),Z7124,(R u16 Z780 16)⟩,⟨(R u93 Z1583 93),(R Z5216 u79 79),(R Z7828 u108 108),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),(R (R Z5728 u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3235,Z6412,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,Z6504,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4345,(R Z7153 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5252 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2398 45),(R Z5762 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z182,Z3575,Z6666,Z182⟩,⟨Z1146,(R Z4648 u103 103),(R Z7370 u108 108),Z1146⟩,⟨Z1863,(R Z5357 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,Z6838,(R u65 Z446 65)⟩,⟨Z1370,(R (R Z4976 u60 60) u124 124),Z7582,Z1370⟩,⟨(R u8 Z2045 8),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2786 u120 120),Z6092,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z574,Z4155,Z7008,Z574⟩,⟨(R u93 Z1490 93),Z5133,(R Z7748 u108 108),(R u93 Z1490 93)⟩,⟨(R Z2240 u108 108),(R (R Z5635 u60 60) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3023 u60 60),Z6254,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,(R Z6544 u108 108),(R u1 Z41 1)⟩,⟨Z960,(R (R Z4503 u60 60) u124 124),Z7206,Z960⟩,⟨Z1760,(R (R Z5277 u79 79) u103 103),Z1760,Z1760⟩,⟨(R Z2485 u80 80),(R (R Z5792 u103 103) u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,Z6700,(R u65 Z239 65)⟩,⟨Z1186,(R (R Z4699 u60 60) u124 124),Z7493,Z1186⟩,⟨Z1936,(R (R Z5382 u84 84) u103 103),Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z5974,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z492,Z3843,(R Z6864 u108 108),Z492⟩,⟨Z1400,(R (R Z5044 u60 60) u124 124),Z7618,Z1400⟩,⟨(R u109 Z2122 109),Z5527,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6136,Z2841,Z2841⟩⟩,⟨⟨(R Z612 u80 80),Z4184,Z7036,(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5162 u60 60) u124 124),(R Z7779 u108 108),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),Z5670,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6288,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z6582,Z88⟩,⟨Z1004,Z4548,(R Z7258 u108 108),Z1004⟩,⟨(R Z1817 u103 103),(R (R (R Z5300 u60 60) u79 79) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3680,Z6761,(R Z294 u72 72)⟩,⟨Z1304,Z4731,Z7523,Z1304⟩,⟨Z1963,(R (R Z5408 u84 84) u120 120),Z1963,Z1963⟩,⟨(R (R Z2677 u84 84) u120 120),Z6010,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z512,Z3878,Z6887,Z512⟩,⟨Z1418,(R (R (R Z5070 u60 60) u79 79) u124 124),Z7700,Z1418⟩,⟨Z2170,(R Z5565 u103 103),Z2170,Z2170⟩,⟨(R u113 Z2927 113),Z6162,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z714,(R (R Z4222 u79 79) u103 103),Z7092,Z714⟩,⟨(R u29 Z1554 29),(R Z5188 u120 120),Z7805,(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3202,Z6378,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z6624,(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),(R (R Z4611 u60 60) u124 124),Z7311,(R Z1117 u24 24)⟩,⟨Z1833,(R (R Z5323 u84 84) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3730,Z6805,(R (R Z352 u79 79) u103 103)⟩,⟨Z1345,(R Z4935 u79 79),(R Z7546 u108 108),Z1345⟩,⟨Z1996,(R Z5450 u120 120),Z1996,Z1996⟩,⟨Z2749,Z6050,Z2749,Z2749⟩⟩,⟨⟨Z548,Z4075,Z6965,Z548⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5099 u60 60) u124 124),Z7722,(R (R Z1464 u84 84) u124 124)⟩,⟨Z2199,(R (R Z5595 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2989,Z6210,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z784 16),(R Z4248 u79 79),Z7133,(R u16 Z784 16)⟩,⟨Z1606,(R Z5220 u79 79),Z7838,Z1606⟩,⟨(R u109 Z2360 109),Z5733,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3254,Z6420,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3311 u120 120) u124 124),Z6514,(R u65 Z26 65)⟩,⟨Z907,(R Z4390 u103 103),Z7159,Z907⟩,⟨Z1723,(R Z5256 u79 79),Z1723,Z1723⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z5767 u103 103),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R Z191 u84 84),Z3586,Z6676,(R Z191 u84 84)⟩,⟨(R Z1170 u24 24),(R (R Z4663 u60 60) u124 124),Z7376,(R Z1170 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5363 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2587 49),(R Z5871 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3800,Z6842,Z459⟩,⟨Z1380,Z4997,Z7587,Z1380⟩,⟨(R u8 Z2050 8),Z5492,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2797,Z6102,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z578 16),Z4165,(R Z7017 u108 108),(R u16 Z578 16)⟩,⟨(R u93 Z1494 93),Z5141,Z7754,(R u93 Z1494 93)⟩,⟨Z2246,(R (R Z5644 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3041,Z6264,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,Z6552,(R u1 Z45 1)⟩,⟨(R Z983 u84 84),Z4519,Z7217,(R Z983 u84 84)⟩,⟨Z1765,(R (R Z5281 u79 79) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2492 49),(R Z5798 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z256,Z3644,Z6714,Z256⟩,⟨(R u88 Z1229 88),(R (R (R Z4710 u60 60) u120 120) u124 124),Z7498,(R u88 Z1229 88)⟩,⟨Z1943,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1943,Z1943⟩,⟨Z2628,Z5986,Z2628,Z2628⟩⟩,⟨⟨Z498,Z3854,(R Z6868 u108 108),Z498⟩,⟨Z1404,(R (R (R Z5051 u60 60) u120 120) u124 124),Z7624,Z1404⟩,⟨Z2145,(R Z5543 u103 103),Z2145,Z2145⟩,⟨Z2846,(R Z6142 u108 108),Z2846,Z2846⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4190 u79 79) u84 84),Z7059,(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),(R Z5167 u103 103),Z7784,(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),Z5678,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6358,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3430,Z6592,(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4568,Z7262,(R u29 Z1044 29)⟩,⟨Z1821,(R Z5306 u79 79),Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R Z5828 u103 103) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3688,Z6774,(R Z299 u72 72)⟩,⟨Z1323,Z4910,(R Z7532 u108 108),Z1323⟩,⟨Z1968,(R (R Z5413 u84 84) u120 120),Z1968,Z1968⟩,⟨Z2681,Z6018,Z2681,Z2681⟩⟩,⟨⟨Z524,Z3882,Z6906,Z524⟩,⟨Z1427,(R Z5076 u84 84),(R Z7705 u108 108),Z1427⟩,⟨Z2182,(R Z5577 u120 120),Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z6170,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4231 u79 79),Z7098,(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5194 u79 79) u84 84),Z7810,(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3208,Z6386,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3527,(R Z6634 u108 108),(R u65 Z130 65)⟩,⟨(R u88 Z1122 88),Z4619,Z7318,(R u88 Z1122 88)⟩,⟨Z1837,(R (R Z5332 u84 84) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R Z5849 u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3737,(R Z6811 u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1350,(R Z4947 u84 84),Z7553,Z1350⟩,⟨Z2002,Z5464,Z2002,Z2002⟩,⟨Z2756,Z6062,Z2756,Z2756⟩⟩,⟨⟨Z562,(R (R Z4110 u60 60) u124 124),Z6983,Z562⟩,⟨(R u29 Z1471 29),Z5110,Z7727,(R u29 Z1471 29)⟩,⟨Z2211,Z5610,Z2211,Z2211⟩,⟨(R Z2994 u124 124),Z6218,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4274 u84 84),Z7139,(R u16 (R u8 Z791 8) 16)⟩,⟨Z1639,(R Z5230 u79 79),Z7845,Z1639⟩,⟨(R u109 Z2364 109),(R Z5743 u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3261,Z6428,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3268,Z6438,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4297 u84 84) u120 120),Z7146,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1650 88),(R Z5238 u79 79),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2385 45),(R Z5749 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z154 8),Z3538,(R Z6648 u108 108),(R u8 Z154 8)⟩,⟨(R u88 Z1133 88),(R (R (R Z4638 u60 60) u103 103) u124 124),Z7349,(R u88 Z1133 88)⟩,⟨Z1848,(R Z5345 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z5859 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3759,Z6829,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1356,Z4961,Z7559,Z1356⟩,⟨Z2036,Z5475,Z2036,Z2036⟩,⟨Z2777,(R Z6076 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z567,(R Z4124 u79 79),(R Z6994 u108 108),Z567⟩,⟨(R u29 Z1483 29),Z5121,Z7735,(R u29 Z1483 29)⟩,⟨Z2232,(R (R Z5622 u60 60) u124 124),Z2232,Z2232⟩,⟨Z2999,Z6228,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3316 u120 120) u124 124),Z6528,(R u65 Z34 65)⟩,⟨(R Z932 u84 84),(R Z4440 u103 103),Z7165,(R Z932 u84 84)⟩,⟨Z1737,(R (R Z5264 u79 79) u120 120),Z1737,Z1737⟩,⟨(R u16 Z2455 16),Z5773,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,Z6683,(R u1 Z206 1)⟩,⟨(R u88 Z1177 88),(R (R Z4681 u60 60) u124 124),Z7383,(R u88 Z1177 88)⟩,⟨(R u109 Z1905 109),(R Z5375 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z5956,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z482,Z3823,Z6851,Z482⟩,⟨Z1390,Z5024,Z7599,Z1390⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z5503 u60 60) u120 120) u124 124),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2831,Z6118,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z583 16),(R Z4175 u120 120),Z7025,(R u16 Z583 16)⟩,⟨(R u93 Z1499 93),(R Z5149 u103 103),(R Z7769 u108 108),(R u93 Z1499 93)⟩,⟨(R Z2265 u60 60),(R (R Z5651 u60 60) u124 124),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3047 u124 124),Z6274,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,Z6564,(R u65 Z66 65)⟩,⟨Z991,Z4534,Z7239,Z991⟩,⟨Z1791,(R (R (R Z5288 u79 79) u103 103) u120 120),Z1791,Z1791⟩,⟨(R u49 Z2505 49),(R Z5807 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3652,Z6742,Z267⟩,⟨Z1254,(R Z4719 u120 120),(R Z7515 u108 108),Z1254⟩,⟨Z1950,(R (R Z5396 u84 84) u103 103),Z1950,Z1950⟩,⟨(R Z2650 u60 60),Z5996,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z504,Z3866,Z6873,Z504⟩,⟨Z1410,(R Z5058 u79 79),Z7689,Z1410⟩,⟨Z2156,(R (R Z5556 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2857,Z6152,Z2857,Z2857⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4207 u79 79),Z7084,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5175 u60 60) u124 124),(R Z7797 u108 108),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z5691,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3180,Z6368,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R Z6604 u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R Z4591 u103 103),(R Z7276 u108 108),(R u93 Z1082 93)⟩,⟨Z1826,(R (R (R Z5311 u60 60) u79 79) u124 124),Z1826,Z1826⟩,⟨Z2522,(R (R Z5833 u103 103) u120 120),Z2522,Z2522⟩⟩,⟨⟨Z320,Z3716,Z6796,Z320⟩,⟨Z1333,(R Z4924 u79 79),(R Z7539 u108 108),Z1333⟩,⟨Z1973,(R (R Z5428 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6028,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z535,(R Z3958 u120 120),Z6930,Z535⟩,⟨(R Z1439 u60 60),(R (R Z5084 u84 84) u120 120),(R Z7712 u108 108),(R Z1439 u60 60)⟩,⟨Z2187,(R (R Z5584 u60 60) u124 124),Z2187,Z2187⟩,⟨(R Z2967 u60 60),Z6184,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z750,(R (R Z4239 u79 79) u120 120),Z7120,Z750⟩,⟨(R u29 Z1569 29),(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),(R Z7821 u108 108),(R u29 Z1569 29)⟩,⟨(R u45 Z2337 45),(R Z5725 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3229,Z6406,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3278,Z6448,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7150,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5244 u60 60) u79 79) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),(R Z5757 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3563,Z6660,(R u8 Z160 8)⟩,⟨Z1138,(R Z4644 u103 103),(R Z7363 u108 108),Z1138⟩,⟨Z1856,(R Z5354 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z5864 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,Z6834,(R u65 Z434 65)⟩,⟨Z1360,(R Z4971 u103 103),Z7579,Z1360⟩,⟨Z2042,Z5480,Z2042,Z2042⟩,⟨(R Z2783 u120 120),Z6084,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z4147,Z7003,(R u16 Z571 16)⟩,⟨(R u93 Z1487 93),(R Z5130 u103 103),(R Z7741 u108 108),(R u93 Z1487 93)⟩,⟨(R Z2237 u108 108),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3020 u60 60),Z6242,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z6538,(R u1 Z38 1)⟩,⟨Z941,(R (R Z4459 u60 60) u124 124),Z7169,Z941⟩,⟨Z1755,(R Z5271 u79 79),Z1755,Z1755⟩,⟨(R Z2482 u108 108),(R (R Z5786 u60 60) u124 124),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z6692,(R u65 Z227 65)⟩,⟨(R u88 Z1181 88),Z4689,Z7490,(R u88 Z1181 88)⟩,⟨Z1924,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z5964,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z3829,Z6857,Z488⟩,⟨Z1394,Z5036,Z7608,Z1394⟩,⟨(R u109 Z2115 109),(R (R Z5518 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6130,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z594,(R (R Z4180 u60 60) u124 124),Z7029,Z594⟩,⟨(R u29 Z1503 29),Z5158,(R Z7776 u108 108),(R u29 Z1503 29)⟩,⟨(R u45 Z2297 45),Z5666,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z6282,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z6576 u108 108),(R u65 Z70 65)⟩,⟨Z998,(R (R Z4543 u60 60) u124 124),Z7248,Z998⟩,⟨(R Z1813 u103 103),(R Z5292 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3674,Z6753,Z290⟩,⟨(R u93 Z1287 93),(R (R Z4726 u60 60) u124 124),Z7519,(R u93 Z1287 93)⟩,⟨Z1957,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1957,Z1957⟩,⟨(R Z2654 u60 60),(R Z6004 u108 108),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z509,Z3875,Z6877,Z509⟩,⟨Z1414,(R Z5066 u79 79),Z7697,Z1414⟩,⟨Z2160,(R (R Z5562 u103 103) u120 120),Z2160,Z2160⟩,⟨Z2893,Z6156,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z682 16),(R Z4215 u79 79),(R Z7088 u108 108),(R u16 Z682 16)⟩,⟨(R u93 Z1535 93),Z5185,(R Z7802 u108 108),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,Z6372,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z6612,(R u65 Z117 65)⟩,⟨Z1095,Z4600,Z7285,Z1095⟩,⟨Z1830,(R Z5318 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2526 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3725,Z6800,(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z4932 u79 79),Z7543,Z1342⟩,⟨Z1983,(R (R Z5440 u60 60) u124 124),Z1983,Z1983⟩,⟨Z2736,Z6036,Z2736,Z2736⟩⟩,⟨⟨Z542,(R Z4058 u84 84),Z6953,Z542⟩,⟨Z1451,Z5093,Z7718,Z1451⟩,⟨Z2196,Z5592,Z2196,Z2196⟩,⟨Z2978,Z6200,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4244 u60 60) u79 79) u124 124),Z7128,(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),(R Z5217 u79 79),Z7833,(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z6414,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,(R Z6508 u108 108),(R u65 Z23 65)⟩,⟨Z883,(R Z4356 u120 120),(R Z7154 u108 108),Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5253 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),(R (R Z5764 u103 103) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3581,Z6668,(R (R Z188 u72 72) u84 84)⟩,⟨Z1148,Z4649,Z7371,Z1148⟩,⟨(R Z1865 u108 108),(R (R Z5359 u84 84) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2577 49),Z5868,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3795,Z6839,(R u65 Z447 65)⟩,⟨Z1374,(R Z4983 u103 103),Z7583,Z1374⟩,⟨(R u8 Z2046 8),Z5489,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2787,Z6094,Z2787,Z2787⟩⟩,⟨⟨Z575,Z4156,Z7010,Z575⟩,⟨(R u93 Z1491 93),(R (R Z5135 u60 60) u124 124),(R Z7749 u108 108),(R u93 Z1491 93)⟩,⟨Z2241,Z5637,Z2241,Z2241⟩,⟨(R Z3024 u60 60),Z6256,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,Z6546,(R u1 Z42 1)⟩,⟨Z962,Z4510,Z7207,Z962⟩,⟨Z1761,(R Z5278 u79 79),Z1761,Z1761⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z5793 u60 60) u103 103) u124 124),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z244,Z3639,Z6704,Z244⟩,⟨Z1191,(R (R Z4700 u60 60) u124 124),(R Z7494 u108 108),Z1191⟩,⟨Z1937,(R Z5383 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z5976,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,Z3847,(R Z6865 u108 108),Z495⟩,⟨Z1401,(R Z5047 u120 120),Z7619,Z1401⟩,⟨(R u109 Z2128 109),Z5537,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2842,Z6138,Z2842,Z2842⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4186,Z7039,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1507 29),Z5163,(R Z7780 u108 108),(R u29 Z1507 29)⟩,⟨(R u45 Z2305 45),(R Z5672 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6292,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,Z6584,(R u1 Z89 1)⟩,⟨Z1005,Z4552,Z7259,Z1005⟩,⟨Z1818,(R (R Z5303 u79 79) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R (R Z5824 u103 103) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3682,Z6768,(R Z295 u72 72)⟩,⟨Z1307,Z4732,Z7525,Z1307⟩,⟨Z1965,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1965,Z1965⟩,⟨(R (R Z2678 u84 84) u124 124),Z6012,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z516,Z3879,Z6891,Z516⟩,⟨Z1419,(R Z5071 u79 79),Z7701,Z1419⟩,⟨Z2171,Z5567,Z2171,Z2171⟩,⟨(R u113 Z2928 113),Z6164,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z715,(R (R Z4223 u79 79) u103 103),Z7093,Z715⟩,⟨(R u29 Z1555 29),(R Z5189 u120 120),Z7806,(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),(R Z5703 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,Z6380,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,Z6628,(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),(R (R Z4612 u60 60) u124 124),Z7312,(R Z1118 u24 24)⟩,⟨Z1834,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z5845,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3732,Z6807,(R u8 Z354 8)⟩,⟨Z1347,(R Z4941 u84 84),(R Z7547 u108 108),Z1347⟩,⟨Z1998,(R (R Z5451 u60 60) u124 124),Z1998,Z1998⟩,⟨Z2750,Z6052,Z2750,Z2750⟩⟩,⟨⟨(R Z559 u79 79),Z4079,Z6966,(R Z559 u79 79)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5100,Z7723,(R (R Z1465 u84 84) u124 124)⟩,⟨Z2205,Z5597,Z2205,Z2205⟩,⟨Z2990,Z6212,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4250 u79 79),Z7134,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u16 Z1625 16),(R Z5225 u79 79),Z7841,(R u16 Z1625 16)⟩,⟨(R u109 Z2361 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3258,(R Z6422 u108 108),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3312 u120 120) u124 124),Z6516,(R u65 Z27 65)⟩,⟨Z908,Z4402,Z7160,Z908⟩,⟨Z1733,(R Z5259 u79 79),Z1733,Z1733⟩,⟨Z2435,Z5768,Z2435,Z2435⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3589,Z6678,(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1171 u24 24),(R (R Z4664 u60 60) u124 124),(R Z7377 u108 108),(R Z1171 u24 24)⟩,⟨(R Z1869 u108 108),(R Z5368 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2588 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z469,Z3811,Z6843,Z469⟩,⟨Z1382,(R (R Z4999 u60 60) u124 124),Z7588,Z1382⟩,⟨Z2067,(R (R Z5496 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2807,Z6106,Z2807,Z2807⟩⟩,⟨⟨Z579,Z4167,(R Z7020 u108 108),Z579⟩,⟨(R u93 Z1495 93),Z5143,Z7756,(R u93 Z1495 93)⟩,⟨Z2249,Z5645,Z2249,Z2249⟩,⟨Z3042,(R Z6266 u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,Z6554,(R u65 Z62 65)⟩,⟨(R Z984 u84 84),Z4520,Z7218,(R Z984 u84 84)⟩,⟨Z1770,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2494 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z257,Z3645,Z6726,Z257⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R (R Z4711 u60 60) u120 120) u124 124),Z7500,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1945,(R Z5388 u84 84),Z1945,Z1945⟩,⟨Z2640,Z5988,Z2640,Z2640⟩⟩,⟨⟨Z499,Z3855,Z6869,Z499⟩,⟨Z1406,(R Z5052 u120 120),Z7625,Z1406⟩,⟨Z2150,Z5545,Z2150,Z2150⟩,⟨Z2848,(R Z6144 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4194 u79 79),(R Z7061 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R (R Z5168 u103 103) u120 120),Z7785,(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),(R Z5681 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z6360,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,Z6594,(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),(R (R Z4579 u60 60) u124 124),(R Z7265 u108 108),(R u29 Z1056 29)⟩,⟨Z1822,(R (R (R (R Z5307 u60 60) u79 79) u120 120) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3707,Z6775,Z300⟩,⟨Z1327,(R (R Z4918 u60 60) u124 124),Z7533,Z1327⟩,⟨Z1969,(R (R Z5414 u84 84) u120 120),Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6020,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z525,Z3883,Z6911,Z525⟩,⟨(R Z1435 u60 60),(R Z5079 u84 84),Z7706,(R Z1435 u60 60)⟩,⟨(R Z2183 u108 108),(R (R Z5578 u60 60) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,Z6172,Z2942,Z2942⟩⟩,⟨⟨(R Z721 u80 80),(R Z4232 u79 79),Z7099,(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5196 u79 79) u84 84),Z7811,(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),Z5718,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z6388,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3528,(R Z6636 u108 108),Z139⟩,⟨(R u88 Z1124 88),Z4620,Z7323,(R u88 Z1124 88)⟩,⟨Z1838,(R Z5335 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3738,Z6812,(R u8 Z360 8)⟩,⟨Z1352,(R (R Z4948 u84 84) u120 120),Z7554,Z1352⟩,⟨Z2030,Z5466,Z2030,Z2030⟩,⟨Z2757,Z6064,Z2757,Z2757⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4111 u60 60) u124 124),(R Z6985 u108 108),(R Z563 u79 79)⟩,⟨(R u29 Z1472 29),(R Z5111 u120 120),Z7728,(R u29 Z1472 29)⟩,⟨Z2212,Z5612,Z2212,Z2212⟩,⟨(R Z2995 u124 124),Z6220,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4276 u84 84),Z7141,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u88 Z1641 88),(R (R Z5231 u79 79) u120 120),Z7846,(R u88 Z1641 88)⟩,⟨(R u109 Z2365 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,Z6430,Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38332 ok38332)
