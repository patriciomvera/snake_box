import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 7896071249239915102252) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 16375832692) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 101165136543766) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143965709) (lf 94567664025616) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504451858438) (lf 891820488761327684) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925227) (lf 114362363281476) (lf 1925227) (lf 1925227))) (node (node (lf 114910844559503) (lf 7084369463003828371480) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477613) (lf 1753174) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 828744798566531080) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114783987) (lf 8560226090190170095654) (lf 17114783987) (lf 17114783987))) (node (node (lf 118207768879239) (lf 117658213859356) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 747682759824424974) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1062963868517138440) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3424537) (lf 1071986461069115480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 9371909854331165917228) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 1107975678689460260) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 8707610882799672016918) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 7822239221555506102288) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453641) (lf 1130534361642156102) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833036972) (lf 134154378182736) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 2056200) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 15972810760) (lf 6510223377) (lf 6510223377)) (node (lf 2007273) (lf 8560172052492199690288) (lf 2007273) (lf 2007273))) (node (node (lf 13745439023113) (lf 6715425577628246376478) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1130500273425743892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 129751768203276) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 7046897703) (lf 7822338317239982850094) (lf 7046897703) (lf 7046897703)) (node (lf 1581121) (lf 1071947981182058534) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 96768029491236) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448974183116652550) (lf 123154966773776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 116561118134336) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 1108013062084804712) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449747505) (lf 8560036937906308562980) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516339626131) (lf 94568469331996) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 16845045768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 91265370996744) (lf 14430134419) (lf 14430134419)) (node (lf 2089185) (lf 8781695110963702595632) (lf 2089185) (lf 2089185))) (node (node (lf 101165338640532) (lf 112160789856286) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 792718756635082774) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 747675609374965774) (lf 1826971) (lf 1826971)) (lf 3506491))) (node (node (node (lf 4899086345) (lf 9371630615761105649680) (lf 4899086345) (lf 4899086345)) (node (lf 7181017131) (lf 9371765743541136310324) (lf 7181017131) (lf 7181017131)) (node (lf 11953940565910847266820) (lf 1130537658700693552) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6912794663) (lf 135251071254566) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 86871619387416) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 7896161336625625464904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 792711602964119560) (lf 59928820162629) (lf 59928820162629)) (node (lf 64328208916533) (lf 9076843009546522525732) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7822230218758660702340) (lf 7896026204447548293148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 747682759690207244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 101160975794184) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3449251) (lf 1071964470836396100) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 7895990184446622285868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548443) (lf 16845766704) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 107762072190996) (lf 15101304989) (lf 15101304989)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608644) (lf 109962706092076) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559221) (lf 1130494776941264932) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 10067050518) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 7379481334988652527632) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 105565330604086) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200129735) (lf 1130531062973005892) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906726059) (lf 130855037943876) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256140) (lf 7896026202248525037592) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 401425) (lf 117661971955796) (lf 401425) (lf 401425)) (node (lf 8707800064226900869260) (lf 1044917583901540360) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783927) (lf 8707908129171172032550) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 9371900838335818137628) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 891797947900542990) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 135247849783304) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 126456052433063) (lf 98967723868206) (lf 126456052433063) (lf 126456052433063)) (node (lf 8523341871) (lf 828753601303609382) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 7674638250666331865110) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 105562780467216) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 9371900852629469298742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852101) (lf 1130531063778312272) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485231) (lf 15972810840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 1245208) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 137999849668616) (lf 16308936883) (lf 16308936883)) (node (lf 123709085524113) (lf 882795691481792520) (lf 123709085524113) (lf 123709085524113)) (node (lf 135256306679992) (lf 8560181059691454447664) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 48929945346057) (lf 7084369466302363254814) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655861) (lf 891797948303196180) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 7674674273965792755724) (lf 761939) (lf 761939)) (lf 3391789))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 7046832165) (lf 117659421818926) (lf 7046832165) (lf 7046832165)) (node (lf 1441187619047702576) (lf 1130538757541249062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 9371900831738748370960) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015240155279) (lf 139650862661696) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249747652) (lf 1099009161364930670) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047094321) (lf 792723700276658212) (lf 7047094321) (lf 7047094321))) (node (node (lf 99516339658901) (lf 6715398554930970476572) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 130852286480392) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 1107976775717404680) (lf 48933972254741) (lf 48933972254741)) (node (lf 17047486656) (lf 9002902921859335503928) (lf 17047486656) (lf 17047486656))) (node (node (lf 237595) (lf 117658348077086) (lf 237595) (lf 237595)) (node (lf 12953526453) (lf 85222218203158) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 8560081961807954444302) (lf 2056395) (lf 2056395)) (lf 3408193))) (node (node (node (lf 1006739467) (lf 85771570872336) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 105565196386356) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 936849887965347896) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 11811881008) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398543) (lf 94568200896536) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 116561923440716) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827885064449117683724) (lf 1044913185854963720) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547861) (lf 7674638259462424887334) (lf 16443547861) (lf 16443547861))) (node (node (lf 30238650343447) (lf 7896071240443822080028) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 891797947766325260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 891820483057057800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178761) (lf 1071965570348023878) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850382935736334) (lf 7084360466799689891884) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 13288824902) (lf 1564827) (lf 1564827)) (node (lf 1008927826794610844) (lf 129752305074196) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 98967590576260) (lf 112161729380396) (lf 98967590576260) (lf 98967590576260)) (node (lf 12685058205) (lf 882795697320525860) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323098192) (lf 135249997512726) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 86321394720907) (lf 6715425569931664982032) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915728511141) (lf 109963377180726) (lf 103915728511141) (lf 103915728511141)) (node (lf 126458200121478) (lf 1098986071620747332) (lf 126458200121478) (lf 126458200121478)) (node (lf 9224444023324234301610) (lf 13288276038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 7822284261949826400280) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 85221546491912) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 11811553288) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 7305739412282139934768) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145159) (lf 7084324430306089467934) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 1071941932995690510) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 1108013059601661960) (lf 48934106603545) (lf 48934106603545)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3309943) (lf 11074183301) (lf 11074183301)) (node (lf 3288653861) (lf 100067235512366) (lf 3288653861) (lf 3288653861)) (node (lf 12953575583) (lf 891803996086911014) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 7674674279463350894614) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 7822320286348798918672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 109964048269376) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166948361) (lf 130852286480472) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407344877742) (lf 135255500439656) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801122309) (lf 139648178307096) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 138001057775624) (lf 1482805) (lf 1482805)) (node (lf 123159329734800) (lf 1062939679260966920) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056427) (lf 8707800048277673082928) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846101) (lf 7379562407478526738462) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655833) (lf 1071941933398343700) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 96766553096206) (lf 1827037) (lf 1827037)) (lf 3375413))) (node (node (node (lf 13355835527) (lf 6641512492847125954576) (lf 13355835527) (lf 13355835527)) (node (lf 3825606665) (lf 7896161322331974303790) (lf 3825606665) (lf 3825606665)) (node (lf 12953575601) (lf 891809493645049904) (lf 12953575601) (lf 12953575601)) (node (lf 9003074085041038983332) (lf 96768163708966) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6420178585566483398790) (lf 7379400274593406222360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 139650862661696) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 9395339272) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 828752497295687716) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 6715425576528734748700) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 135250333057032) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 936845484885409800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3219847) (lf 1107986671322464312) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 116558836432926) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 1071941933532561430) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1071934784022446094) (lf 6510321749) (lf 6510321749)) (lf 3522881))) (node (node (node (lf 11476787339) (lf 6420178585559972954128) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 7822320306140008218676) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026937276964864197) (lf 1130531062167699512) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577781959) (lf 135251742343216) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398537) (lf 9371720692151699734552) (lf 44533509398537) (lf 44533509398537)) (node (lf 401455) (lf 116561923440716) (lf 401455) (lf 401455)) (node (lf 130305886871749) (lf 891794094777597960) (lf 130305886871749) (lf 130305886871749)) (node (lf 1103514964915290292) (lf 7231952430489609371686) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 109961632350236) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 1130531059214909452) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1062957271447273480) (lf 65426915254295) (lf 65426915254295)) (node (lf 3178765) (lf 8781713137456840015942) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572064459407374) (lf 9371756731943835041836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 1269848) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 792714904183635988) (lf 6510338079) (lf 6510338079)) (lf 3359063)))) (node (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049348) (lf 139649520484396) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592311) (lf 137999715860516) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 8560027923010472411158) (lf 942181) (lf 942181))) (node (node (lf 112710479093899) (lf 98965710602256) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 7896125297933001785398) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 1044943975603830854) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 13959364688) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 109961363914776) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 137998641561608) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436448785) (lf 13959299080) (lf 5436448785) (lf 5436448785)) (node (lf 16577896681) (lf 8707691961886615994416) (lf 16577896681) (lf 16577896681))) (node (node (lf 7896026202252887867526) (lf 7084333437505344225310) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 698140415546802196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 101164465455116) (lf 53332287332425) (lf 53332287332425)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 3825606695) (lf 105564793733166) (lf 3825606695) (lf 3825606695)) (node (lf 12819226783) (lf 137999850078246) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 936831191771381782) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 7822338300747308433424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957880799342247591950) (lf 112163071557696) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874249) (lf 1130533264412213352) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976913) (lf 6494001601647080685604) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980840616371656237060) (lf 86871887822876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 138001997414408) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 828753594659684360) (lf 14430150867) (lf 14430150867)) (node (lf 115457101795695841518534718) (lf 1062946276331159600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028832560971784) (lf 105563719991326) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 10403102742) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587)) (lf 3424567))) (node (node (node (lf 891803995751956615) (lf 83572547584016) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 10920940896786848202788) (lf 123156980039726) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1613893) (lf 1130531061630828592) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 11140792358) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206245908614) (lf 9371648634557661675544) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1044912086343319560) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1044925280483475492) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 698140415009931276) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 1107982273275625480) (lf 134705007206597) (lf 134705007206597)) (node (lf 3293443) (lf 936856480538820676) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020038606868) (lf 139648580960286) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 16845668388) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 7674521155976508391444) (lf 6241820701) (lf 6241820701)) (lf 3227973))) (node (node (node (lf 1155085) (lf 86871082516496) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 116560312827956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276964839556) (lf 1098979474550980664) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 860233) (lf 127555697705016) (lf 860233) (lf 860233))) (node (node (lf 10035389090457605750792) (lf 7084360455804573614104) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 139651667968076) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 10066509832) (lf 130306155323589) (lf 130306155323589)) (node (lf 13798732086116386390102) (lf 8707691956389057855526) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 87421443301511) (lf 112160655638556) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 1107970729880502284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1062958370958917640) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408145) (lf 8781695128555888640080) (lf 3408145) (lf 3408145))) (node (node (lf 999886538786652302) (lf 100067101294636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150015983770) (lf 15838961772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 1044916484390453268) (lf 15101321431) (lf 15101321431)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 3557138469) (lf 105564659515436) (lf 3557138469) (lf 3557138469)) (node (lf 4094074925) (lf 16510050422) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 107762206408726) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217707533) (lf 7822194185559232315408) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 9371909858729212428340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023060679) (lf 1130517868833275972) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 13154058308) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559501) (lf 7379517368183718068248) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702993) (lf 139652339056726) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 891795194289242120) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880279) (lf 1044926379995103270) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782161559) (lf 1277980) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 792718756098211854) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 127550328864776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3375389) (lf 8781713156148537688168) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 123156845821996) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 1130538757407031332) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 9002758787979561713686) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 100065222246416) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 1490998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745223) (lf 1107994370387132486) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307430383788) (lf 135253889826896) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 90170355646472) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 16509747208) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007225) (lf 8781532981377116962864) (lf 2007225) (lf 2007225))) (node (node (lf 31337759301653) (lf 98966650126366) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 828747553519894548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438467608) (lf 135249326424076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 7046750217) (lf 7896125293534955274286) (lf 7046750217) (lf 7046750217)) (node (lf 11806208975238779568176) (lf 1130534359494672422) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 101166076067876) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 1179664) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155303) (lf 117660629778496) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 1130538761970434152) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726417) (lf 8707610890496253411364) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525670547) (lf 7895981168451274506268) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 127553751547912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771796639890) (lf 1044926379994693640) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2089153) (lf 8781713125362212110384) (lf 2089153) (lf 2089153))) (node (node (lf 101165338640532) (lf 7822338308443889827870) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526455) (lf 828747553654112278) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 8560036925811680657422) (lf 1728715) (lf 1728715)) (lf 3522875))) (node (node (node (lf 4899151881) (lf 6641530507245635469328) (lf 4899151881) (lf 4899151881)) (node (lf 10994736874783114616842) (lf 105565196386356) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 117111747322053) (lf 882806692436803640) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 101166881374256) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 9371657641756916432920) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 828740400519954440) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724904574675183108148) (lf 6789194543922755797030) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 792718755963994124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 1044936275599491080) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3482023) (lf 8707908145663846449220) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873428) (lf 8264925065921484406828) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056381) (lf 12349300792) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 108861583835156) (lf 14832804045) (lf 14832804045)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 792723704772952100) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 127553416003606) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81000833945388945089052676) (lf 95667175669776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 7822284278442500816950) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661167575174) (lf 1130533261996294212) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040943819) (lf 134153572876356) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248256140) (lf 100065759117336) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362477585) (lf 123159530176596) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132620) (lf 1062931982679457800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781975) (lf 9003056034351061729318) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488007) (lf 117658213859356) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 936833944174329870) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1062977062656868360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3211639) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504774) (lf 7084369475098456277038) (lf 126455515504774) (lf 126455515504774)) (node (lf 8523341855) (lf 1130504672680280102) (lf 8523341855) (lf 8523341855)) (node (lf 133056612319460) (lf 792716003695263766) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112710479093893) (lf 9371810759746200797200) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 127553751547992) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452463) (lf 16509747288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 139648178307096) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 96767425511432) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 891802890870751240) (lf 123159329734856) (lf 123159329734856)) (node (lf 1040507) (lf 9076689893756261417008) (lf 1040507) (lf 1040507))) (node (node (lf 48932092846103) (lf 100066161770526) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 85222083985428) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 8707800028486463782924) (lf 761931) (lf 761931)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 5756068777307456864272) (lf 4765048839) (lf 4765048839)) (node (lf 3825508361) (lf 123156980039726) (lf 3825508361) (lf 3825508361)) (node (lf 1441187619047669808) (lf 828759098861748272) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 116561118134336) (lf 131403519221903) (lf 131403519221903)) (node (lf 127556839325892) (lf 1130537662861443182) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657385143260479536) (lf 8560081973902582349860) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 117108525703317) (lf 95667980976156) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573477) (lf 138004682096648) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 828759092217905160) (lf 64327403610133) (lf 64327403610133)) (node (lf 3162371) (lf 936849883469054008) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 1294366) (lf 253979) (lf 253979)) (node (lf 12416622745) (lf 1044920335768289302) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 8781442890692871716878) (lf 1663131) (lf 1663131)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 7822122127965194256400) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 9371810779537410097204) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 101165472350264) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 127555160834096) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175837705) (lf 7822194189957278826520) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719405) (lf 117661435084876) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 9932275720) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547829) (lf 792724799788285990) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836387863) (lf 105563585773596) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 936833944040112140) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 936856480001851400) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 8707908146763358076998) (lf 3211529) (lf 3211529))) (node (node (lf 10551960965571011592206) (lf 98967589650476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 16845946950) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 134150351650836) (lf 1826911) (lf 1826911)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 125356406571173) (lf 116559775957036) (lf 125356406571173) (lf 125356406571173)) (node (lf 12684992669) (lf 891802896575283236) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 6125057705276382412822) (lf 15101321425) (lf 15101321425))) (node (node (lf 95117487743115) (lf 7084360451406527102992) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 7896107283534492270646) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 1107993270875504708) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 127556637229126) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 137998104625160) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 12348489736) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805189939383) (lf 7674674293757002055728) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6715326495144419672198) (lf 94568603549726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 1130534357884059662) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 78074720927756) (lf 53332287348809) (lf 53332287348809)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3342711) (lf 13221666949) (lf 13221666949)) (node (lf 3825524773) (lf 9371765740242601426990) (lf 3825524773) (lf 3825524773)) (node (lf 12819292335) (lf 1130512369261789222) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 828744800714293270) (lf 7852630117) (lf 7852630117))) (node (node (lf 7526974222789667537028) (lf 109960827043856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 7822320312737077985344) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 138004682096728) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017663150) (lf 135255768875116) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 83418980732527781374738436) (lf 6420178592157042720796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987412517) (lf 107762541953032) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329702032) (lf 1098968476816801800) (lf 123159329702032) (lf 123159329702032)) (node (lf 2089087) (lf 8781587024572645507120) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846089) (lf 7527136360068471586846) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 1130534358286712852) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 114358739402766) (lf 1810643) (lf 1810643)) (lf 3391797))) (node (node (node (lf 11208417415) (lf 7084234350616960499728) (lf 11208417415) (lf 11208417415)) (node (lf 7046897713) (lf 116559910174766) (lf 7046897713) (lf 7046897713)) (node (lf 12953559217) (lf 1130512369932877872) (lf 12953559217) (lf 12953559217)) (node (lf 1892455) (lf 101166210285606) (lf 1892455) (lf 1892455))) (node (node (lf 711647915559436422) (lf 85772107743256) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384938639) (lf 112163608428616) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 747674506507681800) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 8560118002699601379364) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 7379508363183486566428) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 138005219033096) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 96762929217544) (lf 134704470319301) (lf 134704470319301)) (node (lf 3227907) (lf 8707908139066776682552) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 117658348077086) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 1098963531296833558) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 8707908115977032499214) (lf 6510321741) (lf 6510321741)) (lf 3547567))) (node (node (node (lf 13624270987) (lf 6641539514444890226704) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7822338320538517733428) (lf 1417261) (lf 1417261)) (node (lf 954875284611965060) (lf 1130533261190987832) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577781927) (lf 108863999754296) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035244958226898321416) (lf 7379481339386699038744) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416622097) (lf 117661435084876) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 936830091722391560) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7305739406784581795878) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 7822320292945868685340) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 1130533258238197772) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1071964470836232200) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 1044949469739286608) (lf 3195149) (lf 3195149))) (node (node (lf 105014031999119) (lf 100067101294636) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 2056280) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 7674674278363839266836) (lf 8523604055) (lf 8523604055)) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 1044925283906158628) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 8707601875600417259542) (lf 942183) (lf 942183))) (node (node (lf 112711552835723) (lf 9371756716550672252944) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 112162400469046) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 1130531063107223622) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233612) (lf 127557308317776) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14161207443) (lf 9371846792941266337816) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 85222217662472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 720904) (lf 6510223433) (lf 6510223433)) (node (lf 2023657) (lf 9076626843361478115376) (lf 2023657) (lf 2023657))) (node (node (lf 7896026205551489900678) (lf 95668115193886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 738675560972320788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 107761535320076) (lf 53332287332377) (lf 53332287332377)) (lf 3260709))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 3288653833) (lf 9371810776238875213870) (lf 3288653833) (lf 3288653833)) (node (lf 17114325167) (lf 1044926383417786406) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 1062931982679998486) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 112159850332176) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 7822338327135587500096) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745161) (lf 1071984265065775208) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976881) (lf 6789149506826970382372) (lf 7449976881) (lf 7449976881))) (node (node (lf 86321931657363) (lf 9371657643955939688476) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 114359611817992) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 882796790993436680) (lf 16309199059) (lf 16309199059)) (node (lf 17114783983) (lf 1071953475720118320) (lf 17114783983) (lf 17114783983))) (node (node (lf 101715094462613) (lf 9371810767442782191646) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 16845553686) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 6125057700878335901710) (lf 1827027) (lf 1827027)) (lf 3359035))) (node (node (node (lf 4899020805) (lf 7822104113566684741648) (lf 4899020805) (lf 4899020805)) (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 1130533260654116912) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 127554489745446) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 6715326495137909162008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 123158724870216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 9529573384) (lf 44535388921925) (lf 44535388921925)) (node (lf 16309182643) (lf 1062939679261392932) (lf 16309182643) (lf 16309182643))) (node (node (lf 6641530511650192507012) (lf 9371756723147742019612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 10403020812) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 882806686598234120) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 8560226106682844512324) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606860) (lf 7084333445201925619756) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 11141341222) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 8707538824106122330132) (lf 6241755165) (lf 6241755165)) (lf 3260741))) (node (node (node (lf 15944059559947) (lf 6420241635954756255760) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416781) (lf 117659824472116) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 1130537659237564472) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 130854232637496) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457605734408) (lf 7379508360984463310872) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 117661971955796) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 738672804676943880) (lf 114912724033677) (lf 114912724033677)) (node (lf 13798732086116386258998) (lf 9002839861568947552294) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 100615985504407) (lf 7822338307344378200092) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 698139315632504846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 1071965570347876360) (lf 135804653068487) (lf 135804653068487)) (node (lf 3457297) (lf 8781713142954398154832) (lf 3457297) (lf 3457297))) (node (node (lf 999903581552459926) (lf 9371765739143089799212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 16846258284) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 8707908119275567382548) (lf 17114603743) (lf 17114603743)) (lf 3293529))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 29140078338053) (lf 9371810775139363586092) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074909) (lf 16846340214) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 108861718052886) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888517) (lf 94567664025616) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651596) (lf 139650057355316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118210990497927) (lf 107762542116932) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 127556503011396) (lf 16040960235) (lf 16040960235))) (node (node (lf 96766755192972) (lf 100065759117336) (lf 96766755192972) (lf 96766755192972)) (node (lf 4362477585) (lf 1835104) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 936831191234035720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880247) (lf 1062940778773020710) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615985488019) (lf 139648446742556) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 828747553117241358) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 129749620555784) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3195253) (lf 2483200005) (lf 2483200005)) (node (lf 127005338427527) (lf 139649520484396) (lf 127005338427527) (lf 127005338427527)) (node (lf 8523341879) (lf 792724804284579878) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 6789194535126662774806) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 7527136352371890192400) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 139650191573046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964745) (lf 114359611883600) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 15570108504) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 137999715434504) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 747687700647411720) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443580601) (lf 7674737344151785357360) (lf 16443580601) (lf 16443580601))) (node (node (lf 48929945346069) (lf 98966650126366) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 1130504671472320532) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 8560036924712169029644) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3457321))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 3825606693) (lf 112161863598126) (lf 3825606693) (lf 3825606693)) (node (lf 11806208975238779568176) (lf 1098969578946330662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 114360215797796) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387275) (lf 139647641436176) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 123158187999296) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747652) (lf 1130534364192292972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315726385) (lf 9002758795676143108132) (lf 7315726385) (lf 7315726385))) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 138004279394312) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1062940778772611080) (lf 1744981) (lf 1744981)) (node (lf 17114603713) (lf 9002893914660080746552) (lf 17114603713) (lf 17114603713))) (node (node (lf 12349284502) (lf 112160789856286) (lf 12349284502) (lf 12349284502)) (node (lf 12416639129) (lf 882790749182656534) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 7674638246268285353998) (lf 2056403) (lf 2056403)) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 6715317483540607893520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 7896071253637961613364) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 891813891691561016) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 108863462883376) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854089) (lf 6641602569237720039448) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 117661166649416) (lf 3288719405) (lf 3288719405)) (node (lf 59928820162573) (lf 891790796242665480) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662549) (lf 7231916401692590342182) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230220957885309060) (lf 9371765730346996776988) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 828747552983023628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1062950674377408520) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 8781695121958818873412) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873420) (lf 95669054717996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 16845832248) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 114359142055956) (lf 14832803997) (lf 14832803997)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 7822338316140471222316) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 1130500274499485732) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 129752439291926) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017446539126980612) (lf 7822203192758487072784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 105565330604086) (lf 95119232770189) (lf 95119232770189)) (node (lf 126457260597382) (lf 1071964473856475204) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040943787) (lf 135253084520516) (lf 16040943787) (lf 16040943787))) (node (node (lf 114361021636750) (lf 7379562404179991855128) (lf 114361021636750) (lf 114361021636750)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 11006148616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781943) (lf 9076843010646034153510) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532423) (lf 9371909845535072895004) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 85221681332238) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1071984262045827080) (lf 53332287348821) (lf 53332287348821)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375686) (lf 100067235512366) (lf 126456052375686) (lf 126456052375686)) (node (lf 12953575607) (lf 882796796832153638) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 9076590800270807924758) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 7527172381168909221904) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 9371909859828724056118) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 138004279394392) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017663206) (lf 129757942218856) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004465157) (lf 116558433779736) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308953267) (lf 138000520839176) (lf 16308953267) (lf 16308953267)) (node (lf 1008921229187940496) (lf 90165859352584) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089211) (lf 936845485422542896) (lf 2089211) (lf 2089211))) (node (node (lf 31337759285257) (lf 100066161770526) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 1044920335634071572) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 8707908114877520871436) (lf 680011) (lf 680011)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 5829855753602429288464) (lf 10134610055) (lf 10134610055)) (node (lf 7046897701) (lf 1425454) (lf 7046897701) (lf 7046897701)) (node (lf 1441187618913452080) (lf 1130504673351368752) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547813) (lf 130852890460196) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 139647641436176) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 117660629778496) (lf 96218744414351) (lf 96218744414351)) (node (lf 127557309112518) (lf 1108016360619688046) (lf 127557309112518) (lf 127557309112518)) (node (lf 1657385143260282928) (lf 8707655926492527198244) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 99516071190661) (lf 7895990175650529263644) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 134150821412872) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 882802288551657480) (lf 64327135043605) (lf 64327135043605)) (node (lf 3187075) (lf 1062950674377670712) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 139648580960286) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 1130531059885998102) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 7674674275065304383502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473729))) (node (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7527172400960118521908) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 138001058037816) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 129754184122416) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 7895981166252251250712) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477615) (lf 1671244) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 738671705165299720) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443416757) (lf 8560081975002093977638) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832447000599) (lf 9371810766343270563868) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508531) (lf 85221547114508) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 107758045659144) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260681) (lf 8781695123058330501190) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613777399830) (lf 7896017206044386557996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 13959913552) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 135249863294996) (lf 6510338135) (lf 6510338135)) (lf 3391829)))) (node (node (node (node (lf 80273610948740) (lf 3228003) (lf 80273610948740) (lf 80273610948740)) (node (lf 125355869642884) (lf 117659287601196) (lf 125355869642884) (lf 125355869642884)) (node (lf 864795044384964764) (lf 1130512369127571492) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305041) (lf 6789140491931134230550) (lf 15101305041) (lf 15101305041))) (node (node (lf 112709673787531) (lf 98965710602256) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577765) (lf 109963377180726) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 936857584546742342) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 129755660517446) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 85221680726024) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223437) (lf 13153894408) (lf 6510223437) (lf 6510223437)) (node (lf 9372058511608756486326) (lf 828759094365454384) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7895918115861830975622) (lf 94568603549726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 1098963530759962638) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 90169349013516) (lf 53332287348761) (lf 53332287348761)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 2617548809) (lf 105564793733166) (lf 2617548809) (lf 2617548809)) (node (lf 12819292319) (lf 936839992360697894) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 8707691947592964833302) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046280383705464964) (lf 9371846788543219826704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 7896107289032050409536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333810761) (lf 134150821412952) (lf 57730333810761) (lf 57730333810761)) (node (lf 139654017630382) (lf 135255903092846) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83418980840616371656237074) (lf 6715326497336932417564) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339638464533) (lf 138001863180296) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1107975676205760520) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14093884496544902398014) (lf 9076734929752535203888) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573028832560988180) (lf 105563719991326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 1098963531162615828) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 9530179598) (lf 1810635) (lf 1810635)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 7379382255796850196496) (lf 13355901063) (lf 13355901063)) (node (lf 7046832137) (lf 117659421818926) (lf 7046832137) (lf 7046832137)) (node (lf 12953526449) (lf 1130517867491098672) (lf 12953526449) (lf 12953526449)) (node (lf 7986815079) (lf 108862791794726) (lf 7986815079) (lf 7986815079))) (node (node (lf 783705509597364358) (lf 7822122132363240767512) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458745999) (lf 7822338331533634011208) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772246155) (lf 828739301008310280) (lf 15772246155) (lf 15772246155)) (node (lf 16443662515) (lf 8707691955289546227748) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 698136016963354636) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 1044931877552914440) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 8707755023276515573828) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 9371909846634584522782) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 1107970730551590934) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 82473304375316) (lf 6510321693) (lf 6510321693)) (lf 3178821))) (node (node (node (lf 13624500363) (lf 7084261372214724771856) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 7896125296833490157620) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026932878649892996) (lf 1071957876786708536) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 114361557975096) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429028706310520840) (lf 95667712540696) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4362477615) (lf 9371909871923351961676) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871693) (lf 81369766199304) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826975260727) (lf 828753596807315494) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615582834835) (lf 7896107269240841109532) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258007) (lf 1071941932861472780) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 108857557303304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 1062963868517204048) (lf 3244301) (lf 3244301))) (node (node (lf 122606218043535) (lf 7822239236948668891180) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056363) (lf 15570526312) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 8560181044298291658772) (lf 6376054815) (lf 6376054815)) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 3691372583) (lf 9371900847131911159852) (lf 3691372583) (lf 3691372583)) (node (lf 4362592287) (lf 1071946881670430756) (lf 4362592287) (lf 4362592287)) (node (lf 1594336947366314084) (lf 6494001593950499291158) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 86321394720901) (lf 7084369458605781860368) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 9371864823832450269238) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852103) (lf 1130533262130511942) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307833233580) (lf 129756331606096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14161436819) (lf 112160387203096) (lf 14161436819) (lf 14161436819)) (node (lf 105564995960976) (lf 137998775795720) (lf 105564995960976) (lf 105564995960976)) (node (lf 53331750363153) (lf 15570108424) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023609) (lf 7305793455477668479024) (lf 2023609) (lf 2023609))) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 747682760227078164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 108861046964236) (lf 48933972287513) (lf 48933972287513)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 7046832167) (lf 109962840309806) (lf 7046832167) (lf 7046832167)) (node (lf 17114325151) (lf 1130531060959739942) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 8707908120375079010326) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 116557896908816) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 112163071557696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614661) (lf 1130534363923857512) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944145) (lf 7231871364596804927524) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190675) (lf 6641602571436743295004) (lf 99516071190675) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 138002668584968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 891803990382395400) (lf 14295916691) (lf 14295916691)) (node (lf 17114718399) (lf 1107982273275953200) (lf 17114718399) (lf 17114718399))) (node (node (lf 101165338640532) (lf 109961766567966) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974297) (lf 738675561106538518) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 8560027918612425900046) (lf 1827019) (lf 1827019)) (lf 3391803))) (node (node (node (lf 1677860873) (lf 7895891089861657165840) (lf 1677860873) (lf 1677860873)) (node (lf 3154485291) (lf 7084369478396991160372) (lf 3154485291) (lf 3154485291)) (node (lf 11953868503918762827780) (lf 1071953478740197424) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7986798663) (lf 129753513033766) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 7084261376612771282968) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1638472) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 42336231399437) (lf 738668406630367240) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056519836713138) (lf 8707908128071660404772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822122132367603810436) (lf 7084369465202851627036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 16845471756) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 891813885987192840) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326211) (lf 1044942872669519940) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 95669054717996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 16845684774) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 96766955749396) (lf 15101305045) (lf 15101305045)) (lf 3293509))) (node (node (node (lf 24740957888523) (lf 6641602564839673528336) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 1474612) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468220762355195910) (lf 1107986673805738040) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15638241481) (lf 135252279214136) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 98966247473176) (lf 97316511015053) (lf 97316511015053)) (node (lf 401453) (lf 1736788) (lf 401453) (lf 401453)) (node (lf 130306960662733) (lf 747680004065902600) (lf 130306960662733) (lf 130306960662733)) (node (lf 13798700558169410289718) (lf 882796792335859750) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171548823) (lf 112160655638556) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 16845488142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 114355115524104) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522833) (lf 1062977062656868440) (lf 3522833) (lf 3522833))) (node (node (lf 999903581552459918) (lf 105564659515436) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 15973179502) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 90170020102166) (lf 15101321375) (lf 15101321375)) (lf 3359067))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3440993) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 55528894341157) (lf 7527172396562072010796) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094009373) (lf 747687708499165220) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 114359276273686) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 7084333429808762830864) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238059478307602444) (lf 7527136373262611120182) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044231) (lf 1044942876092203076) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 129755526299716) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941237388) (lf 7822239225953552613400) (lf 114358941237388) (lf 114358941237388)) (node (lf 532529) (lf 2080894) (lf 532529) (lf 532529)) (node (lf 8117504253868195217548) (lf 82469277843464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783959) (lf 1071947978161979430) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 116558702215196) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 882790748645785614) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 130849266401288) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 100067236438150) (lf 7896017207143898185774) (lf 100067236438150) (lf 100067236438150)) (node (lf 4228243487) (lf 1130500274633703462) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 7305703369191469744150) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 105562780467216) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 116560447045686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 1044949473161969744) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735087) (lf 15838576728) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 91269867290632) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 828752495148040200) (lf 123709085556881) (lf 123709085556881)) (node (lf 1908921) (lf 891809489148756016) (lf 1908921) (lf 1908921))) (node (node (lf 31337759301641) (lf 9371756724247253647390) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 882790749048438804) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 6789194529629104635916) (lf 778333) (lf 778333)) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 3288637449) (lf 116559910174766) (lf 3288637449) (lf 3288637449)) (node (lf 1441187619047702584) (lf 1130537658029604902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 11006574628) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 116557896908816) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 1572928) (lf 131403519221927) (lf 131403519221927)) (node (lf 114362699792580) (lf 1130537662727225452) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315529777) (lf 6789194542823244169252) (lf 7315529777) (lf 7315529777))) (node (node (lf 86321931657349) (lf 9371720694350722990108) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 138004547862536) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 1098969576328445960) (lf 64327403610181) (lf 64327403610181)) (node (lf 1843393) (lf 891813887195267128) (lf 1843393) (lf 1843393))) (node (node (lf 12349284500) (lf 116558836432926) (lf 12349284500) (lf 12349284500)) (node (lf 106115288703129) (lf 891797948437413910) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 792711605648752654) (lf 1728667) (lf 1728667)) (lf 3375425))) (node (node (node (lf 1138699) (lf 7084252365015470014480) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 8265006135112823734324) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 1130512370469748792) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 114361021104176) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898505) (lf 7084324427007554584600) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 139651399532616) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 78071231266824) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 7305703377987562766374) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 882790748511567884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1098979471933243400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 1062958370959065158) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 6715425585324827770924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 13154607172) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 9932832788) (lf 14832738461) (lf 14832738461)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 7896125292435443646508) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 828752501791981604) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 130851950936086) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017453136196747268) (lf 95667175669776) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 9371810780636921724982) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789254) (lf 1130534361507938372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15772246187) (lf 114362497499206) (lf 15772246187) (lf 15772246187))) (node (node (lf 114361021636748) (lf 105563317338136) (lf 114361021636748) (lf 114361021636748)) (node (lf 97318524526737) (lf 139652339056726) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898083468) (lf 11140382728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577650871) (lf 7231952435987167510576) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 139648446742556) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 1044920335231418382) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1099005860212703240) (lf 48934106603593) (lf 48934106603593)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 7822239238048180518958) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953575599) (lf 1130511269750145062) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 7305739397988488773654) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552966797) (lf 109960827043856) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060967) (lf 139650191573046) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745221) (lf 138004547862616) (lf 57730333745221) (lf 57730333745221)) (node (lf 1144045712696983726) (lf 130857453863016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089971177462849682) (lf 101165472088072) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912656949392) (lf 1044925280483049480) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056435) (lf 8560226095687728234544) (lf 2056435) (lf 2056435))) (node (node (lf 48929945329673) (lf 9371765731446508404766) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 1130531059751780372) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 82472901722126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 6346364587667236257808) (lf 11208351879) (lf 11208351879)) (node (lf 7046733833) (lf 139649654702126) (lf 7046733833) (lf 7046733833)) (node (lf 106115691389105) (lf 1130511270421233712) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 135250937036836) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 5829873772398985314328) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 9371909865326282195008) (lf 131403384971407) (lf 131403384971407)) (node (lf 127557309112516) (lf 1130538762373087342) (lf 127557309112516) (lf 127557309112516)) (node (lf 1657385142991847472) (lf 7231952429390097743908) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108257235077) (lf 95667980976156) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447589) (lf 138005084798984) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 891809487940616200) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195139) (lf 1098979471933505592) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 7896161313535881281566) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 1130533258909286422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 882783598196326414) (lf 1810525) (lf 1810525)) (lf 3506497))) (node (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 109963242962996) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 1044936279022436408) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 130853695766576) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 94568200896536) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719377) (lf 139651667968076) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 792714901499052040) (lf 114912724082829) (lf 114912724082829)) (node (lf 134705544077493) (lf 9076590809066900946982) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650327059) (lf 7527172387765978988572) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 1044920335097200652) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1044942872669356040) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 9076843028238220197958) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399822) (lf 98967589650476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 16846028880) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 6789194534027151147028) (lf 8523620447) (lf 8523620447)) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 125356406513796) (lf 1409068) (lf 125356406513796) (lf 125356406513796)) (node (lf 1564735) (lf 90170356072484) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 738672808166719510) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95118293049483) (lf 7822230214356251344912) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915728511117) (lf 9371846809433940754486) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964805) (lf 108862053744710) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900154029) (lf 135253218738246) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 7822320290746845429784) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 85222083428360) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750395921) (lf 13288128520) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 8560118009296671146032) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551489900690) (lf 9371720695450234617886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 1107970730014720014) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 96766418878476) (lf 48934106505241) (lf 48934106505241)) (lf 3522847))) (node (node (node (lf 882795696851353733) (lf 3187075) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7046750245) (lf 7896071250339426730030) (lf 7046750245) (lf 7046750245)) (node (lf 17114325175) (lf 91269867700262) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 891795195497594902) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 112159850332176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122169894) (lf 9371846814931498893376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852041) (lf 135250333057112) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976937) (lf 135256305746036) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840614172431630340) (lf 86871887822876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 108862053597192) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 792724797103849480) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544365527102) (lf 1044931877553242160) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330573028832560988168) (lf 7822284265248361283614) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 1107970730417373204) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 130851414065166) (lf 2056413) (lf 2056413)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 7526956208386795044880) (lf 13356032135) (lf 13356032135)) (node (lf 7046897673) (lf 9371909855430677545006) (lf 7046897673) (lf 7046897673)) (node (lf 869299194305118384) (lf 1044931880975925296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274567) (lf 114360350015526) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206245908618) (lf 85772107743256) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 116561655005256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128656552321162) (lf 76971719622664) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577880275) (lf 9002839860469435924516) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 7896017197248293535772) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 698139315498287116) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 1062946276330831880) (lf 134704470319253) (lf 134704470319253)) (node (lf 3285391) (lf 8781541999571487998020) (lf 3285391) (lf 3285391))) (node (node (lf 10478164980977407000588) (lf 123155906297886) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 417835) (lf 11007123492) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 6493929535256949604372) (lf 6241820749) (lf 6241820749)) (lf 3195205))) (node (node (node (lf 7453250302387237781643) (lf 86871082516496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276696404100) (lf 1130534360702631992) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1908841) (lf 12348751928) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750796) (lf 95667712540696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288719377) (lf 123158993305676) (lf 3288719377) (lf 3288719377)) (node (lf 121510062301381) (lf 1044916484389896200) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826975031351) (lf 8560118003799113007142) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879251) (lf 109961632350236) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1098963530625744908) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1044943972181000200) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244303) (lf 8707908152260916215888) (lf 3244303) (lf 3244303))) (node (node (lf 855771350710796430) (lf 7896026213243641315372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056347) (lf 16846225512) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 936830092259754004) (lf 8523603999) (lf 8523603999)) (lf 3211609)))) (node (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 117659287601196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8523358271) (lf 1098968479434702884) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 8560036930209727168534) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 100065222246416) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 116560447045686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 1071965573368102982) (lf 57729796874311) (lf 57729796874311)) (node (lf 1067481769849749676) (lf 130855843250256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 7822338305145354944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 1269768) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436416017) (lf 15838576648) (lf 5436416017) (lf 5436416017)) (node (lf 16577798329) (lf 882802289893998640) (lf 16577798329) (lf 16577798329))) (node (node (lf 1253401) (lf 9371729702649489375262) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 792718756500865044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 114358605185036) (lf 53332287234073) (lf 53332287234073)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 3825524745) (lf 112161863598126) (lf 3825524745) (lf 3825524745)) (node (lf 9371810785588483047582) (lf 1130533259983028262) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443580645) (lf 91270471270436) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 117657408552976) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 9371864829330008408128) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147973) (lf 1130537662458789992) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944113) (lf 747687704002871332) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235091) (lf 6715389547731715719196) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 10402594824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 936839987327189000) (lf 16309215443) (lf 16309215443)) (node (lf 9408965512754617893054) (lf 8707908134668730171440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268885140) (lf 109961766567966) (lf 10268885140) (lf 10268885140)) (node (lf 12416639157) (lf 1130493676490096662) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 6494001589552452780046) (lf 2056415) (lf 2056415)) (lf 3473723))) (node (node (node (lf 40133852274697) (lf 83572547584016) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251147) (lf 100067638165556) (lf 3020251147) (lf 3020251147)) (node (lf 11953940561512800755716) (lf 1130534360165761072) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7986798631) (lf 130853024677926) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 86871619387416) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 139651399532616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551710733) (lf 747675606019325960) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 9003056033251550101540) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309074) (lf 100066027552796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 738675560435449868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 936849882931986440) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 1062957271447437380) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 7822203208151649861676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548459) (lf 11812429872) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 101165002326036) (lf 15101305037) (lf 15101305037)) (lf 3342661))) (node (node (node (lf 24740957921293) (lf 7084324422609508073488) (lf 24740957921293) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 139650057355316) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1468229558448218118) (lf 1130538758749208632) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108541542600) (lf 108864805060676) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059469) (lf 7822230218754297856024) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605713) (lf 139652204838996) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323533) (lf 792716001010696200) (lf 130306155323533) (lf 130306155323533)) (node (lf 13798732086115580952630) (lf 891803991590617126) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100615582834823) (lf 116558702215196) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 738675560569667598) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1044949469739221000) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 1071984262045827160) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140077751713934) (lf 7822284272944942678060) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 16846274670) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 96767089967126) (lf 17114587351) (lf 17114587351)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p32628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18aa882c04121e1204e25f867e8fbb20e4409861c8eb71d6c3ee51038e1e1242880c6fb00c943fe03580fd01a91a7e342869ea1fb0e3411650fb8d0a1ac2820c1bb208143e633186b0a11f1e143c746ff84da0fe237dd08f0fad186e37f861b0df543de00f8588a1eb19a42ac50f38cd208b2878c65d0ada1202877c2c7209d43b621e90eb8c0607ea874c29705160fe22c4c6370a8e11822c3c5870b76162280ec0572039439e29c8584a1cb152423043a18cba15cc240439f873e0f941d04777905a1dda871c00d0012064a870c0090329437e027822a86d30144246436586d20f741b250dd83961cac2f7842b0e6a3e740f650db8bba43662fc86169fef015c7fb50d782fa18042c250d5829617942b150d394d243461fe83ff13dd066e0cd8ddf035e39da0cdc1ad0366379a0cbc19b0022065a867d0cf21a239241258e78a1a3093c12b8e42a19f3474689824d1a1943360168210a19710742f8906ea1930edc1d483b31201431e089815a9f6b177430b46a3802602647da46a18d46188435047ab90461eaa862c1e102263ed2861c64f043143062aa85cc83fb0f841ed85fd03f942fe1c4838307f142f62198398a177044c0ca4faf85761cac7d750b98226058285bc06b016942d62df83f8a1673cc479986b71e5d3f2e0e78fcb0b9942a60a190a8a16319cc11744eb885e13aa857c0d504ce01ac15350ad8bba177c23c47c390920f643e987c2906b0df442187b9906a1ee2855c64b08f217942ae844ca153179422641e5839a0792853c5fd0c2d429603580b2904b1f8c41c8824a14701ac06950a1868e056a84fc73b0d5942761338014a13710bc22b50998cc211fa84bc04b0901209e40e8826a12b0c941fc509380660572848c66f0c55423e41c876a8fc31f8441b8768a11b004400980d2a117099416b47ef906a1fba844c62b0e5e1b5c2e6508788361112842c401088d420e41b87e0a10341fc8408e5b04623922840c249047a38fa83fce411cd608dc728507d8b72172c28346d38e5e1b4a83dc6b104ca0fe2369c6d30b9941e683c80ef01c236ca83ccd9301d2367a83bc11302b902ee0be860103fd02de05b800b01751e7e21a879ea0df41bc30550758bc6118c28350738396108c0b481eca0e31834837c44920db202c40687ce83f7073c0fd44eb84ca0c3416e44e989d216ac275506b8ba2166430341658aea1d843c8415f82be00340b250698c9a419e1aa82168ea300cc239474f800e1d443a750658d16135a831c06f09de02d282dc05520b54186306873720bf3e6c4014fdf861a3f7a82ec8070f0320d43c0505b8afe402282cc43b0e7d415e3208470a0ab190c33f5053a0561db2828c675045515661c5822c8aa7154c2ac85cca09f19a4115504d865a0fe2825c5e30a1541263768728a08f1304822c667091d410e192839a8ff300cc0b047578eae1fe42d050418226066239fc72d0e7d40fe14a869ea07b00d400a503b8a7217325c9c4bf206520a6323850108f11d6e3ad882897232e4c5c885cca073193c01a84748f3320e43cc50378ad6168281ac4c12067199c24650318a92245a3cec11507f11d7e3af879c80ef074c03b502f85860afc1fc502d8b423fbc230502b903a1fe2814c07301a5409e33687978cea0b623b3c7970c1a1d9c4075025845a19a433a84caa023004c0ce478da0221e32811c6a505b9408634286aca03f1cb4117866f0ce61cfa80ec6750919406e339822ca03304640c950178226064a80ac5230c2d3e3e2f08f8ea027104c0f15011907e200a807c15502860052806c13f029e00520f1c5e503c5402e2f18560a01319c424850078cea12427fac1cd1fe9401633a822ea007177c2918506a00314e42b34fff8fb21dd641687749fe707347f94ffd8fb61dfe40e877e9ff7177c28347b58ece1ed27fcc8390fad3fde33a822c8fe320fc3f847f58f0a20123d4c83b0f511fce40687f48ec31d843f94ff58bce3fce20681e49fe3102c7eb4fef8fae20e43fb4f918bce3e427f6c1cf03a6034a7f5c83d1fd31a1434e4fe7903e1b327f2cead0d763aba7f1c26505b13f8631386290d5920f630f86210d59207e41e883f103d20860ac846f0ad11d8e3b188209fbf102c22b4fdd878e3e627edc3a307da0b827ecc0ab03c93f5e13282a49fab134c2e64fd3809a034a7d9c4191f653f463b1877b01ed3f3e3e4878590761e127e6c0cf03f93f2e08d81fa9f931f243d9c83b0f653f1e29b85749f8b02b410582a69f870c2c2244fc1864a3efe132840f07f13ef609081b49f7710440a4844c9f73103c7dbc31d05493ed60f281e1082205827d9c32306f93ec60a881c68f3f073c0bd81fa8d6b20dc3cf46b39f26112a06cc6b30c4a1ad206bc0d7001e0362408c849088a1f463b387d08e9b1d34408861c9f5f3eac39b4fad82fe07127d5c8450f5f208c3d747ad907e1eb27d4c11300293e9e0e781fc9f4b14e42b14fa383960c2c20e844903de3e863e38f9f907e1e327cec8470f2b20343ca4f9b907e20f27ccc40908ad3e5e20782a09f2b11247c9c83d107e1f1a7c8c1cd015e3e3e20981e48ecb1d943c54f8d839201fc0ed8f8b81ee1de63c2883b0ef1078e0e6814b03c511360e681e2889711341e8844a9f1307242ea840103b13e1e0e585f1083a07b2308c4d10a09183e30885a70c1d3e161d784190895) (ReplayFast.packedGroup 6 0x1a6a90dc0331d954866314869a9f3310b41dd8f98a42f00c410841f1885607c439a921582ce1bcc1ce52138c86084a908c5e11fe5483e2f081e4a41b0154245520b8866453c170502d83621524013902c9f5301347d45209822a0cba8cfc04f233d44ae026912b0339481e028910c8ea715343a94823809e208a902c02b107e058a3ebc6270fad480e00d84b121c948060168214a3ff193410948138c82204a8f8c64f23e1479e01891e6a3fb18047d346d58daa0cba8d9c64f006a46ca8fdc03106b2084420990c686bb00c4326835d042d47e60178472a3ef193c01a8478a3eb01bc832468d8d1a09c28ebc2c523ad47ce089835302c147c601a8476a3df13b42e651ed897a456a8f5c6410986456a8f4c0352369456e017915aa39b19048e651e78c8647961a98216a3c7015c5c951e180aa40ca8eac66723a9477e261867ea3bb134434851db8cce19fa8ecc3250739475e0808318a3ab13041b451d380a646d28e8d1cf2292187c10b8215068a0a2481783f9070a089a8e7c291069e08428e6c4bf08e9472e14483f8889f0b24227831ca393006406f910aa38f196c020801901da471423f510b8076442c8e2c7e100c9470e1928433073947062d88584a37f103c7eb51bd82ee047a8ddc643042946e62dd8616a36f1bb42b251b58cd2190c8d9c22d0456085c3e08214a363193c10b51af8816115c8d6c3e7054946ae3278214a3530a4c10a51a7834a4696024856f0eaf1d5c3f351a3804e04440039128a3430524287c4110bce1132284c5090b6a143a8c6c0272319467e169866f045d467608991532175208e1698822a27b10d41ce4049809244f28cdc6d10b121bf43ff87daa3330f0422b47e5808a442c15887e4a32f0c941af519584da18aa8c9c6ed0dd611e28c8c55d08f1463e312869a80db1a3403682709fff18d4034802304f602347ff845ea31b152422e518b886e0fe28c4c455063d168e878856d0b45461e7f08714a30b1e147c4518387be07928c0c455062d45fe1ab855e87130e243e9517d8cda12428bdc43d22f3180c7d351778bbe14128bac145023d1d4e31b846081831d4c06051738c8211d28b8c40d089945be21881f68b471f9c81585a2a2db0c9c08f516b8656047a417c82f1da63aec11e8ec68eef179c0f047538eee1d4a8b4c5e322cf15842e18506a2cb16f430b5145878a0e7a862c5fd03f1428630181fe9fb7134c03b4c13982630542e64fd988663f6a7e6cff908b93ece31e867e9f1b01bc27990649d97191c23a4eb98cc619fc3a0883c907f024400a483b8bfa3e9a41cc5e10822079241bc5e103c120be4178ecb04723b02417c24104a63ae2416c2c7104719bc11540078efe001a410c675091d20760e690c49037101c7c648198cc619fa40bc115214120562f1882083b307240ec41e9839607a20f7c1cb03dd20362f38fd883b707240ed41dd839207720ebc1c903ad202e1d38fb283e3072c0f841ed839607b20f5c1cb03d5200621c8fcc8e731cac39c47358e561cd239bc72b0e6d1f4e25791448efb1f4c3be47c5901a202a3aec7c50eb91dbe3e2876e8eb320043ac47a590461e923bdc8230ef51e9e41d87a68eab20ec3aa47eb90761faa2d7c83f0b5d1ede41f87b68fff20744174263905a098a3b9c8390ee51d2e41b874a8c3b206c30e47fd903218723dfc8170c391ef640a861c8b5f1ff42d747a78ffe16ba1ecc7bf07b11d563de83d884c71e9c13140078eaa001a3a9c753000d1d2e3a580068eb31d64003475d8eba001a88dc1cd2235458e3368488a217011488551618bc2429a882c4a52209426602590988177073c05d4fdf885e3f7a2acc0530ab1457e33490549f1f07347c7411f83a2047a36ec72f0db9077e0e681de83c307340f041e7839a079a348c7310d2107e60e781f883ff073c0ff41f7839e07da80dc053203515fe338857ea1eb014c87a5111809e4442802c057200945762a285a4a2b713ec23a515987da0f9c1cd51578a7216028aac1730029454e061801485530d341fc42a385460f7c1545145804e4512886c66d09193f06323910c8f8310cc7e0478b8f160f6440687c08f471f143d1515189a6142a8a7c37f07f145362ff9058a0370e5c80d438d871a452e3398228a29308b4115837f205d1a8e2f386a2a28f20143f6c83b0fd9451631890e4a2873f3c22151418da6173408d8542a27f015c80350c1822e17322adc55b218142c60298397216144f62b78480a2770e2c7fb513980de173289bc051092143f633990fca13f1a1484f51358d0e1732899c6850d3515de2bd8576a263199c249848c8aff01542bf848ea25f178c2b150618bde4182896c6370a9a1b8a895c01301b51eee41f87bb07b144a608881a50a92009c09b5127835e152c2d05125a1d2041a891c0af02b920c63f2910a8fef1fdc03247fb8c7a1a7a3fbc76f0f8a1fa423e47d78c521ac230cc1b10c3115a6387839e8acb15942d985688c33152401385a10fee1fec41c88010fae20c423086190df944863ad86e2a23f1c3c2c3511d856611fc3f2c0c10eee1f9288dc5e503c1446631086b0a22f170c2de8580a22b0fb416b510d805e4432889c351068e0fe21c4c7d70a9220e43fb85a487070e0c1c490e8a2230b14827510f87020fe2886c50308e915de2bb85cca217196c23f510983060712883c6ad0e02)) (q (ReplayFast.packedGroup 6 0x1a7c5ef8be716b6007c075902509021f8c7fc825117c61c948f39315180112065fe91d517d2196c0e881cf090215ac0ca8bb90ade2fc2812d1d517d201040e981d1207a2f9c00f83f307d2073c0cf80650ed63fe406d82d922be40945f883c521ee071c1ae8c00a5cb2d9c5b48b6d16f22d5c0208c958a921d5a2a6c8ed17be4c3c2a692fb0d3e23b4987854d26264be431e83f307d24b9464a82d8a5cb1a7c5ef92e525be4c5a97cc525111a2f7c97c83f307d20b7498bd317209e4b8298bc2fd10f54c563a990f717554c4e35088eca623091c1288c0ea61f13e4350454d8d3e2c44476863d17be07440e9869d0d42189400a854d261e2c9c11c92db25ae2cba987c69f11da18f4350869d0c4a0fcc1f4930e8a9b0fcc1f4854d261f4c3c16e822aa61f19fc446c5251fd915365a483f307d22c9c16c82af25be2c5407092db169a2ccc2dc85c700622c5c2b3867f0a9a1494446530d87c20fbc90992d900620d8a985c3bf06c54c061229300a6071c6c5a853018e4e2cba34fc8ed0d0a1a7c9819300a6134c24252849b19094c2664084b1192d4c1e00e801916bd4c0e31e869ca60301245fa469f80921a7c5fa52ff8cc61ab234fc69f0b8e198c1f083f3053e23b4324868507de1c8436e862a8d3f23b434283e107e60a7c3248663220d012647683f303a20f840e9804925fe4c04981903d053e1a7a981c493221a4c0c982c4bb09663212981cb3709322cca980c04926022cec25a8b3ea603012425d84b919494bfe0248bdf25fe12ec35f8cb0a5ff2f7c35f8b488f2f0fcc1f481d3039e036c3cb8368809301245f8469f8c8e1a7a97ec0f101d62daa97dc0eb16b54be607280eb16a94bde03480e10fc94bd6335909e80932f7c0e881d300924bd4599903d04922c8a97ac25517bd1a7e27c869e809301245ef448180821202024c25504a62c445978023049208f45918b2700921f4c2c48b1706ba2d32024d0fd16a219542e085c70faa420c35f8b490cde156458d85850092124459b52f38d0a4242978c38b033a44ec2c0517f83a207342dc85c702ba45fc0ad52ef84160a7a971c041007e00f46288c2522762f028f2c257049e312c8f28c0a9fff0acc6124c958cd219fa476cbdf11da2fe2622c06901c20232476cb1f16b623b43628bf491db091c4764a0d941a325425b8c96941b12842528ca491db23b496d827b25b20f841f982a50b9607442dc85c703a640f40188643242614347ff92e325ae159c11d8c2d173a3114273854d14194b8e11d8c289fff0f841f783a51ffd23b612888ec9fff1c841b14c1f8e42307a476d2e30cc603ac13d83e107e60a940e881d3104608b4476903d2426457c1df8493170a318c2738ffe91db198c11683e107e60a942e085c7181e43d487e8bbd1842305c2c2857103520f1447652ed966600d459152eb8716438a974c1d1039e067c0d681a1181e2ef41c58192a55317c495452e78366305a5cdc03317354b9696f8104a5c71aec5fe52e1a5c20ac41568c40a5c3172c2e085b90b8e2e041578b90a5bf074c0e780daa5bb107422352dba5b608c41238b26a5b7301c11d8b22a5b307440e980148eaf15b43ab90f0a36719d402b91b2a5af0d5410952d58112076a969c6470c8a157a968c7310d161732967c5e500e601ac2e683e303c94b362ea9236a36f05648db52cb830e063400a52c98a721582963c2fb00ba03ea962c4350c02063c0fd52c3899e131c3338490a583175495352bf886a05ec0fb52bd8c0205f40fc52bb8c0205f40fd52b9886a062c0fb52b78baa4a9c95ac7f50c154ace2ea92a725631fd430652af8f1a183a07bc60f01ee1df63be880ea55b02ac0f352ab8b8616f42c252a983de0a1e3c6860a85070a1c1e98282a54f101c03f81daa54b01e4951c0bd02153b7634384d68b5b34c476e82431d85136e326821885bf16b426d854e85b70b7c1f382daa237052c88d528d88224a32949c71125254a860c081c4a53f17847dd529d814a078294dc541023d4a660278226a52f097410e82b6a52b1a9c948529383060e72948c42b0bee1cda947c42f0622115a946c14903bd4a2e28a8fe6a513192410a5281885e4a0236bc6d70a8549061759240a04702f4811528780a6089a942c64904254a0e0528ff4a5030c447ee527f84ba0bac142527d8e3a161a93dc5fb0e7d42f611090bca4f3107c39a52778766421a8ccc42d233115d63f98574a4eb149c2ef8616a4df027c937527387660c1c22252718d4e1cda937c093002949b61928362a4d7142c934c50724cf191c23b52658b86142a931c1510ac549862f08f8f089a00ac04b813b0029497e3dc8790a4bb19bc114525b8bc2113292cc04f05b949462099250a4af3e6c39b52558bf6185a929c53d023d49462f0921ea49f0f3422b524d853e492e3248216a49314e42c1437b843a0dea923c0a303bd49168b2850aa48705441b152418d4e3f9a90cc623243148fe1a98031042d3f9e7f38736a30f19ac8c3523d885a0f0c22b523b8bfa1e7a1ecc323043a0f643d782b6a4631cac37b83232461489e21c9226a47319c42445237824e076291ac5390abd48ce0ab844ca4631f0c39c522f885e0b72916c6f70e6948ae20185d7011248a609781dca44f032c41d5225907a2062911c66904511fce3f98846a443135c2e6521f8146079290ec29f04d2) (ReplayFast.packedGroup 6 0x14c80d92f096ab093c5eb47d38fa62d548ed92e896ab2cbc9448b428fa7303c81e8295006200b400b803516aa475c58f92fd00761f4c6558c6f16de321c5d684b10366037c032876f0fbe463426c86a08fa700ec982825717462d946318c6b035e1f4c06f910096ab303c004882d002e2f7c5aa4c0f981e2d0c5938241165d2d5697d8b5518d2095c6534b5596aa4bf65c7825717092d565aa85cb0b72141c0e6803b25fa31bc5b78c87175a01a427184ad035a25e40328a070ed54bf65aa85cb0b72141c0e6825716ca041c44052fb96762d2435e8b42a5f30a543504c07980e2c8c5938233165d44760e681d322394b7e6208235183930ee61d92df16851d6e3ad912ca5ef2e3c1278b7ea5cf19bc16390faa5b72f2c1278bbc98530a5434e4c0fa5b64b9a603cc0f049608fc6034c0f985208d460752e998de093c60751db84ae476a61dd2e9187608d460d52e98486093c60352e798de090c61452df964e08dc59152db84ae08fc61d5289849a095c59151db9686092c60d513183a6073c16280d0a23b0a6405850f98c920a7410a509f8c7a476a833c5731491414628d8a3ca07b0a549444fed82023fb2812c49b08fd30de1708318986b07440e98057002930c616580d697bf0b145ef4c2da1ea19a42e085c700ae43f42c284909803419c10b83530ac52f9e2fb81ee97c7002406d4bdf83a6073c02780da97a3317411d8c4097733e842234b8b98ae129c6284b6b808a44725b4c05720a12d863e4844296b71eac3e64b59983a093c65d488190d2220404488b696ab2d545ac80df01c62cea5accb1101ce2daa5aacb1516aa03b45c54a0d8252291a476c8ed184a095461d48ed8476090c62b47fb843a2a5a37dc25118511a7e3318be28cbb1a1433783e907de18f45f190910e0a0e721d0cbdf16b603ac58f407d8cd23eca024c68521f1008e01183a116762f7c024869f00fa07440e9823b048e30d45e88e4487431bec1d081d103a64c1c81e8bb887431bec34f83a116d212845ef802325fa23b4024807d0ff6194c32d865d16ea427c5bc47fb808211fc11d824704a21fa45b08b5f16ca1dbc8f390f500ca2d5c0d08b5887432f7c02480230d3e01f41d084e30ff61364476863d17be1b048998c8c8ff71bec5ef802307421364024869f00fa23b41f981d107c2074c81e829f0ff61b041238c1c8df70e8426c8bdf0092008c34f807d11da0fcc0e883e103a62c442718b33207a0a7c3fd86c116910e86011869f0b9607442dc81d307421bec591903d0a0e28325cdc239165d283659b81d303a240f4599849517cd1bee5ef83a116221a7c59b8049004601f41f983e10b82171c1008277053e091496d8b2f21ea43f458d858b16a215cc50a43a180461a7c5068bdf0046012434f807d03a2074c1d0823b048e2d845e88b5e87432f7c12386fb00322f7c01192fd00921a7c03e85cb07e607441f085c10b72171c0e98c01053e304c020825125b64c441d090f521fa1fa45de858b18421dbc2b98065141e4ba400a8b9b20f930062e580230b72074c0e8903d0a0e1a7c0e981d1207a2f9e2638ad297a340f4263915e94db32342648c750ea64b5c66443a18b9617042dc85c71826303c0208a6d21ea43f45de83a1184129b684c8c0692df094463246fb85fa2f7a264cc1d18ea479c5d84481a1ea2f4203ec5cb03a207342dc81d3039e2dbc5a18ca71932006497e84a100822f9c37d8277183640f428384c9190e25bc03e801500622eb4503876b00ca08ec128819f034230ec2408c6e940f3fe43a7812508b91bee5b78b43194e326497e8be70082128400c85cb03a207342dc81d3048e306c81e85070992321c4b78a07002a00c41058bad14da049c09780650df611725f3c1d103a6138c643903d1027091c60d469f80922fd434f802311da2f9c31e86850cea172c2dc88130a0e1a6a5f3c69f004617042e38b9317ce44ec87e8585258641125f3d13117cd2ff61288b6497cf2f9c0118bdf17fa09446344bfd97ce2f7c3608be984a231d25f3cb930d3e2d245998b3f03a6074400a80170e361c847fb900716a22d341b5856b0cb2466a5ced2e7181d1a7e5ce8b2700462cec588869f0cce23b45ef85cb07e607441f485b90b8e074c11c92db165e40f48f3850716662c5c2b08b3f09c615245f182d916920abc5204be38c7a0fbc2e386850c561c9438f86dc973b1a7c0118bdf0b9607442dc85c703a64bf411d825125b62d8461a8c29207a479c2838c2d0ac22e7461b84e30a92043c45c4a518cce204a34fc04917be2d0c11d8c3a804701240118bf48a9b09446374481a5d62f2a011c69f17be23b41f983e10c7a153414f8481162229445f38b371692196c0e981d1207a2ccc01183f307d219fc24992f7167e2c5496f82d9045a0dac981867f092615b48cd8b4d0e4a0d745978619162d29465a481d303a240f41f983e90cd2199c33292d9164e0b6401882af162e2d4459b8b330b8216e42e38b3f0b0215842a4856d14a112065f18bdf09021a7c5fe86690cce2fa25fecbe317be12041f9869f07d20b74476863d17ce08ac5f4c23b16c2310461892f717012f9e260867e97c7074c0e883e107e6153414f903d11da18f424991db261112061f083f30a9a0a7c34f83e90902124c8af82d925bd2ee600c801f16cd12060e981d107c20fcc2a6829f207a))) (q (q (ReplayFast.packedGroup 6 0x1f612582470e4e312a00bc3f307d20e3492c90fc800f2fe4003863100fa005c5eb823517b5005e24080170d4a01f431e829509921866312869c89930a5481e800916aa00b41f983e91f661a8483e8525111a30da240c07d0e3e301c38c903d0062273a00bc07d002e2d5c342863d1851005e03e86310c7a310496f8cb1199a08d411f903d052a2d5463a84c9002e084c64692d7066212c4664875b14d901f631885cb0b7201f430c865d0dfa120425f84c1186a30b463a824b183a00b428392f88dfb197430c86310de61c7c38c87e7207a0a54004930c8903186432e8c9f00fa242465885cb17be16e42e085c71722124c31886fd260e3074418824b0352120463a465d8cd220b416380530cba08a2418c03b16ea333406f91c521e11bf631e866900fa124c5ef85cb0b8216e42e3903d052a00c45aa8009042643bc11683bf172232c464f8ccd1762323463a803b0366325230cc6fd0c7a19a403e849317be18c40e885c107d20fbc2e381cf106240f414a8031005a2d540048017042608b497c83bf09b241f498684c10e3216041ce8195033e4b944838b85172e2e345c48b8716f619642b68618920f00ec06f91c900ca325c5d48c810ed615247e648318cd201f45ef86311062406c38f890700ae440c7fb49078926172c2e085b90b8e24243ff824b16fe2e7448348318d4a1bf403e849317be18c42e585c107d216e42e3873f1622305c5bf8c2100762c542c0890918262d7c2b680df00d22c0c3538830962b308432c8c17092619a402b84bf092230d4608856b002e466c60f4b118b821bf4334807d092618c42e381cf0496007458880571fee12fc2488c350ad616140c192eb18fa31ac631865923361c8463c4b118c62092c03e849317be07442e085c7039e16044848b1100a643d40ca8b8518ca2d940cf91c8962301f448486310496124c5ef87270ffd24260e681d30532242408184c7005e140c05c4909839a0a6488e80b7005e13fc26346fd80fa124c3348bdf0c620dac7fb822d0452002402982c7207a1bf43f3871b196e30845cb8bd5194606a400e91c922162de406e911c920f304c8e48b5e8fff2f0c5c28c6518d62d940d491c88fcf3074666824b0e3e31d237ec5c106d619a411482c7045a002481e807d092618c41f486f30e7e19a41b5822d00a600e40048ff70dfa1bdc3f38bbd04961c9c5e147e78b82171c2c181d107c207341f783730ffe1c9c63581a90eae1c84492854506c2058c0e146fd8b82171c2c186fd0fcd1ffe3938c648dfb1bf464b857116051f9e2e085c70b062f245e3856d16051bf62b98b028c631c9c318866900fa124c5ef8b3f0b82171c4838b1b00a6406c877822d16a22d241b586590dfa15ac2c084bf186a2ccc00b919b0e422d3237ecb150cd2124459b856d21de2d2432c8b37008a43c43f387ff0dfa1c843688b4c920f2cbc3188669167e0f842e083ef0b8e059c483836b07520dcc7fb822d16a22cdc2c180090e3215bc81e836114f5241e0b38631167e17042e389071fee2cdc2c1856f1541241e0b383e907de1c6c1ce4631967e0fa42dc83ef0b8e2c9c3188b1b16222c5c0d28909165e301c1cc81c304660dbc81e8b5525da15842a4890692132c6c58b8b3f034a2c9c2e083e907de171c38f858507462d441bb8571037e2422588c63116362c9c59f85c107d20fbc2e38b59180e1c7c2c283a316a20ddc2b88aa08c632c9c5888631180e2d66018903c8c632cfc0e881cf0e3e479c0dd8b511646197c5ac836b16ce2ccc8bf8631005200240ca856b0e4a466c5a64b6783a2073401983bf02b52d662e085c7039e405c0cb80550b012c465888b5516af1c9c6034b55806a40f2588cb17167e2ccc3188b110e4a301c81e80090e322cbc59381d107d20fbc0e7839b16a206741b8865f0ad61862588c631167e2c5c0138b270c7a2d3431b85890faa1f6c41389cf0e3e2d4432f86d1225a1d3419d868118522c8a4e7c3e107de301c1b187d3852a484a318cb3f0926125c84f8b36800f2fe40e881cf0fa62d541008649207a0a5401892d70012005c1098331000e273c9768b43167e2c5c5a68631095e43942a487db0efe40ac4139129225a2c6c3688b51071e064c0ce819f206d273e5fa824317b5001e5fc8b550c920a5410983310fa64b5c81e80350062005c004802d040217042e38ba317be43f42c2800716ae273c5c78b8d16f62e545c39305162243da5abcbcb178a2e645e48bd517a618c490185490da244824e7c03b139e32ac6428b6d175632d498280df0342440498a49cf939e15c46608c93176e18c49018b119ffa44a24e7c9cf176e2c445bc49cf807615940e78b59175a2ed45d38b57260a195487b8547233601a43ef89cf02de1d725accb1116de2ddc5b3930521ee1d6e368875a962306a401d80df00d2468c6438c91260a449c8298064800f005c9768b3f162e2c4458d8b15225204440348043000d2d5658f8c3b16aa31a4004804f25ee2d6406e80df223a2dba5acc7d318762e8c96d8b55195631a402b8c99094a013c97b8c1b003a06a488592e716b131a63e98c3b17464b6c5aa8c1b003a32ac0d4803d0b82171c87e8cc10b0a31a4637876900ca124c2528821193131be8419105200e3262634cc3b16aa073406e913125ee037c0738b6f194e0a6427f80b6974707442e085c7039e) (ReplayFast.packedGroup 6 0x1a9c6108f9d9f3a4a427e3c5f3173116462c88fc6a29b1c3c0c7839c97d317945f4514b8012089a89ed14b200a089c0298586a2530c9483387c10e5e44a2898c32702260d7a896c7110e7d44a619287c108661cc45d851278dda05441b251238cd61c52890cdc9102544763398bf4998310f43018cc09f1702047c5510787ce0a9a881c4011025440602681bea1f32f4c42441399fee161a09ac181090a161a001c139000604d287bcf9d03d943965ac921503d9430e2d985c30a1942be3c282ff21431f242245023a522408c5f3507d82ce0e7283cc73104d20fe2833c40f041a1bac1b04c218bee308263cc17922a902be0578c78a0c3083437583649fa33f443c9505382e6494a1bdc7b70f5a08741d6837aa06f109c0f7503183a20c9c7df4c7d8cfa31f264bc0cf192d4096105814d06c9407e0a992aca00f1eac3c443d79ffe4a321bdc37b07ae0ad27ffcfa700d6306a7fec6030f3d3fb61fc8fa700e2306a7e6c14102a600526e4cfcf089136fe7d0844899c33e840f74ccda59607ea664c4d31835330680f804f22f132ee30f9118996f00ac8914cb58cde32c6029822a99471a643284c9f81a60b8264cc3ed07be0d8264bc0cd0029325609e8014992707ec7e5819899230ca436e4c8d86c20d8c643c03104293216383914c99030c9c00a4c7d8dd61ca263cc5e703cd31d60a88bb698df050400a4c6ba226158a634c4d109a609c2632c02f099d312e2268c4b03c9318e8ca83f898bb00b48dd4c5780a2132a628c04f0459312e01580b498830794226802b216d30de7e7844a985b41e46cb8e6701c636c2614c0ed1b2d309619483f8984302fc0f74bad975a0d9a60fc3f904d218aa60ecbb920e5306e0fd8fa7009a035260bd0af00a21332609cfa10885304620783452395302e0178478980f004c0cc44ff89fe14c25fec34507f12fd6301843d0e7d1efe37188270f7d2fa60ab81e697bf1aac3154bdb8dda2eda5ebc345054d2d962f28b6497ab09a48ee4bd38fa2111a5e8c167036d2f2e01691a8970710445c14bc982e217d40f64bc78b8614125e2c40f02ae02bc0f34bc382a215925e0c157176d2ef61328f968ca311943284bb788c615925dac3b908952ec63158ba904460e6a5d6c3ed054d2eae15182a704ca0c725d4c7050e1a18aa5d3c32522792e8e208844c973f020c9634b9d885249023cbc72b20c104de0128136874312c41d046fd8dfa1e5a2d5c1cd259d0b7e2d582de871312bc1c446a380161a8a5afc6ed16bd2e662149270921317b44844b97808240925cac43725252e462029236971f12848e34b8d8c82477a5c5c02721c92e262038b6c96b317dc5ac4b57884a2d5a5c3c4b121ed1d4e0138752970b104c90f4b838bca48ca5c0c431107520360e6880c9003073c4004b7f881a078a3f4c34d0fd11f9e32587e696f700d48d5482180ae20825bcc03521852dd62158f9f1f362dd25bbc43125752dd62fb8b5903da1bcc0b3858496df174c28a860c96db176c96a4b678bb6111c7e792d496cb11340f2806b201d2d8e0aa81e696bf0c940ab930a96b310ac39a4b578be648b25a8c5d9254d2d362fb8f9f1f3607b41b987349027176c4094b498bde182a59bc41324c12cce051928c965f029488d4b238e120e7258dc5ed0baa182a0b2c16503d92c5e1d6844a962b17d40b581ec962316543074a6d8be21cac306906110061a947cf84eb017a07ba4e7c60b12df417c39a49098b1a3f1a483c6ed24c522360bd84350731212e019855b24cd20c62f381e4902702040ed47ff887a4282280c4f10a02173209bc54b067604da3f4c1150da91f9e01991908eb71d6c3f38255048636fa3f3cdc90476370a3adccdf19c208f467446fd80a23fb237dc66d0d591a7e004848c8cbb18143a4465b88c6133a2a6c4f90d3511fe02680da87df0ac451e43a1835e40c2114c22910a204a44314229825e04ac425407d897a005e27c9038800f2fe4003807d163e23b423f84810046015c03e8b1f08fe1204011822911da013c02983f30b820fa42e383a104aa32645e58b8f07de005c16e8cbb0b1633041589066874301f458f88ed08fe12040118053074111fe23f8c57049e302a23fc25510250fbe342807d07de171c476866f045215641d08255048e32645c78bcb1836010407286490902008c5b78009003201a4848821706a60d545d686dd02220e3415580c0874301f41148b8b1782314462b92e3049e195c605847f0c9212043f4802307422d8c3b78009003201948f281a1173d08a6114825704aa312a114c54d18ad01f631e82290cca01f4342910680fb2c7c34f807d17d2317203ec07d09022c7c34f80230992015c37d865d0cb51bee4b78c508cbb124c8af465b8cb601f42408b1f0d3e1bec00c802300720e8423f87e90ede197403246fb97fa2d8a32ec07d0902008c58f869f0992013c02b865d0ffe09440d38bc08d3f1c7c114c2290cbb01f42408b1f0046014c02684c90d3e2f4432e8b8304762e0232ec023009a0fa402983f305ae0e8432e92e11ffd1976082888a8c630efc1e58196845308a458f86690e4e1322114c7270c7a01f424080230012085c58f83f307d20fbc2e3839d0992013c11482dd0d0a18ac37386dc8993132437d8c24899308ec11f8c4a890300b487c407d80fa2cac9808b2280fb01f460587272621)) (q (ReplayFast.packedGroup 6 0x3c46684c299cce30a46884eeda77a3b8c77682571a6d4ef69de8d550482352a9dec243047e3c5a916c04d009e48b29d2c5d313890ac69d282b0a77740e41aa85649e0f174c55e49db8822073417dcc8107f10b963e2860c85630b944ed82fb110d0ab615882ad1e0d4e9618293a49e770acc79d4999809a070a438c871060a2662438c87105da21d24ccc2ef133120c60528830a77317c420e93b78c1a1e340f753b593220bec43a53b3977207ba9d8c42725514ebe20d92f713294eb62e985d115e14eae2d9811e9be337bc6a981ad1be14ea67158d53034237c29d3c7c50c1d4e9617682f910f537be78a8d4b035e37ba458c59b1161301e0078c0685cb0bbc172887ea0473e6c7cf8265061e10cc81153a38bca2e129d0c0110012058a99ac6e526694e7e5c48fcf25ed1ede04486950f6d0ade17282b68d971b2c42243d9884a0bf4201872b07b14e76152803124954a5e17e86a7252d0ade12e82b6a73740340e353718dbe4dc29ccc32326e50e7e0bf8221073d4e5e866921703bd4e560a581e6a72717940f2538b809a0652117c053045d08665bc82190c921412971d38b25c54e46054814703bd48a61c99228a71f365c68880df1b614bf600592fca71b002c00480d2a717004c00880d0a233198c88c5389899614ca914c1190db31b6419744438646108c22145d9880a176491453798bce051c9bc481190222d5a9c3cfab0571490e3769242a4630974918483582e220d2666c601199902be20980ae86f305a41bc527fa4fe0cba5b1c5e5082602a45b15385846e35fa39cc4250e714e0e3d9833ca7031804873531fa3fe4a148668b79242e4c7a9bfc2031c8136666cc90cd1c854df6111839ea6f714c4722488d911a0b1495f43d98d4e09741ec5379815607829bbc3fd08914dd66a98d550946353a844c671211133262de8cc8a6e709742018754a6e304841a0536f907a44ca9b6c3b5186e2e429b5c3a718254d7e2f1850d26be142a9b4c6490d35169e2d381d8a6cf004c00880d4a6cb11bc01b53638e0e439a9b0c7090e7d4d7e2318532a6bb1c44873535b8db615041975359865a0e6a87cc41f21f14d5e2b085630dd211d29aacf9f1f36408a39cc5f30e7144862009120867f0c8c1d3833ea6a70ed49568b90a49f10c492752d786560e72405c6f7101549fe7f082e0a25b10dc89650078cce18aa5b6c43525ad1ede93f900716d90de621187b71f3e0de40f4821b017a0b5a9a8c2cb063514ee29e853b065d1a361fc82cf859e1a32918c4210d4e17cc918534f84360ada41ac4250dee20d45ab534d824604b43ae50dfa57e05ec86f888ca697088416b5349805a0af6321821685730af41ea82b8a68f1c3c0c193458ad22da42c353438c860a8a9a0d0bd0b8641d299fc5331c894cf637486e517bd4cee20285d9025e076299cc419088d408e21590229793108c5e4533782e60cba92fc78503b13f2601a91b0888705c42fa837d24be07b219fc4431f920cfa99ac6e90c554cce2de8506a66300b4015835ea65f039c68852e7a5ce1f1a140c3ff05012f7e3548bdea2f34c948bc80b4a65b19bc356415d80120572995d07726254ca61b1803106c14c9e16e82d9009e428a992c00f001202d2991c5f7085607b25a6c42b16992f9e2158be6a6430f243a4531f8bc614342e18566a4030524900928ca63b120c266531b84d602647ed53198d4a02f416d53178a7242f6231900a8317062c85e46458c8a1a72107c153041e0d9298ac05305b543e687c87368d971d8c365531386be4bc410a53118c921a7239cc6f70e714c3e19286eb0dce2ec237fc7310dfd4c3629c85e308c6157a985c18b030a0052984d30300a60b5a983c5e31f490dd621285f716b20dd40f64c258e5e3092982c02b005a0d92981c2dd05ae19bc116503b8bc640ea686cd1d1a1e08dc6865301887a3ffa97ec00901a91a36038868ca03f179c208901ea5f715042e652f787fe11223c8c7910f0206d2637cb83082207342f391a1101a1a8c6378ba2a29b10d48a641578dda17940ab5201a5e248041af50e58bee10ac7cf8f9b21c94bc61af864d06c54bb63508e6c82af055c7d252e986c219246464c6998d20fe2973cf9b16b10a168038284a5cb107c22452e3809a064a970c25d04fd4b7e21486a705754b6e2188fa681f7147c07d52d78c02063c0ff47658eca211a126c24d1dd9437e86f839ca5ab34e4692824d1a854b3e2e285b70ac1468e8d18d131ca6090c73c51c78cc6471a956cfcf088d05962fa8164a513176494452938bb21004944c12903b149c60bf90bca42b103c1a292148d5f19bc3575263801e089a930c5bd012e01da92cc25104aa08ec77b5241847234ea91bc53f0e061b9c64852338e3a2fd287bc42b0bee43dc9484f9d88563e72916c3250731487e22d8f58a42b0a3c1fc520383f601347d351e5881e054c05481dea3bf16ec0fd51db989a2cc41298b44989b2cb4626825718b1475e6268c27047e2cb28e3c6650e7d2f162f28bc4a1bf19cc86f51ab8bea10ac5ab817121ed30862138c20a35346a4125823f1c7d46a668782331a19468e8d18241047e34728d1ce5b04ae343a8cdcea71d521adc752519186920fe28c6c3250e120e6a8bfc05310593e7613282d71fc602f43528f9d17cd45e600681989fdb180c7f651559e763cdc35b8f389843) (q (ReplayFast.packedGroup 6 0x193c8448cc318aa30f4329849323e23f2403e8cb90d0632bc3df8cbe995f0d5465747bf8a8a0cc436887be995f08fc638454da8f212e425d947b28da19b4659864f0d6e1afc2a68b55195d51eea398c8f0d6e1afc6459311189d2cf6a3c8b3528da19b45a5849328262d1435e8b3d28da19b45a58b7b0c9e504c5a283f507c601f48ad9471054951e6a3c84af09662d02a3ccbf72827190c8034c558e621cbca09454d8e62316c2a68c54a8ef1b2435e8c5ea8eb1cbc3968673072e1c528f9c03123e532a639886c90d8a2cf42a68b4696e351b462c866d197a32a45b8829d0d7632e2654d46d0cda32f462c83f507c601e4152807d0d8232a2803c7310e5e401a988c731262151ce398872d0df551c639886b7168e4c4614a9310a8df1c2c2c0404b98ce012c615546d8e621cbc327862aa8d747c429191f6a0cb41942e654698c9650f2a33c6951175519620681dea8c7151c31b86e2a8c30d249044e3f9a1a093c1218e3ea8bf2d2483693388577106c17a844907a60aeaa2ec6a70f2d516e20e85f120e151662fe843103f518e60b4907307561e42104c01f0c6a1182012c0250c720822a2bc40f1f7e41e4358457b8af648e2a2ac0a50a11514e268850aa12f0a4c5bd45a1835215bc2d04c5d85263172330c661212d37ce19d8df2a35346a47218e53046a344a76bc02904113b3e76b8ecf0a8e3b42a28c3b30889513e6e48f889acf0c9483342e58bde0b9493c4d5b9ab6151c6b3544d9a9a125c6a7544b881a4e4aa24c5c30b6a157a761cec31a6235941198d449d875124125823f1d85512676a82351df1511e128824b1d9925be2f7896ea88b178c2af48ad8a361484456415d80220572a21c7f50c1151062188ccca87f05a42118286a87b17747d24bd7881e0fb45eb52d3801600249cd5135a5a61a6c3989134a11f423c0f6543b86024bdaa1cc4390c0645eca1bc1fb02e6325aa1ac301088950ce3338488a863417c307542f8cf61312a16c5d510d11f0e395825d0f862e62a15c40503b150a6027904ea84f10a44e7541d8422084c004861f045946361df918c97831bb45e046fda40e1bf2351c1cd0d45414e09f905296bf10445af52cd880a4b3292bc3f3000e1a4c1f082a494db10ac53641f18bee07c28cec04d23392ace2088fcd19020d9a488c46b22ea0052486c9111566166c48649118b3e16644884f3b884a28aa6e8c4012839371e2f792570c15370620f841b083228ca6b6cd6d0956360a156c2ad1b8237441578dc6855b0ab479d8eeaa84b101c0ed54238306447a4ddc9a916ae26eaa10d42115ca163457154218b26166458451278796449aa0fc00f001202e2a0ed2ad03b546f609e91bc9dd3354411a8ee8a7e319049f85241a4823bc411d8d5aa48309449204ee59a9a3b9411f8f0ea83717bc2f885ed13a94ec605f93b0a833107458a541780a642ea842c41d210940de05f9036956b163455a5415801e0024058478d8f1a1832a09c6750c554fae565858d15994e3e4e98d938b1a274266dc5f10f061e147cf880503de03a43064cd1a71e334466d80eb1b25302e2818c0a91634fac45853d3a036160296ad2d527a6336c0788db2a823093c11a8f0084df09bc3484bad975a11caa07c40120e13c0e7818d83047a3502a06c5c30b6a158a2bfc57f03f1502e20381d885cb0b94423496f92de183292bd257100550261f283db06c1501e0a481c6a80b17bc20f9070a807183c836844a816b004c00680b4a803139c6cf53ff8462091c69f53fda0fe2ff462c8b2d0486309a8edd1db18994c1698290a4a137102484d53fb80e20fe29fcc5d512ed0c9e0068327028a4c4a5f4c41117d145d629e9174a7ef344473582431ca14fd62598f5896cf101c5b353f3a3e20a4c28448b1916221528edd1db04a209546384eed9f9a11326b1cd631dd94fc60178476a7df01e49dac40103b52aee2e985d1157521be9da830510dd4fb678a8d5304963b229f5c59f0b32216a8dec541237922e62e985d111714fa681c84710ea2192c1b2463f8c7e190c1b04f038476095478153e78c8211da9f2c5d115954f8e7d092f6931326242cd88d8a7c34f84496859516114f862cd858d125d49662cd8b0c92f717542e985d112f52eb601a8bac99ab33546a580ef1abd273e2f789ce98534ef46144d63a4b2358c11e82531a71358e92c8d430472358a9efc3cb038d4f762088c811f9a0d8a9edd0b10b014f662f8876703d502860508014a2eb0c9c8ba51bd864e46f29ebc41d08914f565bd8566a7770d4c9dd53d3a5aa03940748d18a7a317542e9897c90df21bc17c93b4a79f174c45d40d18016002406853cd97ea10f42bf81fa983f103c60f53cb8baa17444c353c987b61cfa9e3cea51cb2090473b4c95805632529e2c78517114f0e176907ea783191c2384c0b8c8e302a668c0e501c233429dfc40107fe2512997d32f277e367c06f8d18a77f038c0738cd08f1b1e340f6532f9b66364c0768cdaa5ab36c49978e66850f17c414381ec97fb0d3c5fe518b8e5a0c948c54ed39da64f049df8237049e4b529e0ced304ae090496a53bf9a4e090c75d4ed39da64efc119824b25a94efe77b82351ac53b4e7698ec1047e34ba76cced9277e08dc1278d40a77f34b41218ebe9db33b646c182351e052eb6207802f00662eb29ded3bd1b3e03ac68c53bd81de) (ReplayFast.packedGroup 6 0x2b5415247dd8d6e2d2a3dfc63518e64124371c66b0d5f1adc63b463384a6005c2a2946d0ca601f4a0986630cca1abc5988c6718e631b463b8c7f0d0644143f18c7b0c661b443ee46af87e20fac332866907361abc2df85c50b022ca45a98b3916820dc42b68a928d5f19a4332864d047e010461c8c4903661d5a31acc71168a2e2c824454d877e41221f7c6d121e2209437143898712094c1f786af0a9a18d4a098b7116aa32e231ac25328da327464d8b550cd218d4629454d84a60fbc1c4854d193a2d54548454d8a9a144412987bf14791abe12983ef071251b45a38b3916aa504c33686ae8a9b22241f7825328da2b8c5b88c9b18a6198c2a64ae391120fbc51e8a918d92314a51ec25328da19b4a3b488987de0e241298b55193a2d1c639941304ae32e21f7c38904a651b41f78b55168e222463988b5047e32e43348c3e9113094c28887bf8f7e28f48fb43ef88f61444129946d1f92193c2db85c507de19a426691f123b60d5444446afa8ee2d121f7c25328da193c1f78b2d19521b045a2866316950fbe1f786c90d822c74129946d0cc608ec61e43ef84a63f2481686af18b10e261f78a9107112b6664a811e9523094c571946d0cee2c624decad915be2a448d589bc95c70fbc129946d15c6198c35c8b4a95c72b8c1298511099a2cf25b5cbf704822f725aed0491f912b8e12985110f7e47dc7e4864f0e6217241fb85bf0b6e42245714b1d98be08ec62143ef84a651b436183ef16331b1c35c8c590cc6317a1f7c51104a651b459e87bf23ee28f435c8b19099a19b41f74b198cc619a463b823f18852c4e91f912e95c7412451ec2530c9e00d42db85c51801222691f85628d5f0fd41fb83eb23b609549fe43ef8d861ae465e43898d862d12129c25307120fbc5a2941316710fbe1c4825307de326c393825328f61aba3fdc7310e5e18aa357d0550c9b319c334823f18650fbea098bf707130fbc1c4825317d61cc439686fb16950e261f782530c9a32841c482530d8a314c3578243186519361f7947317fd0fbe35b838984a60e2464e8b3907de326c9888c530e621cb435f8ca1265a18d611d8c3287df4c4462986490e621cbc59c823b186619a43154389a8260e2465c86492622315462c8c3d04762d121c4c889147a315432487fa84a70e24398872d0c9a4bfc3268635163213842718253195e1cb41f78cb916e62b8c41e8bca95c72b8c5894b1984a632bc23d807d098a2b4a589c73107ea0fac39686ad01b219bc16b4ae3904628f651e8c2704aa2ca251ec243047a2cb2326cbff04a618d4657864d0d720fbc35e8cb88c9b1cc439786430c56190c03e87310d361ae43268bcb16e6138c33d8ad28c9b1b0462d463584a632bc39886351912190c326869b1915193631a8c8904a6320c398872d0d724bfc647463584a6320c65786c9189e18d43618c8a8c6b1cc4324903e89cf2d7451e43ef8e624da21c4cbef04a72fcc1f7847b00fa1cbc265825319122d1402083890c9a0d749678baf0de20e840d7854906aa070c3ab8c71198608fc80d8c3c87130fbc1298c89168a2fcc03e8cbf0a8e2e1c3ea87db210640ac88285a119862f3480d8c3d047e1c74638425384a62cd41218255185e313c3579311191e1adc645425384a60fbc39784e7071219341ae8355259e1bc21c4c3ef17e611ec265825309ce1cbc2db85c50abe18d43498649262248fc1c48ae1047a2ca497986bf16950e26396825517420e840d783cd0cba0e2231acbf30b8a16dc2af83ef08f6132c03e863515c62d3c12a8c608ff72d1c12a8c5a8c6b2fcc32b8635198e2d1c5c38b6b0fa918d65f985c50b6e157c1f7847b0996094c273863516261fec5a74b1380fa2b8e2a38ae28c6b1abc31a8ad5a8e22d2a31ac6b70d5e1c7431a44e7a3b62cc49888243116a30ac35b86af18ed094e32b83ef17e611ec265807d0b9216dc1d282570482094c8ed8b3516522b849888b1d0c9a0d745e592cf16321434589854909ce2b5258ecb35074a2d3c2a38b97163a406c3944b97835646925c5c67316fb08fc61e4b6ba1062e5a357c7310e5a0b1c3574ae1968e4c4459648b598e6095c5a34889a6222fea3fdc243188d18d603e8c8f19663314667801f0c6a44143f18ff90b122e2c665835d17650fbea3d8ae107de2df45b58643103201f41fa83eb22be0b643fd8889061240b23fdc72d0d4e22d4184805d23ae309c48d83c50ff540b639391d696fb190c40c8bfe96d751e42974b5d8d4e2b7a1f7cae107de04045f0823b22be2f721f7c0dd0c86206403e83ef20aa040c8af865317fe2df45ae8b6b17b90fbe321881907d601f41fa82dd17fe2df41f78be096d701a45b54ae195c24c44816947b8c861cc4397947ca05b2cb48af8b29047251ea570cb47166a18d48168ae10e362d4a570cb4f166a190c23d807d0e621cbc2df85b70b8a1bcc2af8b410b02151c2b68ae128fb19ec315547b8e4e2cc2816cb3500fa0d7458c8b410e4a1c645988b530ada40b203ec07d17d62c842528bf2a8f317242db931118ba1432657c5c90b6e141c2408504967b1efc81c454d8d82328203ecb3d28f2504c249854d1912193c7e4903918aa30f45b88b550f7e32e403e8633195e32fa5b8d41316e22dea3dfc5c90b6e2d5484b850a80fb1534a099479191251b43368cbd0b7e16dc39885c907ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4e36985530de11de67518db901ce348a079c0f30ef2076a850c5d10c1540d62fc91569bc717e429c946e9b3b05d40bf80a098471a1c03784d69627123431284d690ab40d400491cc86ab170c81c91f11f9221547d8815106aa44ba42ac64f2142308c7488d171bc640e42798d9d09da3a3c07684b710aa2c4c0878107222239526f1c1af0366378c91f8e72a14340e427684f30b9600d432790f1247e42842e580172366468a878d1f12072170c7e486ed225d428600b8e8f1b3a345c749825504ae03b412184b91cca39cc72a91d1009e041c4574b13843640e42e1803523e2193c5898c231a2e08fc73991e720d244ba611d03909a23f2432786670c5648dc2444b13a34641a45894bff877e410a5ecc03123692efe5df8d17092e34525dfc4b1094a39fa5a7cbff17c12d0600b856b0ada15bc6119475177d2a068788a80966b0e9c99c4b3194ee1a544f74a8197ee428400b83e30b6e0fc42e28bd916622c945a0872106c22d3c19b91850cd219fc320855f166a151c5405185802e2c94598823316512f66850801717b2092c5f250a1a1e242822d1c041094a168a8a7c2230d5943c6844824f1641438600b8243049e3022850c72717ed422e391856297ff2ffc35f8bf6a113005c5ec4c278462091c5944b2d802e309c6068235165941b658186a714913f2e08b8fcb207f0f6c2264cdb883a10042ea81db0f0a336c8504c5b876a316a816c30b0a4241c27f8c43304ca0c943e0903103a6495c9988015245a4d2a1afc3ed07be0d7a7e7c03516f646fc8d8428384060a0a050c095014120fe04e883e9bbf380468981a11bbd287600690e08713146c1c448f1943a166c4784d0fa7ee343c68e823b1cb5343e12a823d1a1d3f0e1d982f908953cf61de91c29e330c1c58b4f1787fa49ca77bc2ff25ed3ba606592be9dcb107c2f7830b20e13b56290830b28053b363538dc69d7714843074e8ba30a2012719c3fd076a111a702c3bf21c92dae28d8b6b173137ae30088888fbb10043ee4de1861a0a7a6abc30900ba03e264ec42d1939350e1dd90429a6317bc5cc4ccf88525172665c42f061a3f8a663c0a3053d2e2e2f78b8a998b04840ec4cbf880e4a2264ec3bb23b120be4178ecd1daa0944698482f905e35941238f18905f511c1228d56849b20bc1268245049208c477b424d993a08cc12647c388521f0a65ec40d23312e7634a8b9c9967029c2834caf9c8a4ffc7744ca9848e08c41248d4299433aec763823b1a4d327677182371e2d32561e08fde9827304ca0c4c8f884a1e5a641cbb325992226065888898ff138c2708da098f71074a1d4c779f2214c2639c41b089131c674094011d3931b62158dc68f6f101c3db4ae3861a2b8a633c40d08ad318620e84011f85317e065917a98b750647d092dc98b31754200945a915b14544564c538b2a05ac1434c4fa0da111a624d3c51009311e2d885669037175440d4c43846a391231cc12b0c7130fe21a817b23b12f0e3768bc2987b080c17c8ec68d1b0cbc3464c3985e241fa619c5e7014a079a5e6c409179930be21e92ba9857179c94e4b23864a10dc5914c1b89363472600c3cd038d2fee21e8c1a97d73f3c0ec4bcd864a0eec1b14399864a0eec216839897671fd43074baf8852371a5d2c5210c192e860b386f30b0d2e5e21b918c9717145c3064b7d82ce3e1a5b9c6f316e317bc93c4b6ba0be181a5aec71b17e92d4e2b98e3296970c347f84b3d8bf21602357c6af1e4d2ce62fc8582963b10c48fe4b19878e426a571c42f21152b8621c92ba95ab16c42264a93847239da548cf1f09363c9a51ec5ff0b9922d67418e910936346a3c6c5f108461e32444c4391f4d209621c81fa8fbb107c22347bf89ca3a1a371d2411dc91abe79e85731c5519ae1c2914e893f39a468d80e51b6901f603e8ea51d32127c748464d8c9a38142b88e968c9b15bc2b68e108c5f0fbc6f085471bd50fbe2a585491d150e2628a8ad284a70f140e0407d80fa3a6c2518e8e80fb12d424e8e92809700d400b8c352365005e1c48bef0096094c7e4801709f21bb48fb404b80fa012c1298fc9002e2dec327873107ea1cbc1f186ed23ee13ec152825704822ca48488ad480fb094c03e91f109862fda03ec2531f921bb400b404b87de094c7e4801706aa0d74a36807d174a2cc431781af18e2504c33286690986193463f804b23e215143ab462f84a63f2400b83550c5e319c25e86ed23e118be00b835d04a63f241aa8ba516620fbc0d7864f00fa1cc439780410c5e31fc3ab854523ee090c27c8c2b116a4244357462f802e094c7e48355104a51b21f7c2531f92005c37682531f92005c1aa8c6d23e2130c5a082571959005e1298fc9002e193c91f85b70b8a158ca3583c90e5a1d2200bc25328da005c8f884c307de31c45a2866b16f90fbe1298b7b002e47dc27d83f507c613e415282e323e2130ca3683ef0c5e2b82335c6730e5118be394866b0fb90fbe129946d002e47c426191f709f2095c63986e30e51005e129946d1f920cc403e8545002e130c25e87bf166231c46368c7b18ce18bc02083ef18fe2096339824318551efe1298017098651b43df867316d51efe129801709862d7231acb53168215b459c463383662fca00bc2531f9251b400b86330c6a1efc824825704a651b43358b7b002e0fd41f1864f22b6) (ReplayFast.packedGroup 6 0x742278eb11d5612941238235049639c47308e7d222219a487a8db9171a38443bc81a90cc2217223dc255105a39c2227c001294639f400d844f1c9d006e327923e800300047588c031a46006c74b847b1c9e46cc1218e6088f70004758844f849e348a00dcd2300023ac400d82571cf9006e0008eb10cae37b47558d230976006c7388c03049e393c01a90691d6e152c8d382431c22398402991d083e703540f993fa808b12f41b4401b9a46000412a8eb080031fdc73880011d2e348c8f194ac80031fdc73880011d46130c00d90391a46091c727401b8986190427c8eb310321aec75a4001889e36e402287f71ce219046f680e90002206423d8c030926348c755801b047606bc73080650ed2420c23e864d00a643d48f48e7d048a393a000c7f71ce2113c6dc80e91bda3ad45c784930fca348c7558001035e442a5c7c44f0fee36e473880e90a22348c08684a1115d1fde6918eab089e37b400d81af0fee36e43208b8f23d6130c40c8a511b463ad474b84a523912e3e6dc8ea30ef212dca53885d807601943b490832132442c73090ef1d691fde6f68eab035e006c2278db900761fdc708805500a63a5c73084a510ba1de48e2909890bb19048f584c31032368c8e48eb48fef37b475581af0036113c0b381bf1d56016472786610fc308d473046619b7200ec3348057171a3a5c3268779094a1fda02cc0091d5636e462e8da301be0d5402c85870c9a19a442e8b8d020d0d5662e903d08f6199c25f91cd171a47c41aa904a889f37b45c78009009a01440278e111a463a5c73081a1003652a4727823b1ce246ec15e8eab2942129422787e10cc12e3e7558c05180652ac7278b931d2e47a473080351bda348c00d81af094a52bc738903d18ba46ec15e8eb31b4609cc1488289089e1dac3b4876d0ee6420c81586610c9a457475180ed171e139475a808d0596019c06d81f305f5457608084c30a6647c4302915c889f00fc601823f00ca39f406e844f182152bea558e4f1a46300c8f494ad84763982a55d4a91cc2444473882471a4552a611a8d22a94f2e4c74b54a589623aaaa51c2571a45528602680510c9946960fc81f70b624692a4fc00d00120662a4ec83d2121526e200906ea46b17fc91a5499874e2faa9aec4010f8e1f247cf87851f0e06940ec530f88660fb41969446867f0ff419f52ff877e4c3a1bdc42106f50a3e00b828e98b70ff462d51b3802e46ca5ecc01717b148d60c1935ca3d3005c8f451d3802e474a8dac01723692d861e28b60a3e7180497f4d43885a350a76bc5dd24692c8e1df8b22984706ec8f9433b8c763b5a012c33b00491bf602886fc89eb13d46114bd58d2e2f52604c0171811305600b8c14964b005c5924c19802e3062606c0171819324e9018c92976310cc5d84a07804e281a918c40324610cfe20c833ea2f3301c8bc530f88664c3a1bdc2ed06f52eb69e08bac9ddb104477653f3852a4fca94bc421252d485600b92149823005c6085129877e44a28e8c01723a14f3630193cc97fb005c5fe52438796490a36ec32d0db9525e0a580aea1d7107477b4fa9a1d63ea48bd54959ffe446a5e1d12716f62f0a627cc4f0c1534e621d83f8998f104c6634ca18a52429a41ac323106908c66508231048e34e29b5c41d26d62f22359c2f50d664a52670c401083a17c462c844901c63382a49c5f1290a14843b350af8baa42baa48c401289d523e1fe902ca91b20145b75103880a204a7c5cf8b22055176290945ca917148462c5347878a4d1aa44c6a721ed1b2e3659290a90f343439391a8a4bf1e1440291469b432fd416587fe9b2f149c71f4d958242497a594c5fd24e909f611b8b2884f31e14966427784ee368413e8d9504f2365a98cc5f120e54ab620092ad252542865f3931925213b8e2f787369c3b166c850436fa90e0dbc70e8e2486df0ddc1b78ee2a90f3c6c1b78e2ca90b17c481b54838b3e50fa3c5c78b245552062948fb4a8ff0ea417e8ec6a8fb32846a582351dc52efe1f1844c916b2efc45a547ba0c61732922c0d3265d38fe2ef92449a1b38fc6868e5b046a39221a0c6df06811e462fa816b0f2151e63268e911d5615cc7044b61830615a23aac75516c14d4e2029352a6c717fc9b154778a464582736ccf90356346a13bc27d1c9609dc736427d84fa09ec7204443874e110aa3acc9722f551c63339136a8df146c4575467a8ce2212a36c5310a66130c28654598a42216248ec5151239511e16e92f305ad504e007800901652ee65dc81eca8072f0c81c9126a663003c0049330a803106c173939e9b7f10741798dbf206d4ffe21c883aa7fb164c9fbc51d0c1d4da621c80cb03ed2fee3018bfaa69710e48eb41e982ce07a2843c2e7210d4cc62fe8c79018e07e2996c5950c153ea60618fa8970310342f0920f170211325b2cfa724062d92988c5ed21414bfe2a081870b09451e2ca8b1a969317545a44b81a8b246fc5c050af880201fc85794248aa3163429b8609228e154294ec3cb03812fae2008beb0fb949060b391fd9f3e3e1a8ebc5fd10763ea40fd4791883a0a6e3c881ec851f0a3c14d83f886e717ec06c436f86e60dbc7774e1d9c5a0dc470e51bf80d600ac7d451b19f4e46961ed81e4a3331024947518d8c4a0efc19286270c3e2ec28c2c2ff186e4a9a8abc051091543c6342866d0c55)) (q (ReplayFast.packedGroup 6 0xf6c063844d275620fa73ed1bf03f539c62a08187028245b2730c41303bd393e0ba817f107d38468298dc918f207da6f6cdc9234934960f283db1b9207dc8d881791a4a31e26e4c0c722a536e60a581e326f2446c1ee809920a631e400a83db220207da6d1c439192e07da6cdc0c72571300e601917a9a4b16f41094c03818e300a5b2c40d08622d9222fc43108be45c2691c3131f3131fe268862a980b45ec90393cc9807030c8078c2a97b317e48734bb3a01a0054237856088fb4de423e4b958ae22d625c9ca810b992e3e244848b0c3e002423a4b8d88ea3b5a5c5c05509192b56338836894e7104c7c78097089a02a49a54a718a5e4582503d0d70b061c2c1b4497382fa435c38e81c492a70ebc956491f8bc2104c7c791bf0899245e192914c91f70c941de8b9491a31f4463d485d8bbe4052416c1210385207e2fd90149027180492441b980ba0edc0dc47f7881242523f2cc9703fd1df6307877d258d1d5620f872b04ba0ffc3aa47e1810240dc05f82f71fa11f7e17a8c588fb713b486087f88fb31dac3fa91028fa71b3c40f9290842720fc8c180768413082410947bf827620fa3bfc5fd261607ea3bcc4f927811dd61ff94348ee737240ed476f839a3f2c2e6476d8b362eca3b5c5d317151da633280008ea71d4c6b082351da11d4e119823f1a591d2e75f824b1de9198600a815b02c2025c9c9465780620af231bc41303c916b613282e08b43357411c8d3c8b13032c16d45498a424aca271c4e30a92234409789168a93049c095897289c7254c47d812914e1138601a906888fb177c30b85bd165e02949348d9688f7077c0f083db08bf16c40fd445d84720914692444f834a06bc67f44238e0e2fd21f7c4291f5d0e56292810e8723178486c43858b5a0e1478482351b150e1612782371a890dfe208883086ab41cc7d08f84869f0eb4222434984ba4b7a138c3fd26d5084e63f8d9a841331c463f87be83e710a4a2e41378356069c68d403ba66a00ea099cb7b00621592060d00d202d023e3938d0e80f72be4409898e80cb10ac2118aae807717948078fa4803f3fdc9e9401984163202002c39507220fe2001cbed0182000c68c81330116006472b91e7000900666f280c10006346462e903d057a1424638801920d23a641f78565035e0f2c48f40199a322fb4001808b1cae001611f8e74800700c46f280c102663a0468c8c5d1b3e006474c803b0962007c0d785491d4215942c48e570faa1f643ed87df007e1dd43bf876f047e019473a807b000a000c03f934d026e23fc10588ea800731746cf864300060cc43e9821318e209cc047413798ba02049a683cb0fa614245394133806a0d52060cd191cce030402b80df8476395a060cd190182479c6f28e99035e399c5f68b9300761594317823b1cae46d489d802d037e043c614885a818334640608e6680773a0474c803b1cae007c73387251a3203061288e748077346411f87251ce9007e68c801f096231745f6805717b244446f28db3265e15240d7803b00ca1dac7fc820908ba3a7426c92f880f71d2c03d813280b30444021874a8083010c03480c0807b2b540fd40019a46301460180011d62095473882571cfa090c730824f1c9e00f475986b71d6a11ec163925d001246041bf8385239e472a01ec649052a40f4109800b00120d3c1a29149205e1894138866b044d009e195929a8003348c000844e803b01340f992e28003195c69180011c9e00741258e7c803b000472780591a4600746f690f50ed21c9470887db1d563adc088877f026d00060008d231806009c73880eb01ca368c6dc802d009e46d2013c0011a46444462e8db901be368a000c03d00b2348c0008e8d003a37b40138669008244446dc803b06921dac3b68ff920561da473e824b1c9e415424984c11d563a5c2a485a1221638448bf8eb48693000422f8e8c8083016469180011d1a00746f68027008236e401d83490fbe1dbc22fd4a500c90d267388d230ed2094473e408b80ae46d2020c03d00b2348c0008e8d003a37b401391d51d2e126c02080650ed63fe43a98348807b348c751845f007a39f4330801d1bda00047468d231d4612b422f803d1cfa092c7278059004e444462e8db91b4600ec03484e300ca1dac3b98a070115117e7518d2301e21de48888e70807b348c87a8e11007a000474684ad00b200746f6802700ca1dac7fc875308f90166691801d1bda06b40d08e7d21ea384200ecd23003a3a8c0008e8d1806007c25680591c2200f43f08e4f23ce2f641ae8e7d009e3adc0d387790c6e01943b58ff908be13842718eb30902368a3f0c24b089f1c9c73e4059a1ea39f433480591961007600e86691a461f84260844f1d551f867558d23003a15ac4108669089f193487a844f19611da60008e8d0e4a3aac5c38eb688fb1c9475b401d8e4e00746918e7d0cd2092c82a8e4e889f016473e401d9a4639f400e8e9700b22da21a4c7211d6d01666018c05049609447278e71006246ec15e82c306923efa00ecd230082124c73e80011d1a3aac23e87e31ff22e1c1258eb706ba393a000cd230002113c758801d1c9e479c73e8c030066016470891d30cad0166000844f1d623aac00e8e4f23ce39f40d98c0302ce071411f8e6117b2013c02c866184a239c232bc23f1cc100762278eb1003a3a5c8f187e0803b) (ReplayFast.packedGroup 6 0x1f8c0ef8de523f23a041d08d188fc73e442ff87511d021f8c02a910d225a405a3f1cd191d32000413985811d1e16cc9fd91050c6e0cc43f191bf0f324b5419d94ca92073a6438380011f2217fc8e085850b0e381c31b93fb203a47e45918e571d020ddc68c81a90962240a751cf910cba1c1c2ff84130ee647cc92281df089a025c05485b30b0201540b78189000647dc75191cd15660f3c394400383121c1c2ff85810a42133c3938003003e52de73a8e450466395a922c5ff0e0e1dcc7c88113248a1fe401994a508f2405c33e8485099949162ff87070ee6044c2638055032605bca52816100164912a52c3bf298547ce7c886050a611dce2c2877327f5063632e87070bfe2fd48f99207286e063488694b6a40f481c2c351f38cba104c876943723e6077a358c7d7294a1ac28f9c65d0e0e2fd42ff843d0c0a43b4a66866d18ee50dc8f9872d082607347c894cf0fce1fe401991cd0e520d1ca2b54cf8e0e2fd4267867d1f6e18a491b869b0cae2eaaa66d437296f52dc2c04fb7899e19f4a5490f117be09a47db520797ea481c3ff54cb85263912a64c68b298f01cc26b54c5a90a28d2a61c4370e22104c0e691e523164764133819103120052a60c823296952fe197862704593d66353888a922f508c459d01d16c1144e46388bb1166116c2cc85131eb123261df891690c321842cd88c8a97b217ca5dc59b118d1dce2c391c1090a1dcc31b54b982de18da8e0c5b3238152de2d98636a96b0c941d146978d321a5c3155449a8920052a59c5d1118d0a469258290a963107c71954af89a6403a60fc2bd1f92132a425c5330a0f141c425850a8e270c943898c1e982f11e48fb86410c8e305aa56c7170e3a0d8a8c8c017232152ae18e829e9e77107c2148f3aa86f025ca1b54a98cf619f431547e588721f92a53c53f0b0952961979078a9472c4c2e654a18ba22bf2968d2d117a940ae29c9335205651762369444a89342747ed4ad38a3a145c569543781524b2a910c5b500ed3f8e80e92071fc52c5e009854124410c161828b169e7b060c79e4b3587fa2cd29c8c181272105be04b816ea86b174c57653fb882616cc2a08637089a02a40b053d38a624b529e6c3e7240642729d5c60108723e9c0fd8187192d487e28b8ab8938717442e989c2920f14e42f18906936326cc30289b10a6a487a9c9c015026a1c7497c539182ee00529c3c485098d4dae0bb813b03814a768f2929ca69b42741fc52f9a542005290fc599243d4a760a491bd251a025c00a81812539417e5bb8601086207ec0c38b1d0862480c20980d51ffe002c3309464a0bb3e6c6984b4d812e01dc2da86368ee7025c776475da48e4af40be858723e6435c02885b3002a01ac31b475985e21a9c9c38d308deb417c69846e1802200240b0461da0ba06e21bac52308c6131a131c2630f750cfe1108fd8840f10043b9420586560e8a098c3fd083e11243e38f9b16b23e7c99187c90f6604c43708207067d05be054801482633e6c94886590dea05bc102861d02621d72102c4031f364a4432c8f9f0dea2d341ba816f067a08141038758a15f107c85751c3877e470a971c05d076e06da96fc05323891d9e2f887672909498621c82650826491c01e8da3192e31e49308fa6807b05cc09d803ca58f10140ed52ad8bbe184c2918b92a2170c34132840b16960a7c324923f22154a6ea0990a2a4d3053c0e0525d9b4616ec09d916a94af107c52b524988ce1422923c41327212e961e68fde9633103418c924e8ffb0c3458c47598eb21ff24e4c805174925862f889c892af25841d4895685233f24286428985120a441fc51ff8d622fd28f4c147015251928f1ccbf161145e60cc9179022620da826c72f209929ce2f08a7297af2f5ca2b51d184ce4c2a887c41322fd31c6217840b04ca443c7ef4209841231c240fc5df103d03ee02f80faa39f47e43a88836a39710448bf4a578836295a8e4cc972635471681887c1033146ce7fa880d215202649858da299c31a946474cdb999e292260ec5d5131503be1d78c1c81c3336c67080e101de4ee2446c3251119469e19290dea34b4a64113805322dd460e3798c9d282e350a8c0c439286e4ffa8bfc5e1241e1134015916d886a1dfc035883aa2bb0f2c8305153883e0bd48a6cf951731452608c9110a2730bd420d9070a223014c0cc421188561cac0e58f9f1f360dd43dd4133842247fc099510b9f921592880c80316dd31266248b6ea1df0c341e4909aa1831e3c4208b5926461bcc0b38c9ca157119c96150378ce240da84cc36b19820dba841c16726c5414e376930ca07b1bb45e650378922416c02887fea0571c2c381862aa02b14e430185849ff305f49b14e7d8862180473e8b1c9fa3104c05181e69f9705fc75b4faf8a4a4d027d2c601259607fa63ac6ed18e93ade04c80ab00293ad623185252892141a758c1e307b64aea755cc050b013a8e01790aa9c23078c88d83dd07b602740488e109a4b30ac05285e726f204ec6924813829246f4946883f030206fa23dc47b257a051c09d8dc88da718045c185390bca07344098fa5089a15840f086e907b60f8c23586d303f601bc96548138c0214e40a181551d2e16ac9658015090a204a74bc6010a7217940e681f91f4e46c496583eb22710fbe12e83ee9d1b104c923447b82fa4aec95e847b07ca))) (q (q (ReplayFast.packedGroup 6 0x504c99740198c0a21ac00c8caf0fb21d2469cc605028632bc91b86ed0a7217fc9b18707190a1604290853117be01540608bed041a11a48949127202e1592657c1430dda14e42078605120e4c348978815150205143d187490bfe4d8c2c08055000b427400a901703a600145cb47d98cba0464435801926c64f440b387d927a2148449c93d9017e253a4d7c601039e1bb429c930d225e178ca2288151502156c968902a90d7050c00c860510d61d24235c4390c0214e4396917b2062325c69c846b236d21ae0a180190c0a13fe3a488c90c02073c29c840f0e5a3fe49b1870722f610f45fa85810cda00747ff90fb07da3ee21b7c41f083226ba070c419135500661b785d501c200644e540bb8836293a00cc86b06de10042ea814300322bf427f8ebb100a1e149498521061602eca02892a89ff2bf42cd80bb125100660a188c9081e073c132860522f632143b980cf019a0b2c8cf80191f2e0a7c27f8521195d473620c841b145941f696590ec90d719740a1836f22f621ac83e88050f0a3e2457e8129125141f60a1917b10d641f457e486ba5fa4d9c3838bf502fa21ac2c381350cda035484e90fb00d63ee283ec9290b363aea05dc439237a0f2c0be80bb192e05340e1436f86de203c3e888031f3e050c08c91f3240e252c49b91cd1f0e0c943878433077e41f2903c8031f3e521449c51f38286203c3e8811911924736182895ea2cf34c44a74da18a2e25e21b7c11927960dbc29081190c1a17c449b436f8a42050c08c860d0c1e17bc4bf859b130a2324383917b17ea0c2c8cf895f11a60f2c0be836f1b420c720a1c143118527263c289c8a1d3048498b414382862b1a639c2f318e5050e29081190286260c2ea87d981c2272a0a1ca7d028643a42ea91670bde1f6430688050f0a3e2499d812115fa4c5c57651678baa459c5838ff906164db44945167960e17541fe8afd025e0c2ca27936d083224a47fe8aa2a1d304644c142299ffa257a0a1c8c30a42050c3028229018141662ea896a8d5717544c140c18a722a042998bed0e9217fc38393630b02478402a8e9b221a1234642912d1d3e1cfc30f862501ae0f9c35b86bf1d3a399c34d82990bc63f6c28080c122cd14fe185948a8287050c28e8adc89c702fc51a414389c6181408c82290a661d2438385ff0e66050c45990590d56225c8e685b30b8614fc2a081810d2e142c85180ad0b3122ce302853301ae22cc0bb81810b3202b461641438c0a14cc0a18e9889c7181408c82290a661d2438385ff1502240c271843b20b2050c44b90e9239b161c8869105a74206fa874c18326b643a494d8c31185143a696a8bed21d24cba44bc5850b02060488641438c0a14cc0af81431bc9138e30285330e921c1c39993cb09c6225c459c6050a660bbc4598586912f059c0c18896a057134c965870ba7021c2c815507b950a2c3499d898e9f6f4e840e14ea38a663a62503c17d0c02281a114c6050c023a8c1144eab985e243474c42298c0a14cc08c8749185e14840af82289293145c3b34897912e17c49ec878d0c1a02fc4078a2b12921f44630489790e2225a751c5390e9234e63838eaa92071814481486790ce4cec4494c1b9a723a8c24c8c1a9d473a4c2598d169a7339fc74284a71a2930b618e8c2c98ef074497d47a38e0e1d2230dc033037d13f627e85cc85df381c2b58001008f161c8028e57008e197c1bb861b10661e8c10f82ef112f0c74733486b8e0e481a2ccd44901360052271c15f0c0a22b429a82299bca3a640a1c14309c5049e114886b10b6049c44b41438b32167c49641198826197408c81430bca2d8c0a581e7012e4e449b14c178a2a22da4d8c5f110ed1dce39682651a710e86209801502de051c0f3418d850e107421388868287046432e81432846060c5b083a104422da20a1c1190c0a4a7463b81190cba1c1c61785ff0e5a104c0e68143026a0e840bb816f1f22491c84e9391169a035c21d90590d522b4c165869b1fad050e7c88119031a491c0a145138de21ca20a1c4730a25046632e814302310d3630f8478865b4bf460b84c6823304640c6865d0bfe1c1c3b989b08233063432e834d023218147c8853113620cb40a994a5202e1214730c4c7099a22e633e8478865b044c2ff8413039a1fe437084c7202e05bc241912d1f6e0cb439e41198fc616cc1a6841303be3e440c688b90cba1c1c0b385ff039a160402a816f023226c424194bd0e7a1cfc20b828710ed1cf6396873d20f241ea569c61f15a50d3632e870717ea50dc0c3843d0bfe1cb420981cd0c0a398475194cd18ee441433687f9097e515c1a683470e5144167c894ce9d4706344d8c8b113613986a1b8e6095a7188c310832f20f526c63028f91120714d44568e98831b1974209818d0bca2d8c9b1814302964e4404b81e682874d8c38385ff0a72160402a85e502ae2d8c20987e3028619823f1c413089918de2f893b68a5b22b44d889b6831b197438384130c0a063429681810fc514b632e8707031a161c1d08051120640748e086050a5a3e4431b92d515a60a4c621ce5718863462296cf910a59240e32e87070826181409a83a10fc705dc0b781df02ee05bc61785ff028e4e4484e8f91169a035c82c8531059630a21d0c7070bfe47042c285412971063632e8707082618140c68f911d462b4c2968e991206) (ReplayFast.packedGroup 6 0x1d0c30284550a6a148429980031cea2fb468c861d0a72178c06b92fd0c023f54a20461da7e6187229ac6050a6a22b44818d191cea06cc030823f11e61d6448d44ff8c0a13fc001860508aa14cc99782930a4239d468c861d84963912304ce751d3206cc68c45e9a16615a47bb86bf1ef515a635d86c51ef114b65bb80d683a307443ce44ff8a664b52271d21d054511ae2e9892088d323d405f88de86f3336411e8cd286e31d4c6a0434b9bee35f40d08e38828711a426541199aa234fc11e8d7e80933e4430285310a4201240ab93ad000643bc3a180d906960f24205929d247a115c21880d70286046211ccd41047235821a5cf9106950d8ea5484cc86971814298852100060124877874301b23a7c5f791e5253a11440ab93ad039a0d2c04b828b28821fdc06b913d1b66395c159811991ea04644cd434b800643bc99780d7119244f400194650282102c0f285b1079247940e693cd232246a219dc4cb183e302c150432d854a192414f40499f220122190d04d0d2d01260e680030e86102c3028049065a0994186842f1fbe48f41d287230e4e0f3429085311d362fbc74c8e6707f20c8419d834b2152442c1978fe1264d0d2e2f893ad0c1a200c9aa892b0b360de4554433b8d7e0cea1a2c221032215a219dc9cd274a0cea19ec5c526b60fe219dcc8f13590cb602480030e861814290853101b2035c6d98e9f149a02fc10642ef802a05bc03b422f8ba6291208cc5f10c1a200c7cf8118828714840a182f71e66083635389cc828702fc17b8dc48257099c5a64119a0e628b2060cb690cd232c488f40b3a00a1c6c334822f0b0d0126001840b0c0210c45bb81fb240650dc0c394650cc200c402482651bc1012682f8002808f04ac2cd861d0c11009625d84af1ad5007619e87b5101d001628a8cce80070014454801d0006050c302874908d634e200ec005114e1974001843b0e5a1ccc132814304e615ac91b8c850e0e2f7c10686eb003a19f463e80011946181429085311c8a2fb47508e9b22261b4432a8de50df200943af8832803b050c0018c85246e2f7c375820d0e0e1cb421d873304ca001420782730ad6181400e85331c8a011c34c82a1058e00045f68ea11cae1b4432f86f910561e6401282331bca444c73a40478e0e0cc41398bad00023a8474086d106761e6c41394631d31007628e8ab08007000c00288a6800718140a180030e921e8c023801d009214840594049985e46f409a80d7009102ce3028003008e00743a48c2f0e661e8c4594047828626bc657401d8a42181408c8143008e000c3a493cb0bfe1cb43d19237000a007406b834502ce02cc6da93d9136e166c46e40b389c626d200ec60502861d242ff872d0f460072023c5210c0a1d240238005121a183c4018f9f298a26d2023c0050c0a14842998eaa8007001445386050e920014290811927a2000c61789b90be218344018f9f2989000e06087070bfe14840a1840f02321814001853909fe4d8c43585810a62035c2418bed008e0c9439e912c808f438c0c98013016630b2001c7070bfe1cb42908143246e103c08c86050bd214c41968bed00060efc896918b18fa0d2a001c6050a622fb406b870700021ccc2b58003008e381a001c5ff0e5a1f6487181930a822c5c001862108f1030608c93d10e0e1ccc00285210286181429a80c1185e4d1ca0182ef175a059c296878d0be2257454387e114550306002852102861814481890d09fe03021afc40f1f890016002865c80330c943878433077e3cf48ec8363265241da002c72d000a050c21d90310bfe006408c9237190a1c1c5ef835f06e20c941df906686e31bac00086050ca20f2c63e8729112e0dc429986410c7a16cc5e346518dd608340008265081e0dc434c82a71f2e02b417182cb0b3221ac65b9061074a1c9c22586510f9e22c4a3793a686e326c4106942d0c0a14c460b860d1c8a201440787850fa20dc431e8e9b10da21e41248c5886e3099420782a71f2e01e417182c7276a112c72b837110c90d7e0a19237000a32145ef820d04ca103c8bd82cb05a60a8431e8d0c86970f9c1f982690e2642448ac418d90b2018c45740058cba3d640a18005237a0f2c61780d7254201261e5840f0b32082c056814d06be52aa002c1430e0e17fc3968f59081e012429c89af0dda4d8c435912f102a051400240498e0e17fc3968f59028648dc08c8019285a3a8c02480d7063a0d140b394bd031a21c47344345a3824aac2c3858518ee121424185990d2e02b423390c28093050c38385ff0e5a007620781cf258a45ec21e90ed17ea00747ff831d07da103c14f82a5068a0d2c02487289d47006430288b128de3a8a7accf59268e050c7ac83cb003218142988c171cea0c7489e8e670472395a7acd02b1eb2046400c942d0c0a1d249b18167182e26c430688031f3e3e1c43b502b803218142988c17297a3a627accf590e0e1bcc08c8019285a050c30284ff0a62305c17288611d313d660a1860509fe40ac08c80190286103c3028531182e2fbc74c832d01b221847ac8e9e865b18040e7917b21da2fd4a6485e90b9a15e4196502b828600649628601205614e48738581200a478482493bb1a1940ae96288b1227a346c72c823f048639dc3938ea49f7319c433284cc975b11c43258bac8ddf1bbca2e486b8a72160402a90e68fb3)) (q (ReplayFast.packedGroup 6 0xabc07f8ccf1256023c22b819b081647ec350827714491d7e21892c50ebe31f2519c5ef13991e2e2e9878a934f29342e985f10c1a200c7cf8003084e07b40b38743146641cc4d38ccf1549269e38783c3268924ee00186050e86269c49d852b01b23a7c273859f11e9269e00187431276174c4d38a3c904f17c42cf8826947b24ac2cf8ade9277181451e48e39276238a65bc5d3199d23664b2943f11b11a3e34784d6855f399c74f82af1cad320e4d28c83127132be34a88ee99471a544ca4c8f8d2a27e263ece691cb20abc7544a3d8a563a624d3c4290f2e139c2cf8a3c927724ec64189a693f725945c489fa8ea71d4c2c04997932e2e2449d4c358d4e26143db8a188d1f1a3c1fc4a338ba630d24cfca33287e267a61aca3d11e9037e94c80df185b11543244bed83463a2a39ec73d1189030606080b285df42741774bd78bc63ad25e9c5d526b915462f6855092370c2c48d438d871a44f22b4c6c70ad12f1e290946e9773148460b435986b246421a4c2eb06912ebe2c693108fef10b43fb477f886a1dfa1b7c41d06dd2eb60248b00811730d40454b4f861a426a58bc43323191f667ef8265085e0c3492b840b0fb115462e8855095c710745dc4ad3883a0a1a515c40f1fe1257620d841f083a267a001caed0a2a000a3b1c3af145508be2cd8afc800725743b18003045e23d42f8860d150f203c3e889c7860e2ed24aec76314691e2e66789cc8ec72bb45638003125217c42e9860d101e1f4458b40038006272a367c59b138d09a6133826909ad1b360b38b228323073421b87110bfe44b439683252316054c0a09457213a19bc0c894b48d6317c44da44e384ba1e2a04fd3d127464eb2001caed158e000c04f8a4d0ba62c1c5718a16813f29340018ac7142e2a5c3e684230ec61a944ae4003958e027c00193a309c64b1448185d312522c1c53e8afd15460ed41fe859b28bd138e0018b850b6e104c05181df258a240c0e7843d21da45ec7d48423030e00c40198ad30d62138c31281010d36082204fc09f149a1b344c1841b0ba610049a98b0714fa17bc464860d1546203c1d78bd28d9b174c543409f813e293450b94011305027e5268003013e24a44c1841b0ba610049a98b4f0f921f343c28763252629f421186a50e0e10f43968601039e0bd436686cf15fa1a4c33b8539209216043368bd6969f106c5a6c2f508912c5e1768bb4952f106c54b4ae387fe0b9ca024a9785ce4bda549ce1d0fea4a4a543c8d3125610041769404947b333c4954a2b88024ce204fc09f012641f24aec69512b926de48283a711f926c61ff9086920718047388903013a02446e492cb03f1240e3008e71135e37b49658dc912051e2e20381c906461e2a4d7c41102a6077a4aec2eb0d99222e44586a71189246e18189fc921b4f4430649039f4e0f9c91091b084df135413747b58e3a161219ec33d0f691d7e94c875e8093012446148f3a68e44f21c6cb69071a0e2c2c340058ba600123afcb6d24c61d7a459c6a7175d22c68d19055235122b636c934c90e340149ed483390f24a54466482b866e37ca413d073152d1f8672c8a931cd11f665fe829e8f6b1cb451e479d834e38e23cdc63d26851e662ff912c81bf346406f8e668ebf2db48a58fa481cb373478980e51abd1d6613380768ea742c42c140278312009a3a5c0bf14991cf64e680bf149d1c4e009800d26ce3e9237ccd531e2a08fc77544ff838e1f9c265437186e21d4c3a544fd89fa13fc1b886f9046634ec2a38d468df334cc2a38d2889ff092c11f8ec51d7e151c75e44fd9d9e13f43a982351ab513f677d8ef50a8e3bc2275d1e10b01130e0d38cea8093000c3a1840b00920994877830d085e130c275938d09fa4c9c851883d00a2013410b858725ea0a8227ec30d04ca102c9268b4a8987000c02486f9019a130c7ef8601039e10bc18690ef04ca1d0c20583c30e3a0cf42c081fb2882007c0568ccb16960cb47f090f089871be4024800309fe0c3406686050a6214847ef87272882399c63293bc8093130c06b84c3000610c4389840b0092115c97e93670e8603642188601039e102c1e183c90e4e51047ff93cd00e630a45a7833d09fa0a92024c4c325fa012438986050a62429461447138006115426184ff0e86036406b92fd258a44f43898bd5234646a433e94a9246e085a389c6050a621484324419b833633ac68981b11a35130e001874301b21cf45ea84c309fe102c91e913d19a2343c047871323511cf6261860527a51c4e9a4923729511be658e80028d3337c46f781b3036233ba261c4c30e1e000c228845509fe1d0c30280d90d322da4060911f219e132c2668189032200d42cc85308d334d648d191a929520a4c5ea8531265d197e73b8d1b047e3962261d13d0006115427f8605234646a438d829505264cbc29884c30982430c88b85810b6251b2328c61f231d14d62e3833c8a5b1ca431186270cfd13fe00184ff085e0c348778265081618142758457247a1c7429685331852023c16993268a5b09940e78601067a3f8c2c044eb89d62b8c3378fdf07861c742ac813889ff000c27f852d0a69192673a8d19047e395a29ac6050a6614d230ecd53035633fa29ac5350c3a13fc0018c29015a026ca2080d68a6b13fc05e80030e8614d4001861d07861c9c89e8d0e8c3b13fc05e8a810006) (q (ReplayFast.packedGroup 6 0x17bc2e983d116de200c7cf8f9b0c7226245ab89ac8c73000c4e985ef20e62aaa1e8c40d00062d9428a85d3199e0f444c4899c87a314542e98cda81bf0f4431c80df159226142e985ed0b2a182c402878517223124512843108160c4c22b83c914fd037e31c83d1158e165400180df104e0c4406593690da6527c60380b90209209e2e985ed0c16200c7cd8d310f6f2d5c51640df81be260a3afcf9b22cd037e2e985ed0b2a182c4028785039e037c188888926d23e642df8c710f6d037e2e985ed0c1631244018f9b1a62037c4f2463980062c0c1e881cf0ba6000c2f7863912d21454624860d199e28044028a37061e1e1421c80cb11124da41328b910b7e0b5c96f8a648c730f4400185ef0ba618e428a8b6f199e20143c28a490da628545c489808da70c442188265154918e62f785d30a2a333c4c08b6f100a1e140e785d318922e4431c831111124da47cc85bf18e227b231cca271a4627821e8c00313f62634568941b0da627642e985950c1620143c28c5311e22364413875f07a2267c31c81da8da7174ca0d85950c1620143c286d3132e14541898f9911c51b4e2e985950c1620143c288f1131e174c6248b91150a296c3698a24931b506c2e98acf131a27545b78c49100620145108f9f0f0a0c4c8398b91155a3e6454149fb8006174c4fd8b4f0006506c2e98515199e16542e9860710063e6c5ab8989135a26741888f9919052d96188923c969f000c5804a3d886a28f40fb4aa581964c249b44a9d96ae257a51ecd9b030a20fc0824a2b96ae2a224fdcac3136a26262158c52927717b458148f1884e314a3c5d12907ee1e2a474c41f08322a721a2c51b0c1d083e3878433039a10441df8b17064a48dc8e183450dfe18ac0c492ff25e2083c00a836104d60d62367c4010baa17c420e86cf0c16313c5f682868fef09e442047eb883a0ffc07741b780ba0ec40db400380062bb21ccc2fd26fd092634a83010491000e0018bb90fd50b363fb82cd07311fae00180490c0a1a843f585310d2a3a723f5c003127504e62f78ac8800704e4300888900050a163c289fa84930ffc9cf83d5050904e609c824911bd04e612481390a2a28aa09cc24902721d0c48e87eb0ba617c4306880f0fa2244c63d88ee8fd7092409c8003123a1d0c1878c850d521fac2e985f10c1a20143c28913277202f40828079276a235a09cc2490ba623c409c85150be2183440787d10092216447490eb121d04e612489310492262440787d1085623c409c88e92876243a09cc2491312200c7cd8b590de6000c1879023027123c628a824911e228ae02486050a621a846578e9c91e324ac48e89891006000c7cd8b590de610bc188935504ca17c44788c67078604e2478c8f111dd26262f885d3123a1832478c5d30c1a20149e288d6849309240248605131223c428b85310d42328c74e48f184922ee447849a7883e50ea4c4c2491772092447885d30be21834404877b173e24ee0248a1691e31814124853100921a84438d4671d3904e67cd8f9f264642840b381388feb10cc84a47eb8826028c1878fd70d36104c13280a30659092612489ca8fb303140648014849317c45b78a8704922b1a3c5c3bf14551b3e20086cf17a64b743c181ab23f91b3e7c4840117a606c496e44e9883250ea124c003085e0c443c5840d18ce48f41e4871d0e4e1c8c3fa93970d4221c427486cf19463b6c7be82491e7113a629c85e528961f64435855f00f217ac22c8515194613a43f5948c90e321c42f88b6f10063e7c8398c8f1d4e166c55347f586221fd2438c5f10a7217949d1944b0abe01e422c851516de200c4028f9f0fd641cc64784e88feb099410447d9881a512c854883e855f17c415747b797222e244f7478b8e86000c188878b139a0c443c589390bde1fd45b790ef100a09e44d2478b8e861e2c4c785f10ba631245b78a25100a43bc3c28b9115091e2e21787d90f6e0fb42f88b6f10063e7c3c5907312c51f662f8842f10e23e7c9aa907307da09943c587d890e317c48804827900620147cf878520e627ea3facc4913291f6662489f88f6f17c49aa91008f170f0c872475f900620147cf878520e62e4453046d387762d3a31cc0790fb10ade210821d056d0ba663b8014850b2e240448284855f166c31c4277817e272a104c40d0146331c9ce946481ff10a4395939881ef38743fa8cbe81bf102c189923c80072bb428a8002811f209c3054003949a023c2e98003196e037c3b3874301fe24c44ec87b70c02263c07b8b6524b103fe3a18049144903de04182e90ba61d9c07b80bd163a272a06fccb701671d0c466408f81fe269c001899b163a4b14047810101bd023e00189a701fe266c3a180d9258a023c0598a470b3623da059ce691d52082435f80b31d49023e00189a701fe266c218860103f64b1429c8871011e09dc0cd88f684ef10c422b860103f647ec8d442099cd2346c11d8e5881ff269c49d800301fe0c4c3508277055e10c43008b1d24061b4c0fd8903020243fc0c394650ff2082213bc3130e861e2c58e80d9020230d474f40ff800603fc206923d055e10c458e827718cd0abe0018743134e1e2a07fc0030e86269c2e9878b08622c7496280d90ebe03fc66789890f6e23c4205845704ef4a6404740ff8006269c3a1878b086218040fd8b1d01b24b142e9853910e2) (ReplayFast.packedGroup 6 0x399c20d82f511ae262c2f685951be2300c4c14e679192240c4c148c99192106c17a949102423afc3768bb715cb399c20d840108921f3c3e285d5125241bc8a3859f15c93afe20084490f921e149f08def0bda287c8f1892e92a714940638dc901424922464c1cf0e5a180c38384231d7a232420d8aa315fa254c4944a9395fa2a4c4944ebda076414c4358b6da21a445a3ccc5ed124906160c291748e2310f45b687990e22063ca604eb5930216344bf4eab8bda44e2751c3ff05ce4b82133c2671fb53a2e3768df38a7a05148974de981be24a269cc59f0b2a166c5738de9161d2b667dd928d013a024456c4bfb9a7205344a3c17d037d24fe97e90b68fe737cc50b47018dee2d5c3f98908875b0bb41d688108c5343b40b9917b185e180c39681cf0bce36e45fd80730b9a150c31386290e0247fa355c94716ae24fa12dc25b14fa1aac5d683cb1c66230c61f85ed1d16253c5188e9d883223ea745c5ed0836260c47dc5d5080240b2355c44106360ac43be8e4f0d56223c4f2894f0a4223ec95946ab9186110418d82b10efa393c35588fb91f6399e2f68b009c9f0f2ca0346ab8a424efc355913891f70f2c47d817d0e0e42645514e4b931e289496088cc987f103c1e581cf086a0c9461f906720f22ea2719c149251a02a404b8c79037937ce96089829be34efc9e5906e84b7096c4944d5787fe23ba4e7c59b148d1cfe1df873e84b729f412d88c28f5b1bb4983425b949a1df412d8bad139e165476a83af1545096e3be860308360c2c29081cf1aae10446f88803101e1eb43e8943b1f0a112c4fc83a523161c2421b86a504b537c6588860f1602166c0ab8afc9aaf14849df917b18e602f43e6877b1aad37be2ea949a9bdb258c54a8bc1154d37a68298b0c9bcf2bf48298adc8e7f1c2439f4de18b3e4fda6ebce1d14f1304e20e8c12954b10c47748aa5249d2ece2f18bb2954b0f7c5524da59b3a34a4050437986f208ec12a8da49bab10349cb4b79a19a2de26e6d0fb0c3e3fa26ddc2431b75206688c88189b8b05d496b450988c641d426885090c8a2f5a63fc509209611b463f4d459a8a34cc76f82431d89363e1018e4a9adb00946b6411f87ba047a6b7c00d001206726b2c10122f5351e20a83f89a8b351411b824f1a8d351678582351b1d09066b28d6f0482095c6a24d6f9e1208fc6c540259ade00945564d6f895212d425b8d6e9b6b3a9c68f81af1bd135967a98d6504863be2675cde71baa06a46754d6d9ada35f26bfc03308e935ae6c28f7d04863c12677c05503292f8e0058be28e73044c84945918b221fcc39c444fa752113c6eb81a919dd2b3e9e08ace84d309a42e64d5b82fe05d49374d3b80a6071269cd2bd237a372256ccc790b6616c40fd81f907ca031c56c8dc88b2317cc2c842b79f560ada694c32b027e494a691d2e70fb93386288810699b74b0c02a84c699330f14884410b862e042a3ddcc9905c11c36386937c84eb09d43dd4b7996f24a1428642818a4a041a12ec25d152e2d6c1404cd3877a10d48d34a07940e4af2665c3ed0652511a663c13d03791fbe18782650fdd32de0518dc91bda05e41774cb5828e0782657cf931e2d204620f88108bb70f1472781c4840f176c1034c8382fa07125b2c40116c9021e2fb84010bb6107c3ee8dd115c62fac3e3808702223e7c02081ee98fb446c0a58e4f0381096e12d934f22b11fbe77487ee886f10dc9b04c7187963ec239fc4372086476465a873e83d302f40f481be827b04f40a68014986b1a9c17b87d297db082c00a48e785ea0bac4734905800224ac48286f712490dee2ee8562869f0dec3e3841b05da0d3a5e9cb5716012e9e1ef826b189528f651e8488973f10445d18141172320fc0f24b65a6760ecc8a144438dee110a3aac2e7074e0c8c3aa484f86020c2c4274acfa3ee0a9a556cf5b1ee612c46bf4a8786d2043251ed15714792a0e6aa8f2109623cda51ec66d203a0b6a51bc63d0d3618947d949db82de3e3a4cbc4110e5a10f4301899721da480c8bd8c07293e32044ed8fcd059e52b45fa49afa1da366c8bd8185107e26bc6e44a27816a4c940ca49cf8e122fd45cb866f064a073c21b872d28ad15d62ca85ef084a1bdc2ba85a9139d037e06f8aec8aeb2d5c0b6857494430d644fdc26b00291e1e0b6816b135116460b686f70b210b7e3c1878705be16ba369c40f039e10d41df832524da4ca41b0907920ce0d645d486d293db17b499649e18a2a0c04a2d49978826028c4cb49d5950e451a4cfc43d039e1cb41329031061e032c3e087ff22220b5a06fc0df00062c042e985ed0b2a2a1c3054997a1da45eca4f919d03bd26363938ed892d323c44dc40df958e1d0c06f495d84d61fd2471c5951da923661da8ed4904f257471947ef88722a923bec4410cb9037e30280df08821d22369d1d1174d0b7e3f782de8c7307440b041b782da06da1e8c5950ef9037e06f83d08aeb1bdc2ba4589993a350c50e805321764c4a1e8c8c300062c042ca85170c0a14c474c40df960e037c563428385fa0a0a06fc0df081a17bc2e9800307a218e428a8b6f199e200c4038f9b0f0216242ca8b57145a22249b4928f0b62059c1d28fbd22e1162628a85d3199e1034524831111124da494785b122e24104029858919c22a8231cc5d30c7214546678a4c8c730c440658a3c87a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17442ea874311ce2e0c698898e91cf2c348d58aa691a70a6c04f8a4d0322234c3a1859511ce2d7c5498e7c91cf1d0c2ca8acb1cf9234e14d809f03221d0c4d6857513b116a629088a285370644526809f053616a448788e711c2106c2f682f512d2164c56988d71232175429f86ed11a6217c0538bd695a715ac9f049699bde235a473c90f17062384473858d1245239e49685d115a622cc0b3817112622c8c48545a991ce16a44b486cf130525a62ca85ed08360bd46f7893891cf16a482c89688b533e4406f429b8322293404f89290b520a6c2ea8a9320b2251417a842727c6506214dc8f1053516a62d48cc711ce16a421389131aae2e0c4964d578bda17442c68d5720dd331e5c18427162a3e7c40187c711e22ebc9f28a97143516a6470829b17062b2a14dc2eb13da203c3e893af1371059609084270bda15ac478816b0b520a6c0b283a50de64764a0b9042998b101c2ea86a71a6243dc42081670f0a33140de419183222c025c4d2b517111d9e21483ba832306443b38eab149a1d0c6634db38a362b72663c3c7160e1a9c87b8cbf82ce0712464c8050f0a200c7cf8407198e0762457d49310d11df658688af131d1d9e0c88eab0ece1df452648618be24f2c30588050f0a50fc55389f9197e258a3bec74300064a0c001877d1252166c2cf8de68efb2c1c3be89828ecf0644526809f0e86000c30280d701b223244309053178e14cc74f87671b6602fca1647678ece222a464c15710c3528475d949310c252ec4644ebb884e4ec4954873d111631b2755c09f13950ade21482b71dc53a368df81c49cfb22cc4ec4753a00a1d4a733c8ef0d9e25125bec0bf11852a4e2ea89388323064458048138802524422481210f8e3e7c5be81c28323293404f8ac70322272c4098a929cb3519c9764a9385ea241c62c8982920f145457648138006204c0ab89cb177252843b388c286ab14544e0419193960bd420d8191120e5284a4983cb1186204c4c1840106a920b61e588c310264efc1aac4490f8e3e7c7c38167130620b4a484191939618143a4854d05ea39642f881911526260a0c8c40f0be20bd4057819112520d545514e59a9422bf450b83ff2196166c4944acb8ba227424c8c63f0e5103de5018913159603dc4b5454d8bfe1c1c9b190530a721eb44358581202e40cc2a643ef8d4e0fba175c2f505d62642719c3ff1b7d331e0908cc69be317c42a44dc78a4231a2669c13d038d331e1e38cb783da059c0de4c6982e21e3261fd2af2631027e04f8a4c97f711540e34b4985e239ba572c1cf248e104c01e879f24064c049e688ad03be0fe45fa87d724111b6e36d832e953f4adc4f5409f813e29f23b0d03722fa2fd2388c743158d087628d8ab0813f027c3a1821c84b706dc551409f813e2b1a10ec25b043a197458384290bde2b940b384311fba334c1898b7717861c4439a8b01108621143b087af12122a7c5534ae5878e45bc06180c7198d2a7e94b8a128e23334c2c886f7154516465bb8b0087770bac388421d813e096c1dd8a9f15ca2ddc5808591187e46946388aff0b1a396410e8aae95cb28344614ad98b1a4ada54fc25b013e2b241dd88a7141b17540f943d79f721c521ddc3bb07ae260a44fc3c71f61164621883191fb90f5e1e394068777259c0a48ba30b6210441e58e3307ae0f94900425b813e096c1dd89830b224a0c6f44591921e037c1bf89668777096c04f8ac71252102406f8b07141a2e0c4d78c6f16020eec54f888b113e164445e4a9f8aea2a7c2e881f2941b2c1c56c886901be28342cf8ae520a625c2572d3cb03e52b664348b0716021654506c6f51d75273e4d78002877710c41dd922d257126be2f391711cfa079247bc5c918d122be65f8a2484b737a449488af013e2c1c56384290baa23dc57e86a704b523de21485d511ee2c042ca8ecc91ef0f24204843108ae0c4c19386ed163a20546e448f5a58a2b0a457c8af01be1754464892a915f175458388c9085223d447b859b0b2a167c58088af03e622f2457c5d503e6414c45748f78bde17546e392b7111523d62ea8b0711921df42ca8bad142d2326a2c8cce8efb10a42ea8ecc8edb23344988e4b161a14843b6451d8a3a4aca3b1ce8d170a491c09d85b5196d1cfe06f88fc8e2317bc35386952515027e04f8a7c84b7166c6e3409f813e096c38887630efa2b6439f894b18e2334c6e08a47149216342f683071bdd1df606f88f68ec72fec001471184b61c443be873f887a180c464471184b6027c388837f12951c4604f87110efa180c39f88f50ec62c6c52448f591ee165452a4711813e26bc388872d0c02073c38384231d7a2b943c28f89141a23d24d7d2c5139e26bc3b1c80f0fa21d8a4e7cb491f12048447a87ad139d2d263c28ae58f921d8e47a8763145926be5a48a4e92f314544bc49978bde261204fc25b0efa180c21e809f119345ec90180c3025304f49ef409f919204a4001809f132e234e06f80031242235c497851508023aaa094c12911910d162cf834482533e444c180a711a6106c094892f05ea17b44d793e11bdd04a6200841b05ea524422487cf135e04a43e29147161126be20d949102423ebc57248d38c061cb40e7870708463af4494841b05ea52440948afc91932324001899701be37c44694997935e265a6f8c921280223ba464c37f1192) (ReplayFast.packedGroup 6 0xbee2ea86cf13122b32077c019011e05644e9893913aa26e2047c6ef0be2023c17d8e67277e1b3c20e80ef18f6263c4b187c724822c8a17dc01902b203dc2a68ad0811f1bbc2f8801906620594215808f12d625149df80ef18f6258c3e38433064a3812047c6ef00321b3c56340198e8624a43778019011e28942158189943e25142ea8c52811f0064377808f0312263c5878d390baa27b4a1f8805155e1e141f6903c8313263c587925f0ef9023e00c86ef079205640c4808f218240f417d878502421bcc76290dd02d6262a047c08f0baa30742ba8962811f10ac04743ed82423b120c4c42b2796023e6298b0080331bbc0478a250be20cc40b2842f079210240c483250032439464688030dda387450d41898c7e1bb4986894513f228242ea9482811f48dc377833102ca0f2420483ed011e0c9458b870f003218ac3988c8d03121bb43b6408f8be22054376930d0f5a263c09085d51d8a1e0c3c28f9f100a023a40acd3910c10fb691b85f10662059421783c908120fb41928b170e1e006486090e50c5632343c288030e621bb470e8189130e4b0446343ed8c7e1bb498687ad02420fb42ea93f912c6167c28d8c3e87db20543c183ed1d8a167c4bb48159f3e200698c8aa28c7f08bc43040198e1e0c941e484090dd618fc82480188ddf05644e5469d883a17c42e88e1d18a6203c46889f68d135064324cfa118f518be13580c509a6025403b45898a4a41d22b3c0c91995130e2f6896087db502c46b943f12c50c9e339858685f70c94204858883130c94188842f0812350c64e82230442062463180a100450b16846938a84db0c1c17e887e84af179c3518eec830b0c943fa801706c10566302833102ca10e412b8185039e09b400180df02b20c3c42b82fb019e0b142988649175a2fbc74c91c50e3a381c2b8800085f70614198816504ae099417d86ed0872073c7d385bb0b6216fc63542fb830a0cc40b2825704da056418780df10ae000c0e79129087218140fb8fa70a6216fc7df91490c910566001860502b2267c877874882b3000c0e79129081e09943768439064e033406782fb17fa0a7c0ac8b63156505668528159293e00bc0fd85bb188d0bee06780cd05f62d8c9ee42fb881e099498292ef05f50c9e0e79129163909b61988165030a073c89482570dda10e4136832707da3a2c64b43ed8c0a45ec3174327866205940c2825708721bb40e7912904da09944008df3192d0bee20782650872073c58e80cd019e325c17d9175002e44c2136c5e308de05648008567293e477a0c2c1850662059462f833102ca061430284c2831717bc49d41859bd2095c5c18185063e095c198816508120f241938a21192e45ec198816504ae18141e48a2118a21bb42048327192e062c21c92db1b4616f460381990162014c9af92e907da39d20c2c2570dda0cc40b284390c0a30b40c283bf1be620546d18c9718a2301c7d38801016216ec2de826d0dde1a749af418584ae0cc40b2860514421a240c28c808d13095c51085e30dda0cc40b28d8907be200464b853d028a1a226c4c33102ca095c3028a21064e3206a3a874898a31bb421c81cf0c02414c6f98a81192e39c481d4a218dda20520c5c4090872073c192818b179a0d849948a20985b0cc40b283c91d752c76132880095a7409c89b425784ae37a2475cd891a0e15cc6ba48d58b664992458c25104aa39e2400c439261207da166c63f1919095e19881650c0a095c19283bf031631bc16687490c0645ec5cb82d3086d0b361df83250872073c20486ff25fe2f34994836120ee005c16681f684af0cc40b282570e5a180c3a18c5f22f643b440088d511621c9c628831f1a1d22c612b833102ca1cb462f90ed0c06200446a917b0e8610e4628831f1ac62d748e386a9235222c48dd94a9246e527a46ac439039e01248e2485b8dd61b9c38b8eaa84af0cc40b2860504ae130e99091990e91095e19881650c0a130c317831f0792095a317c30d0e91095e12b871b0e420cc40b2843909860c7c204862f1602216c0fb82c528e2193432f485ba93e301c8dd8c811037014c8d4462f8662059418f82e315a64eac58e80bd058a30b4233865f235200c40cd862f28b22354475881b10b530b618f86050a662f1c61642578662059421c84c304ae377c0fb4e759fd60b8212bc4c3063e102419881651d9e3b34a4f8c0704ae320406780551dbd32066378c8084af18142998bc71d3639d412b8d189dbf3b7c23284ca9dbf0cc40b28439081232341f6832922920b8489187289d9f1bac766949f042a433a766c33102ca0c7c58e8ddf858a468a261c60526420cc40b2860521361d220d1cddf1d9a068c2614ecd9c16095c67c49fb93f64c0a762c4070baa07626f3d13f1bce0b6a42bc5150a42215a75fd1551d7e1aec35f8f7c9d7f3e043628f7e990332049954ebd87da0ca45ef82d89d77102421c84569d572f7c5fa4c5185a644746284e7189a63e926f3c2d71fc220f433691949aaf0c3c132840f25dd1d8602a8760998f09ac7ed4bd78a422312569c4391ce2407c64b931b1f492b2e7e681de92d3188c30f871482cb05944944931800a248248cd0e5126111a6234885891a7175446b4689a7aa0d9214dc6890d3905960c885950536293404f88d311e2174448c842d02ca40f457e4919884e23c458a8795108e)) (q (ReplayFast.packedGroup 6 0xd6a204c9ff01fe2a2a12ec139173100760c5801d04ba200c1adc60720d62ad212ecf9b04b900760598a6b151e2adc5028323025e100c10183a9003a41aa143c28712cd0bae303906b0b1a25d2143c803101e3e6c3e8820107fe0a1c20f8445153a255a143c965166a256a12eca2b158508063558942817335bca0f9011017106460a681c682e3043406480a1021d055e0b88700816706440ab83310166027c00c93a523422a4a0c8c157066202cc0c8809f081216344e88331016606441ad8a4d050e055c2f6809f003205443769127281a080417589b908360ffc838825d0b521444349807909ca412c4e2440986b60cc40598a4d050e055c0c885ed013e182c40787d1152e26d21adc157066202cc0c8809f149a00643a18bc31b2639f2143c157066202cc04f899482af0064727801902ae2f0c9e54157866202cc00c819102ae143c143858d06b62f0c4c3435b866202cc0c88a4d00320f2c2f6856b1786109c26193ea850f143c1ad8157066202cc5268427032217b4143860b02ce05c44078b230811143e3a1835b82ae0d6c4c1833101660644526842700320f2c2f68ac709870b9c54b94910f8e04847cf8cb688131f4454b8a8c86b7055c19880b303220d6c261858d081200641929243130e00642048325248600641e580b3149a331458644c3949a109c00c83cb197e0a1a1adc331016606441ad858d00322f0c473435b866202cc0c885ed0c162934213828702e2055c00c88c912c5055e19880b3149a109c00c81910bda15ac261835b1646059c14381ed1f3e1f1c3a18157277e2d321adc4c306b619720abcbc302ad0d6e192833100320f2c05981910812490c1ad8baf14350d6e216832506b6200a261c331016629340c8801909862f0c28744c3884e130a2d4ca9716b63a8a2bac017232d02ce00c8bc30165159e4d689d916ae274a2a6c3ff205a231a287c58d1435130e143817113f102ce00c8e4f016511ae4018f9f17922a221f6ceb703cd0f1e2e88a1a864f2dbc507415793fe1634500412596de282a059ca1702ae0f1c9e585f10c16203c3e88327003202cc436928118f625aa059c3c7279617c4305880f0fa220143c288031f3e0c9c1559425281602141f688c7024a31ec45482fb01650fb62f8860b101e1f4463d801925022b1a1e3c157064e0f1c00c8afd0b1a2b1c20e8301105a2c021e3c32700324a04461435ba1ca2892193ca17130637c40abc15713950bee991804117cd0b060b88ae285533fdc11686690999096e7fb832704590896192927103a604f2107c04d2629082e2f88a3283a7074c4ae415782ae45ec00c83cb019a033c669415782ae19720eac35b0551068e7d3826b216905665538b571619055e21c8019078e3f74446874300320f1ca0384390812073c00c928116ee055c61283c7113e4f2c0d1815912be00649408b77160217b40dbc8a30b524acc4fc41a380324a0444f93cb16ee2c042f68bd70c1a20143c28e4a82b32c0437b842512de00042888bc70e361c5433984cf16f63b4a0abc4391fba0f1c13582c103ee05e4669401980320cc40b281a3061e1e2c00c833102ca068c0c4815902ae0614001846b123a1e6430688031f3e000c0db892e8347006419881650c0a43bc0d191290f1617043a48b97058e10da0d1c019175a17b40c481590346215c235860d10063e7c0dbc8e11792242a0d1c33102ca00648778bad0bda06240ac8f9111a6068c0db89011b8e214a0dbc85f0a7e235a0d1c8dd109a236c74e88ce83130064198816501be055c0c28bad0b2a1cb40c48bf10f81062619881650032037c0ab81851f2206220c2c72d087640c4207830f014e061492b8772831305641988165003243bc5d680490b2a065c0c482e303aa165454989ed100e203c3c087d1176a26a40db88748313056400c8049032e2eb42ca833102ca43bc0ab80df031201e40d181d582d638220d1ca9313da20143c289b9276a24e20c4c43b081e099492b82a5065a0a7c3b98c250d2e485475e820b06b208948da81a2830b103c132830f014e18bc6ab82a5065a159c00a415780320cc40b290ef0cb903be2e8892c8033056400c80ef01f7037c5a785ed08d62384477891312420ffc180841d0a2a41c2077c01902b22d3c07d85ed0662059421780df124203bc88040fb81be238207bc5211185023e26894a8803324a407b8019011e143c0a08b830dde407c20881cd27c203ec19881650c0a10cc19283bf0dfe4bfc0c2826b002a08845cb874881f703eca1f8a8d0d3a2a9a07bc33102ca0064377808f1706083c07d80f7151a2a9c4fc830107fe166c86540fb8be217449f28a1b0fd62a9a07bc22f287d03be1e48f9f1792242c19287431231023e4948019011e2c042ca92830dde0754077854517d22d7c5e08079178e183c40188091f3e1dec98c8ded13f2228c18180fa81df05ac2ca80ef0ba252cc290860f10063e7c9918743161903be0b58595066205942178411039a05644c489ed287e200c40387f10f0203bc19287430dfe2c3497f890923062f32077c59504b6228a047c01925061bbc198816502ae083ca508aa302d250fc3c685212979006649480ef011e00640c480f712d6262c344894481ef056400c84c30baa1b3c07b8acd15a21bb42ca943f151a2e5c59180531be606520c4c42b03120bec4b586891315) (ReplayFast.packedGroup 6 0x181c4078a1715462b1c3e88348845329340dec01d023e30bc62f8b010b1a17b42e881bd21da059c8bd8ffd0e862ee430388030fe224243798bf5059608a41738a1715462b1c201835a85cf02cc53e42299772181429886a1114e519c7988301110906f6692803d0c51047e57e8229003a2c1c08f81bd05ce2c0400e92bd25760f6c62085b3258a2ddc79d85ef21ae1bcc39a884710921f143e880b311862b1c868876b18e628fa173c8c305ce145c57642e78b1a17bc2e8860710063e6c5ab8aa30f3e05ec21a92bf078a16c449f8c411fe60f745638b73073906f608f8b07045200745708b010b1a17bc2e881bd1772181c40182cf9f362d5c55141bd82f60f1416781470379047e114801d0bce00f417392bd25764d9c1ed81e51d6e01440be811e85cf00745838229160200f41738b19158d0b9e2c6803d0bde1744059841f21a2230c83782ff05e6279208fd27d190500f69bc803d02e6472463c403d8872368c0fd813b007a16ec08f42df9d6e4a84028927c859f1e7c0bd925c845308a4509801d04520b3c6928aff08520eec57842cf8272291a114c01d027211ec692822916060a1e3448af2845300741438229154616342e88b070dee509a114c01d050e04e45168229003a04e451a840d086200f4527870102ce117c8b781471b9108a600e847b0452285409c89dd050e27cc09c809f07fa0eb450c4229803a11ec58082870272027c1148aa305ce0ff43468b0684530a1c09c8229013d0a1e09c879f1b3610d41e285b121be0f741958b9084530ff41808a4f0d1a28b209cc88926d2032c2d885bd02f205cc41f8213196a005200ec13904521a7409c80b3003a0a1c8bd401d960217b41148139003a3ff416789870a923a744fa42cfa85a220c45084190a9908a6114813922f602cc143cb77087a1c1c211841521ae0b3c7fe8534845304e400e8229050e2c042f68baf100a1e1499d874305bd0a1e09c874312ce08a614385d102722c042f6858d175e20143c282292676100495b80b31ffa279c1adc419205908a65808baf101e1f441ad8b35045204e21adcb01175e203c3e88287027202cc49e8ef708323ff44a842878272007405988bf175e20143c282870e86219a143c01d117e2ebc40787d1100a1e1409c80b310da4cec43e84e91ffa224209cc4dd16ee0a1c09c835b15fe102456044dd850e04e41ad818b0a92284a204d0af14250d6e09c801d11790a1e4bf8139803a17444c18287027217bc1ad933b0f0a20145d7860d16022ddc1b6c521114d0d6e09c835b01662ddc531435b8166225453d85ef0166163454f42df81662c044498ad913d104e609c828596ee2b2209cc0b3050a04e2143c9830ba2007414382df025e0ecc5f542df8166143c85789ea850f02cc09c84e30f0a1f247e18a1884eb107c39584010392200c402880f1f361e143e88b7103b61f7497b836d04e904e699d889b16a227c200ec01d050e04e4220869c827300741438c2f15f60b7c143801d1582317c04f8ffd06b604e4509940115d104e64ef8a2f027229021adc5ed18be027c20285d522f6030c8768c79185e1d8452391390a22146c56b8467098d0b7e4bf8287803a317c04f8c2f13064cec142c785100a2ebc580401d803a2bf2100c17d0baa2fac09081be827310641d38b66803b174400e809f13064cec20287850f9220145d7813904020b7c5bb85d90d1218fa100cbaf013e0a1c1004139803a260c204809f26761e143e484050ba20a1409c8287a576105c0be8447074a0712142c09f26761e144028baf0f9210142e881390403295c939401d8ba22b84065818b040200741ad84dd062216bc086933b0a224ac200ec20126d205cc0bc8ae103163ba406585d10166007416f85a9050a153c99d87850f922cd45504285975e0a1c402841f08320a122d4c5d111d20a1c57a8a75153204bca4c4287880217442c68baf20de2014171878527de041200ec18b0ba202cc0508281020e041428882e30c1a0074402940f0f0a107c20c933b14c1080605985a926d205cc0bc8ae11dd2032c2e880b3050e08044aa4287831602cc0508107020a144417182870c191aae05989548d3b1d0c560468d874e2042344ca550ece287a31fcb7715d517665bb8b0e8b5f2ddc2a7c0b314f513765bb818b0c7e2c1c483872b025e14dc2c681c90c0e200c40285af0f0a1fb42ec854f09ba2bb231fc0b3013e4da4774816709c61c0452f44e381662a1216fc2df15921a2447a80b30c7e2ae44fe8f3b0e562a242718a348d132b84561463f813e2b8453242df8c7e02cc531812f0e5614dc2c685ed03921a2455c89fd05be48aa344c607100a2ae44fe8785245518fe2c685ed01662afc5028a6b24561e1440285150c0d16a69b480cb062205e40b98105240a3002100c9810b1a265c4bd89790c0e200c4078f9b0fa2080454e896512da0e9c20c87748a1f02cc44a44c38a4221b2204c40906b6027c5bb84c307830f04272c17b0389130e58381c91602285c9188aa2881329341add36901960c440bc8173014204121a4c3a7136109763eb868c827304e412e92bf017a28d456484290691097609c809f146a097495e92bb017a105c56483498d4e1cdc42287af069109765648a350272072412e8841108a211c3c287af0f8a10242ec807906b602f41a4c34913f90d6e140810b0a22))) (q (q (ReplayFast.packedGroup 6 0x2f405b80c50be210740f78f9f10061f1c63d8124818b031420e84010be202f40f78f9f0f8e11243c987af0baa4ee452686c1057503162f880bd083a07bc3c787851f1204842ea8f9f0f8e42141d289992772031417285d50f0a4ed403c8f890242144405989eb26762cd4509916908de005416089f885cb10742f882cb817a19240f742c182ea34a2038c04100e202f42f8841d03de3e7c3e380b312823f0c4aa404180820b0417289fd003a1ac416542e592ce0b0602082c1016e14fc46142c1858201c2165c549114d0b064a0886921d61f243c287f2853717c42ea860b116602164018f9f264620143c285d51d8a509404281111f3e0bea13ac3c502fe070a135c7df1499097651f915315dd09262008248849b1c24036424995c615c4691412d883a203c3e88f1682473e7c7cd8b95264501060208ac6823f0ecc61e410b874e0b02020ca17016e260c17384010baa10742f88c7b06021f1c3e48c5929223e7c3c28511025a048c7c381ef03b601e408580dd05560102065c41b133502de00e89ca80e3007449c406d878a0e7c2198dc50029007608f8743023e10f430180cb003a02dca4a80b7023e10f4301872d019600740e780b300da45ec0be92350a72160c389901500a21b6406a80711a8d01b6065806d17722c04059841500da032c05b811f087a1cb40e786050a621a8418d82b11e5a45ec9b382490e76097479a817b0ae238a2124cb5d0bd102de08f801d016e052ca1c911b005e093205bc06d01962ee43028531016e0922126c565019f1c5c99e8bf4816f033c00e80cd201a01b408f80cb038e48cc9a886a1016e30a44384249a2f6047a036c11f0e860074065811f0c0610f41248ff900d9092688d803d1ffd07d6861900a80db07d408f806d0166105406590ed087a1cb40e792291fd907d608f806d206e07d2100c5e30ac6159429e846f0fc907d605984150196047c21e86030e5a007430290ed0bc6073c0bc8173245207d437f83f90b8609ac8068c7908de159438c864527121412036c0cb023e0074059860504022fd420a843d0e5a073c6e687d700da09243ff93671ffa0cba124c17b266d01b61fc88f700da4d7a100c11f17ea007499e80ff287107d62f185cd09a62eca08fc11f0b22007408f8b010c0205f48738eb103ea2c1c10082490a2e487c6d090af141509269e886f30e1e0b944b784251511080606588c283eb007408f8b010bc6073c300817d0a72160c873870b0e6213442bb411f803a181408f8b7f0e91047e08f80cb1772181429880b70bda260c0fa92b31b3e020450841f58196047c5dc86050a621a8405b9467110236aa08fc01d1b72047a0dbc5210baa1004772411f8cba0f044c1811f0bda032c0db41dd86060fba0d1c53b0fd2402a08fc36b01960074059865d079a4b4c08f81a309b60c648d287210499068e4c1811f013e032c32e8431003a0f342ea81a303f607042dd8121288a118c5e381f48347047c04f80cb0cba10c4664801d079a4b4c4c185d50ad605e463c81dd249e0f8c0d18463176e0484961851103eb0804a1541a3880a17542f181cf016618142998bc70432391410081a303ea01ac425882b1d410776065811f0631068e7d385bb225e5114090846d03ba01e40d142018baa17b4958411f803a19741e692d308620dac059813902f205cc63c8c9704d6331c7d380790b7616fc100811f08a627ea100c431003a260c2ea836b0bda032c0e780b3225e51140908463178e080492783fb25620772100c45307f252fc93f41a3a6be0a6c7ed41399b4604fc0e0411f8872073c0b98c79192e1b540d140ff829e11bc2b240cb819645ec0618c5f003a384405990ed02e610f430192031ffa45ec39681cf0e864e6c20a825d2465032e11480cb13e603fc0658139040208a4124811f15361d9c518411f8452047c54442498452092454d4201803a08a470889628273032c1148aae819703fc09c8b0701960d6c13a85ef05960e9c59a82010f9e1f141934275803a38444a040cb81fe04e458385ef05960c8c00e84030656072406582750f860a1452a42759bd6047c56140cb8baa072421285ef074e08043aa8dd116ce09d403c8a430c1a032c670432b82720074708834902722c1c165801d1c220e9c195837d13621d7c3e3432b9c220caa1bece11050a2532195cdeb13010b2e04f8deb0a9d0a1629c89728273285c00e8e1102721084155809f06462c1c5ab88410e564dcc0e48982827304e4526828506462d5c42187b90dee10949b4816707520df2142cb5710921f4421280b3013e047c4f5943b14c508a61e284e48273296c07f8a190272261408f8ac904922bba08fc311154903fe00e80b301fe178c3cf92bf1b3605ec2de80c31b4a34a45bc8015201a4d9207fc01d0452047c04f8d2505960cac14285ef173221041a481c906b603fc5558b7715190d6e50f8b7714050d264b58b7713150a161428b02865702cc8688dc105ea2c1c2f7914c8597007408f8229013e34945838aa316ae21044c181c901fe285a114c11f149906f61fe868c823f22249b4862f0b7605e40b98bb2803b2bf40de811f1ffa30bc3a18b01003a16342f685d10166293456390d105e64734837401d9186047c6178b01003a047c8768173087a180c901883f0e8606f404f8ffd0bda163411482cb0a220c5c08742cb8ba2) (ReplayFast.packedGroup 6 0x1f447c4844702420e940e342eb81b23a7c273906d0b263a62173c805101e1e143e8933b166a2a9a15bc401101e1f44939428980f2144408742838a22145408780a7138108263538a3483eb31e423f41a387fa0bb493b4125824a01944c1831316660f3463383e704110496563898300ca028c5c285cf1f222ccc0d18a7d07fa2bb428a93b928b602f409241a3930601943b189ca806f053c23780ff006e07d40d1828e844b0ef41124273a3f22b3a104c313041104ce007813284af2e0c12b4267881a273a109c017051101fe20e807e839310344d7401d84e600720c4c19f031105961988164823b047436d41778136099a06fc19f01bd04fe27b87da808f174402341338026084a05bc52708f902863f7809e810b43a4a154065803a285a020c4c728e2133a00ec2eb050602dc00e85f10a92230a00ec0b7050601041e68065003a17c40e381c5039204fc215808518922be2042c52508c6142426380550141007656e80b70be204cc28e80410e8602dc09985d50be205dc5e3860d100a1e144018f9b008201945bf801d1c9620cc0424283808201945bf8982826705dc0208065016604cc1418b7f0c0a130c101933e850701040328b7f0d5505de17580b7050605dc02083cd15ce10ac0e44177850602dc02080dd0be20194059813302ee101c2ea851b073218345fd8d95100905de2ea85f10a3618340bb8a84850701040328b7f12e201940598133008201945bf80b7016625641e681cb05fa146c33c898f056e1f4c64c86a71316253c2c9831105050b667d68014850f20f416c428384060bf476441f18a2e4ac2032ca1700ca2bf2041c69501060a0a032c28700ca0b9c4618041079a1034059852103e22c049b582fb0a4202cc9cb82030c0a4dea0f8c58d1cee07c419b83350aa10bee9bc8ff501324be2143c28705f617c42a4898283e307c472342fb80ca230a143c28705d71d0c0204287803a019443c893913b217bc2a441f1a42e071a0abce8d038d019600e804100ca1d0c0ab83cd2506103494782eb03e22bfa0abc06500820f340e3814702764a0c350840d251e1d0c05982fb064e072c2f8832b0856055c97c8c9901223fcc2d985b10ea6375420182870f860eec1918a9a850f291434a8ec282af055c03280412506163420683cd251e0a1c195c0410e862c1a193c04100ca4a0c3a1840d079a4a3c00e82ea85f701041e681c502ce00740598a4d05d6522453f41f188562bc41dd8a52839317c40e381c50242059c8478ec480cb01940e48041079a1d0c4bf81c7038a04840b38ec50f063e7c9918b0c82ef333c0424065839207c4173804101660f343a18c99038e07140b3817702c600c4193806505f50c9e0e5898f056f258c10182fd056e0ea41888ec685f717c4847933a8393007402081f10e860b9c64c83cd038e02cc0ac817702c600c44ec81c9062226b4129947e83e307c4173840302ae010400e80b327963ad42f883cd05f6071c0e2812102ce05d40b1802b03b21e0c3c28f9f100a07ac30680bd19c107c600e938f02af01043a18156809f013c154415782ae01041e681f125060cac0598dd5268e23cc19386a104063b6c76883a9065f323c54d43278d422cc47a68edb04663c12175c9c513b217bc17541f182ae32640f842b792c60f644a741f1864e055c02083cd016607c418888f304064f1c9098e4683e30c9c02083cd0166080c3f0941d1c8d07260f889ad03920f644ce41f192660adc49a4159879a07120abc1570d2a01040ac81f109b21a840598dd51b1d07c60208743016600740ab89a502b2010419581f114990cae206829b879a4a3a0f8c42707762a120acc0b302ae007414d815903e2260a0acc1590bda274a0acc9390ba613641aa815913a10bae26c89d906aa2e744ce429b934a25640f8c5f10ba62e220acd4432455055e0ab804125062bb20abc041016602dc19581570e8617c49e580dd02b2182c4028785053641ea0acc3cd279625f44c7898702b2071c29281c502ea36740b18395006600c418884c716d20dc20acc42b085a17c44bb851b16d60bac4a7880306224a3c7cf8f9b07ba0f7c0f88ee3017a1a94917415780821d0c2f893cb02ae182c40188051f361e1499d81591611055e4c58963131e055c4c3432b80821d0c193c0b701ba02cc4ac829b15090bee1e681c727420714089819c856f1a9c15b4041958e010450b42bb8bde0aea085c10b1131010602085d307fe278405b404180822bb2172cbaf15d10b2e1e28c7c84a7080c4d24041958e010450b420d86164dda020c0b707fe010410690eb0f8e3e7c32e8f8702ce0b2c9b18b011792052c1298aa2859717c420e94a12059083610688c28217042c45142bb883e313a13fc4fb0ac10836563804110620fec0528b2f016e17c420e827f078e083405e81ef0c6e3e7c28887c708920b8c087427f90620fec0528b2f083a17c4a5082cb041b041c2889071024b0b8c08240f38e4e3922062c20d133501fe2158427147501060208ac680e3174c4a44041808202f403f85f1083a07bc7cf87c718f601c403f85f1008202f420e81ef1f3e1f1c842853f018a02cc1d9887c80ff00744c980c500e2175400e807f0f921e14953887680ff00740628071008202f40598fc308021754439807f254e3bdc17f918501e61e241ea87ab049609fa062c0710082)) (q (ReplayFast.packedGroup 6 0x16420d809f0be2031c067812d1b7e0bcca4280bf00e20f4c3c98f9f0f5e1f1c15a821b172e05cc7c8832682e70c1454d412d8076293402c80c7019e05cc7c8942d175a106c09682f5285a17c420d88af178e37bca48858d02422f6c4634173819e2eb45268059279e106c60b812d8be218344018f9f179207b436688a2819f016401d8a4d112a14fc03889591f2229da063c5f1016601944728e3310a1016601d874300b200840b28a6280b300ec3a18059031229a202cc7430076027c06380cf00b226d2067c33712250166526949306b500ee01d812d259a1e143e489c70e2100ee49480590e2205cc0968ffd0baa1d0c00e8065175a17b4301803b01ee1834402880f0f0a1f4499d942b166a04844518aa7019e0caa0b9c12d0baa01943a1801d07fa2eb42f680f72272223c47d84191ffa28c2096c03b1305033e067820101fe05e40b98c970b3103ee43c8277133903863a5828280b304943a1803b0e22016403280e10bda2eb2070c9cb01c214fc4c140e1a85a04b202cc33511ad00ee01d80370e22038402c8c0306fa0d0a02cc71101c20ed401d803700420cc407d90ed185642e40198059160230ac87681130c0610f4901917b1f2222242f380a50e0e108c6e6895316da143202cc03718560484876811302ce180c21e92031f222224010856b0b2a06640da80590f02373440394550a222c4207dc71101c20ed41fe94a1139617c420e822f189d0386092803b81c2180c38881cd0e5a230c07d80df076a0934471803a849b08bc76a403b96021c1c81d842310d6134426991170cda00ea07dc0e106aa24a2077d01300c903863a1871101de038407d8065039a1cb412688e110f20ed476a85950b3e2c044df85ff0e0e40ec98b886b295d093638885f112520ff41da8c5b15c6420c58040fb80ca03ea070c0ef0826012458085ed1f22037c5b1871107fa0e249d288e110f20bb4816826b133a038404b824c871350d409640ef81de012438889cb00ca17c450b8c7b0f9e1f144948e1d15f903be0778b00825b03dc09640ef8e220e2403293e101de238446c887881df01942f683fd18b6107442780ef20dd0e265808f910e222ee42f693ad139604b6096860c8217042c43c437d8e0e17fc0e6872d0a7240ec2c084d109a621ac01d900f0cda4f24619435b8e86229a1aac43d0c060cc4396806524c22b921a7cf9100c90d262c484d30691000e001804900c9038620e80e086934c5c2319387201d032e20e80ca8687272c62d8b00866f3c1c9f2949720b10cd6489885f0a7e2382063c065018d0c86132830d08162d2c92b83208657258c8818a9a864f230c4c185d52926272a17ed283006d0bee812943885cf4c247db429b9db215c467d8e190486384a144d0cd242e079a141cb7d111d09ae2f293948427433490b81e083bf104c0e682930426085c0ef862328c107d636f840304060edc1a141d78916483402881f6831731e40fc4185891605d60288104825f05d48b54125804224a2084c021121d031e05988fc81430ff48a9408d8042237a02cc603086d00de6f4802180ca0074189840b079a115c20b924f0e8604942ea820b004230040e2812102ce07b43c78f9f0f0a200c0eb82890c190086032801d06261d0c205829b249e0f3422b8417024a175406282830f2e276200ecac7006e0494032865d014213640538021030a007428880590f1e1e147c481210a2236cc9a0812e80b30c3c20e85f1254607ba00ec5f1024a175400e80c6804300dc05084d9083a049420085f10baa007406e810905c6524422487c70f923e7c3c28f8703de4ed4010806900b20232084c01d024a00dc05084d900ca062c28880a7083a10042f88109017a07bc7cf87c703ea11220c5c5f10baa031e9dc8c590c1a200c4028f9f0f0a3e1c9da8f89004201a4622805980b21dc2050c06503160c3c13585110142031a135c5f1024a17543068803100a203c7cf87850fa23e1c7c4908502ce04841d281c2831704940c582e3120e31620c5c18b0a22028420e8125102607d617a8a4c831709ac092412f94fa04bc57e40c7883a049418388128143107409284010be217541d293b3254a374201bc9cb158e0b9c0c5806501420cc40e780a7061e19748bd90ed185e10f47fe8cc11aca030c06381f5006e42ac0928065061e0b8c9f98c4320a2106ca48812f0a362b5a0c5c18b158d0bae3538ac883170b9c4e58065061e0bac0c5917b21da30bc6b280c3018e07d43b092c3099a00cc39381c6831708a4032812508020c3c17185d51b82524409089470316503c28a825c85d701940508125061e0b8c2ea86050a560e2417e82eb185e3ff417d841b281e52442f6812f15f50bae032830f05c6049411482eb1b825244090894685fb0194187819f0a8a0a141148e9905d645ec6608c050186031c72b939b1a323a3c38e803f094a1d5c00042e785ce01943f789ca85cf197417389ca85db0d5489c42e780ca45ec8768c2f087a3ff466080bd0186031c3b0817318f249bc563810f0a2201940508331039e04941768037072a0b9ca10860e85f7175417382fa85db04942888065014210142ea819f0c0a14ac24982ed05ea44e420d94911cd239447328d110bda04bc01f8757069e2a82176c1250baa0bb417dc60d0bda2922176c125080a0bb420c8a3085db0494402880f0f0a) (q (ReplayFast.packedGroup 6 0x32540324005804e00140c48a7c804f009c22081d2804f011c00281d3013e1654580805905fa2eb42cf80271396037c4008aa3142e2b743c783ab0646100c3d9808c804f011c00280df03a6027c2ca8b0100b20bf45d6859f010a1034038818900060f0c98f8027132a094c1db805d1a4d009e0138a1715ba1ec498b930d024207d204fc0850a42183c403878103a6001406f85e722e204840dc40279f363e7c2f38be726464a445ac80bd02ce1a94379931b067e403c01383ec808f021403880050a4217bc0238afc811b4c5c9b8930c810b074c17e88c280e302141178521003a001406f8071155e02344ec80591f223fd45808a2500f20f42046c323000a0eac06e801d01be179c98c82af0f1e3e7c58687b3100637843078ae70b2a118c5d68b0125922894986812108060d02038c40d01ba007400280df0bce06241e18071175a289414483b700ba080c69340718006001400e80df0b2a183c4038781011a2c3403889d902d64b8a046c0050bda011a042c249025901c620691b2800b24a4042809f01420d3c046800300ca49840108005274a107c290896f0dee26b2002c00500060194132841300e207340674005811a00842f6800300ca49849d28004819f05241de9197002e1fd2046c34f0006019493080ef0a42023406740ef8ba6270c5bf89b2819f00842f6800300ca498400e860d10063e6c5d289ba811b000c0329261011a26d2050c01d013e000c03292611399027e1a78085019e008405091ab013e174c54d40cf810a033c04f80a100ca000c21585d30042073429080ef041a44a453b40ef8f8e1f3c09193a6819f000c032808d010a3c1c04f40a1813e174c067409f813e0194001801d0c0a14845368748813f008404f8dc7003a2aba04fc09f0006019420981cd003a028454281490f820ef42ba40a1883a00842f6948e813f0194001801d013e0234564409f804201940018ba5003a2afc547851718d102361868cbc810b049442c800300ca498443c8021025a46ac00181cd00ca2e9404288992252228a042c00300ca498401088a907fa17b4198812d010a042c032841304d6025c0a585e5058209d41d04085804252cc1fe88c70b1a0ecc15d402180ca00845d6400380062932002c41f291d000e0cc8005011a007406c808503a6000c06f819903922c042ca80a0800b000c0cc8085013e001410e898281431a9c7544005810a074c00e80d90006037c0e49283117e222c2ca8ea8800706640028003011b28344c14005925200840cc8003285a03dc667400380060d3c4944003800a000c0cc8931010a0164580819916fe1bd40504003833217bc042809f0662000c1a781088007001449480dd00062c040cc8085013e03bc050880f0fa2079c04640a18ed60b92046cabb03e501665bb8266800b016417e8005069e217a002c05905fa001202cc125033217bc042809f011a06642f78085013e028402c408d869e02844294085949a02140da802102ca268c126808d040210a4042801d018a3b8c4208279126d093604281b5004205944d1808d040217bc04281b5003a093417e89b4849b0ff41da80c521f10876966905d0f0502360da8085011908061008085810a2932084c2b5121d02160da8109033217c40108165043a02145cc87f714f9021612685d50042059401b89251a6223f4667851b108224543c28084849b175401088f11251087601081650baa0874126828314f1093696687831f364a5210ecd3111fa248c3b2933a8213260c13b824d0be206d40108165006e042417d8305043a0bb40508a6f1a62167c28d9430843b028453d410985fa00dc084832706560bb4353821d15624a442cf943086570bf4561432782120c160b5948884ef09340da85f10042059413b82fb060a00840b28d31108e1f146eb43058be2028217dc5f100420ad605088fc84ef0bf413b81088507166c459427795821a9c2e8859b18d9042617e8108849b06d417e802102ca00741268283045e09dc53f81b5006e007441387cf0f8a0ad4176834515bd0bb6052852506910ad600e8b02850706d40108165003a092413b8a7f0be2007441387cf0f8a387457f427780420074495424d803a092453f8021003a316c495424985fa08be00e8ac8844b092473b41b5836a272a100c01d13b1079e1fe8c7283a7007432e41b5949a230c6108199803a2c1a0b9c01d130904b600e88c4819f007457c4005911e007446680051175016600e88ab114a0014443403b882605bc7eb401d80b200ec0598019025a00ec0598743003200745d685ed0332033c0b981b50a424ff430693f918ea4f2a0dad42d01ee18320b9cbb91219033e02c803b0032033c39680b3087640c40638743003a05ca0ccc05900760064067872d016610ec81880c70e8600745d685ed04ca103c0e68f91029230945dc915d17be05cc30685cf275a079c8938293264d05ce40787d102e60c145514173901e1f4478c88a2819f016401d80b30032033c096c3cb10b60bea067c72d00b200ec059843b206200640638743003a2eb42f68337025a033c4da412d86da1832067c01d08d62eb2063c40f077a074c1128325232e49c45f64071934a498439f405980b200840b2803b807629f202cc03b013e01c40c489a30e8600ec0388189149a01642f880cf21a636fc44c40718076027c4e5803b149a) (ReplayFast.packedGroup 6 0x14ba024c01916021d7406b80191602491c209812b27224aac8e0844d009204d400c8b011f2214bc18e90d925aa00da01dc2650826006458081cd0876321484690a320521aa461882d300760cb45b0869b0bce0cf2024c14702760bba00cc00300324a7c582401994fa011c3a38018807b17840a5827f2235007603e89bc8033011c00c8f91003a00f4024874101662b1c04f80851545006602380190e4e178400e807b174e0c7c05f821300921d0404680a0817f00742b585fd08724ffc0fd80cf14e22b4c0dd84cb005e20da03dc04700921d0400e8a7300f60236563836f011a0b3c3e3407b808e007453980490e822b24466830b00f502ce56888cd144a0bfc03d4019808e00640248ac7063e016400e81c7038a051c09d80bf083e15ac059819d0d4a083a02cc059008d033e2fe9180817f325c9ff40b38be61cdc42487d1011b083404f407b955e09c44ec4019808e404c03d91cf1f1e2cdc00e8a7300921d040e2805300aa006405982e3052602340de8a95154e163c1b840b386de01540b391cf041e1a9404685f30e6e210c42487b90fa2202c10688a28033011c00e8a7300921d045648a8d003226e204fc8a3088621e2046c8b515cd01ee02387410092491c59b81c500aa00742098c1f011a0b8c03d8ac6811b0994150936f041d012600e8047016617cc046911b078a052c0e0816703c60fec02485e120262e9c219923b063e4c9c352809f083e1cdc42487d121ee21bca28409fa1ee26d2046c047078a48ec2f0801d0ad607340468f9126f2027c18f80bf211a071c0e2817f237e40a49358a8101bd02fe1e28741019603bc06783df241d027e023808d26f23e441e285e110ba148c05f85bd0432026418f809f1852047c442409f863e30a4453408d808e0f1491d87410bc20074046852f013e1a845d38213063e03bc9c690b7185203dea33882e81df0f1421982d705ba3f8441e92250de21ca41cb81c4813f027c023408d816617cc02383c5003a48ec3a085e1011a2e9c0778837241e051c09d83fb05b20c7c03b80bd11862b1c7d189ca81eb1c1436e4077886601dc16b82dd0d16453a077c0470bc200741e2808d174e02cc2f9843324761d042b581cd016a4c94851831f264e0b5c6f386a51fc247d441e90910a861cc42e68613118603bc20f873710921f4410640ef81de071c0a38479098a19dc4dc8a0306061b2a077ca030d2a2af206fc613255a450436b852d0a85033e75b813b038d032e2198221222a49c205fd37910ba0b642dd813b025d02ce023809f0bc21d0410980a1863e0e64512409f878a02367d68b36810b0c2c0de401d808e4a7c00e8a7c80e343140fd806587b6310200ec01d06620194042923b17021d040388a311472296c15881bc810b000c525806580ca0074023923b17021d0456382f300f72c1c0de8aa280e345845c085fd08262cdc7c79013248e025c038801102f2062c9e68051038a1c9c18e833a80e33e442974065911e019401b801d24761d0445182f5037a2332032c01d006e2e044544049829620dc1e282c11f960702023c00316090076526801d0196011c2f986a700921cda023c01d07fa011c02cc741160d012642487d10345011e00188cb13ae17d46df401d958e1d1c00180471f2200742f988cb13ae296451180bf03b9011e563874700062b1c5bf801d0be61cac57b88cb13ae296458585d70d4e0bdc28c81cb085602fc29b9291186a3f9c42088450f4e1dec3d784df01ea090c15c403780062302013cac90e8200860018ac4803b000c5638b050e8a2c1a00cc3a9106900161ed81fa80070014059801900061ff40e9400594fa023400280270baa04942ca859b259a1e144028afd033217bc3068db3259a1e143e4819929621e0c01b80030a4a118c580930d158e10bc1888deb003a1ba4372919526aa272a00ec483285d00160138005033202342f788c3003a2eb42ea802113924b32010c54911dd007646185950baa17bc0018549036e148447789130c1a0c3420588031f362d5c91e890a800b019400283cd01410016013808d000a019402488c3036e175401085ed00064fac290860d10063e6c0918b571372011c5464005800a023420285d5004e00842c9858d0bda000c0328265003a2c3457388cd08c614843068803100a3e7c3c292c7285601e409090bd259e171c0e9842f079a0c34205924f07f2027c08e4005811a10142ea80210bda001400e8af9119a07c403d4047878a0212013c027008e009c001801d00e2175402c92cd0f0a201430585eb1112082a02cc125004d011e2f7808d0baa182c4028785259a0492013c027008e06642f7808d0baa182c4028785259a17bc2ea860b10063e6c42f890b256e2d5c5d688ee808f000c00e806500420124132808d1636200c7cd8047019e10bc02c40cf8042023458d88031f36011c5ab8a8d083e0ada023c08d00422c6c4018f9b1f3e01940248003003a033c186840b155e2f2402340cf811a008458d880f0fa200745688b35155d009e0e98027011a06642ea85ef0c1620143c292cd0786000c42f92b71fbe23ba050cfdf0005009e01381d2813f000c5a5830d081609941968433053e495c147930f017a001400e89d9119a01ec0f5832102ce1c32046c005130502160bd9269027101c6002817280b3102c1869355008f493c2b340278006))))) (q (q (q (ReplayFast.packedGroup 6 0x78e019819a83bb192c320864703a61d0439489692596333486280fd81fa06420e9c64f006a42b485341bd8c9a3d445a98f46836f26dc86488f883430034494419187b6441a097d1f706ce191c09740bf817e04dc67c818983663822020cceb008206840d78e088083346c0d28cf8801b074c20781e3008e0624294830f001a177c0538e3f0502436414a81bd07960714895832506c21c84769400d83c6011c00685cf03ba074c9288741079607140b38b071306272c2fb81b6801b074c0f18189008e14a4006830f21b20f2c0c881c503e6041c020912b1ace11e20f9c04703a606242948313079607140e38113061e185c1b985c124aa103c0f181c905160a646ad926f0d2210fc02a8c2506c5074e0f18047031214a4928830f06261d040e990d9158e29342e789cb03e6210442387850f2a260c20081d883e74a5458341d38626011c92881d283c7011c0c48529039249441899331194216cc0f1897303a5078e1e581c703220714089813d1b9249bc3ac41bd96d250a42664189808e0c3c0068189037a2b740f181f315fa19e422d820120ae206474442019d5e34747528cbb096211c474241f383e61d040fac6a7160d07ce1878a4c83d32bbc3538a3e83c70c3c0068189037a2bb20eec313158d06f629380a71c7e06f40838be324cd076620e93b503b201e409081e9020d028610482eb14750036006814b02a202840ee41df9b924312050c00d014206ec02385f90a721ed2050c047038a0c4c0ef85270a522b1c187800d02a2052c023816703121d044e58b07291217dc4a780a11451077e0068151008e052c18990db03a500360f3800d038e011c0f1948080830104083400d83ce077c0068009008e071c0df8189078a06740f8c723287907ae1f9826883cf177402341df808e071c0ef81e38b76422a0efd27526ae4f7c29c8fd103bb0c4c0e9c09f158d07262da91648383470486c41bd8bbe4ccc93a41b98e82011a0dbc401083a2b8c0f683a50f1e36540e341b5a53e24a20d1c5390a820582091c2f5024506667b886c51ed906260238add031205cc3a0922701b22ca499881a3033206d424581b703fa06e4081920f01060f2c9f48c1b209e06f40e081c90d4e41b42c78afe83933d5c2528d7283833bf47b082b31b9d06f60de81c10936361c6a082b319cd07066ba8f47047e3bfa0dec4b1092e35ec69e82b319c906e60da81b710762ca40d1916101060f2c9f48107004a31743909408836f4cc4061810122c204a404141b5a57a281c08085b3214d06660c48b29034605cc17a933115ba06648199057036306c4a268d5283632a4425884a51e39068e70882852806020a0cccadd031205cc17a817916524cc491d92271506089c81c93c283174dd40c58f2709763ca20c5c4a5094e3cda0c4c747158d05ee99885fd0bc21efc0a38dc9236105e633c8adc82e7489c52641719a7608b20b2c61f0c310566512869515f1052665189c4827323b45a18b27047a2caa09acb81008d04c604f83ce825f00cc23c412d8ad217a436086c91f0504ae760823b1a5d0496752856f1d25034668880dd1ca2343c11a8e4126920af40688cd08007000c2d141238006278a08fc0030b4904760018a668217000c4934109867206c447f40ef819a4c2a01ec5e11f7600f2076c5f910b903a62fe883b0b56475a072c3b90762227206fc40122864a4a065c3db235902fe73b8d131c0207140d48928816717845d1409f80062c14041c741003b2c1c00e8b0101060c0453e81bd139608a4551408398f646ac3e38f9f1f36048c9918b5902ce15cc3798e91154644fc8a2401d803a2c0203bd20d220a122a00ecb071306007453e841f0452489c6578fc70f6d00764e580b30be646ac00e89eb0766027c1e289f2803b177c29386170b7a029c0418d971f9202fc132830f02e20a7c1ca8185001a00441ed92671f3a01dc1168669003902fe2009153149902ce4e585f314fa2bb4200915301ba0ecc04340a18802454c06e83b3010e097203bc30f078a10cc1608f9d00ee0884005939a813f17cc1124077861e09943ec80cb24de01dc00a40838bbe32ca032c01916024af40be92bb15c24d9c1ed82df241d00f601e8ac68087006458092bd00ca4aea01ec0191602011c2f08049007a4af40be92bb15c24d9c1ed920f05be310201ec0191602011c2f090d9010600f402189ca807b14e401e40438092285c023874100322c042fc808310ba245c02490d121d61f1c7cf82ff14fa2bf45518b0704224c8c5f3825f04c2010c09840838092272c50b841d05fe4bdc3e487a915da020c53e40259ada009404f8aad095a3d7204fc4b927e902366a58f1301da369a042c00315b501ee07280e901e2338a024c019160200ec5d29347079a4dac8f48413039a021422881df00f62a040248ff30b6616c4046818102b1023684e88ad07f20a9c2c086d5213e1ca203dc019160200ec5d283cd26d647a45bb807b2725021601d801916020f348f4841318ce0f9c0428049812e0122042d24d235d01ee06b812a807700645808f91248e01ec00c8b010f4600ec3a44049a722071201dc01916020124042926104ca491c20985ff0876321429a88970b0a04d49c8803b0255021692384130e1e060c03691c1012e0792024c0191602012438392471f221d2403dc5e121b22cdc00780112726) (ReplayFast.packedGroup 6 0x406c12d432986521b9c166439d96020c1468d4249836e4324124439999ae095c66c4397862634521c4cd1705e6345200cc019160101be0378388872b0d640b1438d81ba0c2c193438989de135a1bec37d1aa20c04792437d85f60c346a743738e761bea1b6c5f92075047e2a38b871fde047a19cce8506723a921b3d15702190d8ea0f810686b750f4391828886ab0c14475434f9a2639dc0d48e0086972dec8bb84811ff509c62198270869322e49614345986e4a4a121c24319f10d0e8d49223219d0d062198bfe867f1c74a3c433d881e2eaa19dd47916010c3e19d830f06263a6219dce8304ae3a0219cc2df1d350cde35e83359d4a15c470543318bba4d5a152c40f05490cb67908f2905e63cda195cf1f05fe3c72193c30905e2221a092c1251c150c867a78f4505e63d2218ec49308c1047e249811e862f12cc56e4313895e2b72030c06115b9016e02d8adc8623147c56e430f89562b72186c4b715b90c162cb8adc8607129c56e4301894a2b7217fc4a315b90bf62508adc85f7127456e42f989362b7217bc49915b90bce24b8adc85df125456e42ed89762b72175c4b915b9095e25a8adc82ab004412b40e982aa03a20bdc13b02f509de3338276807b037401e417382e6011a172c009215506c6a198024831719046bf40fb95ba06c482b818a81c3038407d42df89522b72091c2f90245078e3758990834b06940f142d9a1ce14e427542cf862e003418e42c18b3a2b7215dc52903ba0e4486a814708f2336a15cc703294d0ade3218c86856b1abc2b7856d1c590abe71386af0ae23caa14cc5df054651ac285421d8d1e17320c9c11303261c3c85d405f80be2b72096c12d0bd20a6410e42a7a15a436214fc5790afa140214cc5e90d7a1b0c7a140eb8cea015c2fc849080f701ec731408d811a03ac66a428f891648340e2815c8513071c0cd8928822f045c08d828484c305741304285837e0982141c5c70b8615dc2bc83a284ff13d426b8073020906ae30e81b3034e38aa0d2c1ab03661e720adc34b02b606940d78d04818b03140b5906c82af055c087415b9bee37640d48cf2804b00940ad41ab9afa06ac6824279802e40e48f884ed207509de260905481e3014c1cd40b19f4e07ec64980b1237e2efa058cc07293e02c2075c0f101d636a213acfcf0545018e0318adc80fb133403e8adc84e7306c56e4271a062031a106cdb1041a37fa135d17f079e344a134c31d14e60c7a133cd490ae233f2130c041125109261d88a5c823b0ee41db811c8077494494f803a810b092487a838b00a644ec154807d010a17e40ee801e84bf11d4a34847284bb17e402342578026104412b80b51595092689f824921ea133456e4253887649ea126d227008d092687a807c845714a4115407580ea0fe211ecf110ade3892117d027091908ae0f981570219089e6048c0d04762c92112c2032705087679f86b91e8108663a3804684232e3476b80332879083e68481a519ed08362f0891f1895082e105820d1c2a06a4693420d835606cc67d420b9c2e3b440d38d2c8403080471b8f47034e35d2100c2011c5e06a46ae4201835606cc68141f38a52043a0f8c6b3010d078e7188d5f03523d2a084cd330dbe04841b28d2d1a4e152c08441d383a633a46e182351b79074e0e98cdf046e33720e9c24f1b750686345850a822b3914a0893851a7d00360238741001a045458386a702e5003608a81a1061e0c4c1718741014203141dc844b0f8e3e7ca0c906d0bf2003429481dd16ea2c1a006c30f034204543a0831301420ee400684e700c6344c68a8d1b0e4e12bc68e41158e820c3c06c81a103e20c3c06c800d022a3a2474f8d21095a1c9c0adc4cf15b9045606c8e891a4214a4754809389622b72006c1a124a2003418783130126056c0e98121006607cc30b92751f6a42b43f3873923ee424c0ae815f0c3e32ec3208115081e0d8411587410402078c7264201874a077405080c50e3a1ed4248906d0c9a1e420f9c1d30066056c04981a124a20034187831305c616fc2e085fb0bf20dcc0f983a5102e080410480c520da01fc58a8f9f0f8e112c05042099d5234840d48e0e840300340cb919d070e44920f9c30f06e617e42fd81d302b6024c0d0925103e607c4062906d02d633e470481b31c0107ce019800d032e1ce48ce90c70aba041c207832505260d820f8cea91cf606cc69041eb9c1e3aa40d58e7a83c73abc11b8e5e83bb16cc8dc41d382b6024c0d0800d061e0c4c020819b03a6103c39187410c621c741df90d90bf210fc2d985b9182216041b380552031074e0cd80411f92030c1e7415b8a4e14a481c81030342494400681d3008200cc3a8921b0aaa11d42ee86210c262a040f582a707c2103c2e6815b0026135a0e9c5270a52024c0d0800d061e074c23a86410c3e40e46588d0c83a740e40198a1d03360e340f890571a19024e00681cf0bfa024c08181010a4e14a441d81f903fa40e41f38191086a09cc76585dd293e03f629c9134812717f4928800d03a63ed430b809300661ce441490c501fa07ea049c0930e461c9c18785fd03a6077420786d306ce0f940fd92871a1907762fe809303a6003418983cf086a07ec061c38b290d024e59481d30bfa06847da81e30c8e077404980c3032220ea0f1c1e308f107760d081dd03c61dfa0eec1a103ba)) (q (ReplayFast.packedGroup 6 0x3a1c42a8e9481931c6c16c408983b6286c0448af0812b32941758caa810717845cf4067803a03c402380c90a520254041806707860864006813b0d4205ac2b58bf9020e342c5e781b3035e38d46ed835306a20d1c1678e1b205e08d47104107833e2874318810700aa33bc85d811b024200948c9836506f647da090c4bf2585041e0cf8197064a18c450e84c700fa19048dd8479059e1bb421983652176014c38d839a81e3011c0648529001a020c04a81b9003a019c0b5856b033e0f0c0788133143a18c409084c700fa19048dd84790dda0d948ce8106824315ac1e1808300ce00740b581b9012a011c0648529024204ca09dc0950372019c00e800d076e0564a0c8a171f3e1f1c4d34133801a1a8471c813b1c7503c600e83c301e23824090c19f0c62040e02a90bb033503c60238529003a067c1e1800d098e01f4320802f23761c84393847906ca2e0c0a28e09283e0652064c083003a019c0b5856b033e0f0c1828133020601f409481970c620c940648c5d03361c8438d90bb281203c2064c083008e20e42b583c301060074033816b037202541828133020604a4318800d0d420484064813b82b21ae487b40c981923612090c00d0d4200746be8f4b1eea06b40a541038ad60074033816b01060254182800d0d420f0c023810310723824318819b0242052c7534133a41a3822094ce371c720bf4683410182ba0154020409581060dfc033801d001a0b8c1db9419277e0252041c2e3003a019c023800d0432020a064c2fd1ecd02567cf87c727ad020e56390d12832304c7cf83b50f8e27bc3a089a71509019e1e189ca803b24a4023801d0a4e00340e48067010602541a583cb038a071c40d813c8107086416780470a4e041c31780c90251019e023801d0bbe149c86c821901060b9416780671856029409d87d90501019e02385df0a4e436403340b78e4e0712041c0470bbe149c86c80b700cd00764948083029a007204fd23922c648347ec4067813e0eda00ec067008e1d0464c801d076d019e02383c30432003417185e10596040433b85db241e20dc0ce83dd07b60fec1ef8147078a0b3c350927105561f6400a87411932041c03381330a52411c2e184d5239e3ae438d81710e420b8436e83b7166205240ac821b044618ac1d981cb083a1cac2fb862d064211143e387cd1f361e9439b873504b21a0c36886590666080c13187bc8203011c16581010a52009403e85db02fd06d670c8d09046a387a0bfc391020e20dc89b81470699040602385e1039a08648e7802504e6040c080901d241e0b3c1ee83db07be0f8c170910d22c6003c2fc828320c905364948083077a011c0da81c505123ec40b3818302fe07540ec913f029a0484006807d0d42052c1a4817083b30a240908167001a011c294920d0d42052c0b841d5877a011c0e281831f6208640ea852927d24834139871b06820b3a0eac3bd0432075403e82cf08661c6c82141d5877a07140bf8289029a060c7d8800d03b24b0c0ea847883b3003415d41319ec23d5c1808d728107020c02389290262076429481030202011c41b920f07be0fec1ed911b0ea20e9410c82cf0e821c9c00686a107860b8c0c08273065e0edc0a48159203a106417086a5088a3e4c94841d99252011c0418131036a17841d283c3001a0b8c86c81dd0c2e17ec10982b70e4e1c8c350802500fa435423c80eb0c3e124402a81bf02420e1419783b702922cc40ac8419106a43442228323143e08943e44131810624a409881f1008e14a40ee800d0d42076400f8727099e2dec1c241f18262020c4948727008e06ec0dc83cb03e106ee2fc835b0a7206ec3da41f1801a1a841d283c305c603741618181076e05241dd8b3102b20dbc5b281f115e10b0e0068b7b0ea211c40df861f0ab234320ecc04721b2173c1d283c3001a0b8c1db814907764efc22587c70f923e7c3c281d8803f17e47fb801f16710afe0bc8d8b1efa0c047b542bb8916455c1b14131810624a410c83cb02620eda15bcd6f0c36096e393802483ab187c248913706c506060c08d851ae20c4c6c5418183023d7c1768f6283030c5c0498f7c82e31d4405c414b8786003417183b702920eec9df841d08921f1c3e48f9f0f0a169c0f6407580ea173205cc0b91af236141798d70817302e47af83011ea902e604982f91ecd020e4948083008e17e410c82cf038a0a240c080b902e20b0c7fb825b057e007c313861f1bc619a439485c50b8e075437840b9851200348d182b72351020e4948047078600340418103038a0a2405c85e1036a084c0a587bf00aa014c03e8721078e19f415d43c7a3f213f457e419d827620da041c9290432011c16783c3001a07141448d6f022606743ec805500a6041c2948741078e0f341e88eb923760edc04194090f750f46394896908ea09ca1e6c2890e421f9c13943c7836a052c90783db07be0b84912883d1fc2448c28943c3849a086416743c18c4211b426b43bb92821a544be43b784322b1a1cbcd1b05fe345a19ccd1d072e346a187c615061e0ce21d6c1791cd50c46188885882171d1c0854227844e309c59643ab84ca10cc3e08638875313b42ad43a792561d0408543a19aa60be478f439f86020bcc6a6432d865a0cae19582f706263c9a14bce690ada3992145c05d1642344458f8293052e0a2c3358d0c84b7) (ReplayFast.packedGroup 6 0x26841da834e825f02440978d00826b011c9288049043200a41e74133808e49440248928825f06b40db4129808e104c92d4029808e104c2f08029089903de26582728053011c07b804724a2012409490b9005204bc15e9486825f011c92884330092104c1328a730bc20734097839b0e520fc42ae8557004a184c7c881e5123e17348fa82e0825f10cc826839303261bfc1fc8bb100aa050c5404129808e00a4091d251009200e605f8928806f3e3c0234029808e1d04219836b24a2012420982650bc207341558929024600dc1d583f903a242fc2a2838117b22c04393872303ca198401c812f131a0c1462b920b060a000426581290ae21bec3408dfd1c0600a431d831d0faa1ad43a6821f0da2388a097c26505260a1c10b41298caa0cd201bc047024610cc92880490bc2171401b87230abd00de39883f10dc242e401b83a30c3e1c6c3878129091e09ca094c4910995048e7e49486823b2c9413e8b4481ef02a47c740f386ea011a078c66d01cb1234006817481130224072839f1e3903560788e4101aa51f2078c23104a21172074c7270dc60394074825104760be477940e98b420bcc11c40e581120e7c0498d4e81ab08cc1258d36819b3944731823f1a21030e0068e68816b00343338a8681630df46a982fd1e4d02ae6a88f2d05da0df4a198f2e814b3f2432b8024814700248b9409da7ce00be006802e81330bb479440979fee343204ac63317c902461a781a70311020e17682571aa101e66aa8f2f061a3cda03ac30d05f60b7c6b4407380e601d465382ed167501d61868257168501ce04a8b3e805f00bc0874049a53e0122032c2010252069417e81371ac1010e2f9841f1f2a49e201dc075043900de5d483a2805b34dc720907f04661c9c6a54021856a0aba002c047000a008403280050bce429c0028f91004200dc0aa8b8318de179c016844d101a483c04c91d701ee0734831852309f60f9401d90c500a209cc3938721059900ee2fe85cd259601542a182730e4e0ca201bc0051f2204d401085e7005a1134406920f01324d2c158831501ee45fc2fe81cd079e4584831852309f61dbc2e68eb702c214e45808037218a015404480f1060a06da01bc051027500b600280211f2217f42f383db240607ec01680ab214d00b62fe83db03f610440fe83e3000a00847c885e7026a07343bb811301d2458429180b1005a1a8c066807302660ac481d81651f6605c2016c005004210443bb83db0bfa07ec08980e9240607f406a91610a460f7c2fe9203045e04ea010c00d0a4e02940874005826a0084023803b0bfa1784021817b106e113404e809118f20012010c047004224a405987410282054c016800d0106240c6e481df160204342948305049a0364029800d055a05ca016c021016605048e58411241e24a409a80b1006e01e4539816f012e00b486280bd2532028c7318d11034e0832016c135237e014c01680a386120394729823b1a2500b67318d11005a06cc24f4079806e02c401080b302a610449078929026a01e4038ce63016a344201bc021026a458405880b302a610449078929006e01e40ca81ca806f02cc1a9834706ae054c0a08b830822483c2fe816f279a3e5c097852f0e4e132c62b805521890086494813500420374184803700e2028c1e780b11cc602d60d98e68816304d413440a39252008401b80dd026a0c24887819480e3037409a83091a2201c4887831e80e30f3c0d68d12806f04d40108929023a00dc1e78070806f24a409a811d004200dc038c05d1a2500de010817f125200dc09a830901ba01c4051805d16424b145808435039a025c1c1828b261607dca3894788147433405a83150186368a038c0dd026a02a418f4037925200841848186804305fc01081d5008d0086010817f026a00dc05481ca806f00dc2f0802102fe24a409a916d079e00b49928071216e45e40fe8e9721721132016c037026a29cc07283430526398a010c17f01460084016803680f30ac485b93fe805b01e409a824704a2095405880a9005a03cc6cc40b184a2091c8b683cf11620af47214021804205fa051c17f01620086051824d03aa048c01041d58146433404e824d026a45b41e78342816324a409a80370162104c887826b035b0ee412440b1806e04d4058807082ff04d40bf80471f1e01c405881ad008e3e3c0bf813503970c7c72c41ad808e3e3c0bf8929026a06761848195863e061e02e8d1082ff011c0068929021e14a40bf80631a2105fe178817281ef17841f583e323ae1132058c5e112360b8c10980b10e4e03da058c0b101ef1a8407b40b1879e0e2c3509467070901c62f085fd00e102ae2f085fd01563adc277916d0226061c81f80b082e3075c19640e98ff21554074415989da00cc2ad93e6804304d4010414d860e0c9a0a5c3011a2105262ef9150828f14a402341459d0e3ab417b8e94827b0034087413b8276346c74182f91d2104ee1c48093060239fa099c07300d61432078cf0f1e220bcc78a408987423c9a033c5772471007630a8b92801b019c58080f104322b1c023801d0786003417189cb0bc24efc2ee85df0b9e4f5c3e4878513064a2404440f1808e17e4006927501e204865768695142d03c602385f90c2e14a400692750d4203c2083cd7f0ab6003e30f83c1001e1232078cea71a3e0bb404983011d5a))) (q (q (ReplayFast.packedGroup 6 0x3f63528ebf045e1adc79483011aa9033e129898481473cdc6a983031e4d024e09b8f211e6e024c6aa40138ca2028c144921b0026009403a871b091247840e04013802614ba051c0130e4e14bc03e8025019e4f02043c339010e0bb418b8e82810f3a940498e8480ef0e5c17683031d21004e0098727045901ce7578ea905da3482009d21900e61a4c006800702aa048c00e80fd0026021c2a18a8102c201dc14485550145021e0398693000e2a040b08077010e4f04051401382aa004c08d8edd003903f6540807302c201dc0aa8693001a001c90c8123003a045c07e8543050a068c2aa863d01ed068e1428d7f027503f6540807302c201dc3498007010e161c9e0871b01ed01de349800d000e1a840d18651091212340918087001201542bb8261038a06fc1e5807680e700343288a8700e6028e51b827280e700bc765400f801e028c819400f81fe2e3c540853904ba079c03985cd001e11d46bf800901f903fe82b847108e6187c34f807c819f06545c781b0814b003410c831f059e199405280cf01fe2c040ec82590275054617c8d8681ff1c9c33480ff1caa39cc11f8d1681ff1da4334856d0cbd033e3938721014a003410c82cf0a5e033c07f82630275052612f8f68814b1c8439386690292077403a82630ac6054405291a884c74f9c01981c68293187c0f3814308e201d603a814884bf04c40498d7a84b309948f586690cc61de49f391f1001600240c88c9e8333066435f86bb1ed5094e353894a84933c246e982b31f05091e72e8e5b0d6e397a023cb7b23ee026c023421f8e9e1e8410f422584ba170c955868b06e6160a0c1c71b0b0d05f67888d4f047e3b9a07ec1e7044a01cc00594a2819b4efc972408784ba021a045c40127ad021e0f380fc803f06cc0ca8087048e00940d981430d42086404381dd04ba1c9c38d8581003e0a54018829d0116043c61488a7060e033200fc71b0382060c39381dd003e46a2043c1bf038e05f40428249032a06cc414802f02864e343238c0b074a07f410c81b92266094c16782ab265e22dc454887910da021c466425398520b6c44588a9060e03846e5424984b6071a123c033105108e60f8806b021908c6006831e80ef01dc0b1825d022e1612117c2bf1d7e1b1435d8f6d06023632116c219158e003418383ac82933a0c74882ef1d31011e0a4804680930124023401d803a011a00fc01f008d08ae1878046837706ec02342258662011a110c36d008d03ae075804681db03b4023421d8532011a10dcffb008d08468bb8046841b0dec023420384be011a0fec391008d07ee108804683ef08ac02341c18382011a0f9c2a7008d07760ee80468393072402341f183e6011a059c0b3008d07965948046819f033c023403d807a011a0f1c81f008d077e42e804683b738fc02341d9a06a011a0ebd3ff008d0756a3b804683a33b5c02341cba87a011a0dbd46b008d06ce86c8046835b483c02341a7a422011a0d1d251008d068641b8046832b436c0234193a14e011a0c4cfb5008d061e801804682ff17ec023417b8bfa011a0bac527008d05c6291804682df185c02341618c2a011a0aac613008d054e2f080468287177c023407580ea3a3c1798e80826f04dc78f83171aa504de17683131a99048e343827e823f094c023411d808e19bc2ef92f3034218aa064ceb9008d02a602385f90191025659e804680af011c2df85b70b920fdc2e292ad003a14a402b80950152310408e874706360ac45f0411d808e0fac2e483f70b8a16fc00e85290e620fd4397872d23120b5ca4e82dc80af011c04a85bf07ee17242e2801d0a52012402b40a9808e1d1c02380a90b7e0fdc2e485c5003a1cc439782cf2952476a054c11d012a02a4014411d808e16dc04a81e50b7e0fdc2e485c5003a14a4956873107ea1cbc1f5872d07e23104992811d04320c7c98182dd107a2ec208ec7310e5e0fac18c8457056252a462640a9808e025494f8056812b015c09180470b7e0fdc2e485c5003a0f140cf87310e5e52a4391871d008e16fc1fb85c90b8a007400b8095097a3fdc76c8d45023a047c8708c88812b16fc2e28581160202a431a824f21c2025460a4123808e015c2df83f70b92171400e92ad02461cbc39894a9002e050c09b8ed28287071439787312952005c394901b1da504de27f86752669048e02380570b7e0fdc2e485c5003a4ab400b87310e5e0fc4a5481c50246015482d8729026e078c62a8ed2826f1cbc39894a9002e1bc430f849119323fdc7694123838e071408980f709fe00cc1b08162815332b464d856d198502565a08c1880af24a45f98b21211202540d48bbb049e08d45fb90f517b900a602385e10826113405480570052048c87e804714e6494402490bb160244fca3c4123808e29cc02b9251009202a485d8123008d04d60b780368153011c92880491252011c9288049043200a411083cf00a602fa02bc0470826178422680470052494402480a90012015c02981a3167102a602380a913b504ce1dc88a6815300a40088541022602a4116870f008e17e42c240a9808e17e433986750b1500a60238133025e17e409a802924a201242098a730bc2079422680a9017e405c85c886b0e36468a097c04714e600a49288049032e086409a8929025e011c9288049125229cc014819704322c040b6816b0f0e) (ReplayFast.packedGroup 6 0xe476c803f24724834580804905da099c11b829b1a6900fe80e8c3b1da613ec27c84ed028609748c4819108aa019c5d583dd008a187c1f182210b9a11dc1418ed3006600fc9c68947079d00fe769840f07922eaa01cc00709da004400b81b70c9e00d410a8bd50c5619c401c825d044221ac96c4039843248348ab901d059e019c04f811f07d20554276855b037e010448240078022001c01c864f1796076a01cd01d022a3b6403481430365001e80e8b55022a1a4c0038fc11db2095c1868b45007e00e48ab92390146019445f4039861a095c5a2803f1f8213c40a18577007100fe14f920c80730c3412b8b4502860194580825d003e141c01c83108023407411380110d2613e42788647000e00fc01a821523e21a5c1108671024a01e4041920d1602019408c403fa03a0482008c011007e04b2034d239241a0194580403f80d240746b191ed007e06dc01a821520d2006c7e780cb041a072c2dd9157241a2c043ad81ff1d7e0c140df8468807f01a48f684ed08b200fc80e8227028630ec83f82a306f209ec08b8a3d05b6097481d85cd08ee15e4412938c822f41fc1848c3910f501a680e861f0c9e0da483f82db022d004600886210cda06e43564011a21a0024008916304ba4074113847700d204e481d412b8c8e43c208ccf0104760462041c079024a095c12a811880f3020c03c41259e06020c79b4121822a41fc65486c9025501d62638074823737fc0d48e68810b113c04286988107020c6a982eb1e5903f638d80b7852e000205ac013016a009407e83cb1f92008c006810d00fa01441e282a903e202dc605811520fe1b1c1c240b78046003400980b50472043403e805103ba03f480680978e460832024ced9036a15c46c88f0d046a3b82018c1c5037e00c408d81790036012458080970e3e2944a3c40979a1a20840924049838a0f1405b809724f900c60e28031009206ec0e283c516021c9c6868ff7067d01260dc81bf029e07141e283cb23ce0d747e4923f2496307c0e8883d12d244fc580919b048e000419a8571048500c60e283c5079606fc090825d016e49f47fb8d0d242e00c402481630a821ed2090c1c5079606fc580801927421c74a3c8491227e187c91f9486823707143938086822f08640a64111813a041e0a1816e820b01dc08b40fd801a07dc01140fb802614ba040caed0102260a02bc3e300ad003e012800f00f903c61c682751235039e3138b8b0571039604380e38e4e04ec80e82772351030e0e482108173093406c40b58046003439381f680cb0c3403282570ae23422051c1150146074a058c075004a071402a904481570dc417d830d1aba34f41198d2a8147038c07383988087010c2008982813b2bb428c88c2813307f400c40938cc64082039ccf519ee0bfc678406989a2134c31584870029019e18f85ad059d016e0ac818a807f019c039901d1d0e024c784803f0476016c1c282411e7e47c4270801b212e072c6fd8dad091248348ab91632472194c71e8dd304923acc1bb811100d2087a049ce870126019c04c8bf9286640cc00493e7044213b40ca409380ce02645fc8e87171e09740498203001600242468b130c3e11c42a981fa813332e46458641200d01ce0338d711b161904a199033001202a423b406780e635c46c282571b022d1c5fc80991d6615ec03386712472024c24680090405019e0a184ed00cd02666c282571b0219dc5fc901d0132097413c838481332c0490685711a1501ce0398e868127041c3a8407385da19dc03988211ad501ce17682eb1eea2fe412e8279049e3b6a037c30105da3dba032c257061a3642011c013001a008c086403984ae0c34107402f816202aa011c039002600bc09e806f004601f48b9809d03ba0034393872102ae44bc49491bf0402069417d806480df079c0a191f88073004c03a8013016a09cc1158023802600340b7825d06cd007604c80a2802700e40ba8147001a041405c8023003a0224009806e803b024c01c8175028e003407281850dfa1894a63801c804702e40a3800d0046187c320864701ca01ca011c0b9001a024c0ba81471afe11d4005800900462c4c76e940d0e4201ca011c175028e35fc0498039001a11d40048023051200745c7872702ea02e40a3800d002601ce03980fd057d02e601c800d020a05d40a380c9104602e481c8d0c817303c40a380c904e5024e0a38093019202e40ba8147146e024a05cc0930236051c0ba80fb08e2030c037c0b90d7601ba061c147001a39940a580c2823700e400691d50209024e0a3817501f611c400680930262046c09080f11fc904c60a3817501f611c41394121828e05d407d84710026051c09081810d8a051c00680f1065504860a3800d02421adc3628f2306263afa090c147030103ee0dc883d0c3e00e40ba8147001a004c07280fb02621e6c05c8175024104c675f8145065a1aec362819905e63d9207dd057045e03ea091c1b9107903c601c814701e1026609183010131048e6a782ff1aa9046e0ba81470025039601c814701c9007612e8539003901be0a4813105e6054201cc11b00de051c09d872723c2071401c411b80de051c043406f828e05d4006806f00ee051c0ba91eb001a01bc08bcd1d1d4a0c04749406fa2b61884037861f1f8240e48fc848d171e097429c801d039a0f841f982a1283d)) (q (ReplayFast.packedGroup 6 0x1f403a80030e4e52a400f801d17aa0364163830900fa01d4025804f0f163f2200ec23112362dec0254003802e001c0b8807508ce01f400e94a90e62134401680210e4e000a010c14304ba060c63b80c100a618bc00a4003805a001c00b817100ea01f4320801d0cf600845bd80031252079400680f3005e066c03e871b282e06f4580402f8066505c01781aa8067021412882450e420424676402f848a082a016c007002e05c403a807d0c82007433d802116f600340084021814e01a200ec01f0006216400e88c4803f078c00b401d8432229c1838007002e03cc45e8133068a21a40ea88770bee271c3e38f9f1f365064991927917422c0200bc2190006001c011801f003a1c6c0dc8017031a21644538133118a21a4183841f0896037c3e588bd0f0202a4580830517a20d5200bc003125201841ce8061003a1c6c00380210612005c003801d0e3602542e2858703b2097410c800300462c7c072864100b606dc9f3867f0cd200b4167823104ca09641af818f079e066a010c143036613e40724017802e01d200ec00700ee00bc03080070006086400f807d01ee13e427d801d004213b45a28b431b0635dc1108b01060a15b4487830900860e9a017c003004621640bc82191502001c001801f00fa03dc27c84fb003a00842768063163e360c11083051601007607b80230462011400e402181ee01f40db80231756103c010806102f23472010c15f0046049c0bc80731bf20c046fa401f80460864003801f004203dc27c84fb005e06dc01982cf04620cf40144033805e007c003802101ee13b427d84f90046086400e80f1043a09b2017c01f000e008407b84ed09f613e40118219028600d42378be9003a03c414882a304d9008600f800500460864001800702861c6c064802f01522c0401a80330cd200e40a680210112065c50e84fb09da2d7c148801080730b6c162803f004100d61678231178a00a2017c219005e3e44118402f803e001c01780338cfe190409d402f8cd203a433481b70021007e10c800700ea01f4320871b0cfe00bc9f38033015e08c40b28017003d00be003807d00ea190433f8669043202a400f82cf04622f14097401f800e008c10c803f005d005e0ec809527e22352004c171000e0b1c1118bd50c56119403a4003800e007c03281710006131401c94a8800701940b8800700fa007c3278b7b00ca000c0b8867b00d1000e03281e3000601940b88007003e193c03e803501b20022001c01f16f60a343278bcb008e3f240328171002e02d410c800704e2000c98482dd00fa2f7c01f804e8007007c3278bcb00ca05c4003807d08760fa400f80171f922dec138804702ee00d40328171016a08640cf8007007e013c8e9939105b62c048c383cb0df205f402480031e3608fc777404f83062c041eb8020808f0194231801f16f63f2401a864f028605c40c98017016a001c84680d7018e099403e804f00ce011c0698fd300da317403782d5001319ec004406f816a02641e581c3072a13245938b9b165501b613281430a160a942e582c906b22ff44cc406780ca05c400f8b7b000e01f433d8696807f0c2401f4065803e001c03280f70c86457c33f80e9014a03da032cfc918e247c2025ce4127da08f41258d4f0ade33fa024cd4f0ada356200fc049000e012c03a86410e36019423380f3016a02640f1867b29521c9ca43806700de465400f8093023a0b4c168806d282a020c879942300f101b605a8099177a026c03682e70551020e05a8219123609b203ccb0100920194a54948700ce001c07e406f816a0864060814d19620084580401f80ce001c03a86410e3646548ee8503003e2c0405a82191852229c18380b680cf08641678231058e2f52032c049000e012c03a86410cfe19a439380ab296d012e024800702e204ec39381710c8219fc33480a501a90126003804900fa13ec07b4049800e01f40b880f709f20124686807d02e2086416782c701ee13e40bc819f219e34748cd8e930e3a000c037404981ee02d410c801d05460116078826c807f0c1c4534007800e00fc022804b009219d4686404980920864003806508ca0114025803f02e2050c315806909a2019c285801f227d0126003806508ca118c022804b007e05c403c80690092069c0ef825d092204040854079800e01140258675007e3432032c007008a05c40e48186809712fc0478186808b001c025803f008a086403240498092019e118812080cb08c40ef80eb2101012e10c8007008a00fc1188011009303ac0ef4045800e012c02486670d2e0112024c04b0092001a025c03f000e12fc0a18171015a026c23284f3009644fc686404b84ba4c7424287fb05d100fe0328067212e001c01f804b1a1d01a60a1862b0d2e514a033c065000e00fc025817103b62d546874065800e00fc024c171004901160b880c28073050c01c403f82e2050c33384bf0c8618ac01cc4d10c22120410d40098c562f5410a40078012001c0434009800e038c00440118e4e0352004c007213e030a003ca5100460044003866d0256002401c803f0286142c8868055044a458a01fca811f1a407461d916304ba050c0ee85cc8073193c8f88bcb18fd0026886800922c6097480e8039036e09e460790690036072a01cd47309da44340049163203a30ec110812308ed001e008901d000e) (q (ReplayFast.packedGroup 6 0x8c4668400d80520004004815302de000c00a906304de4cd400e4007805200040a9816f000600b400881df000e24a4006808723c204ea006c02900be0034736802e8027086401c8027007200d40008029002600e401081df005a0c2401981b90062075c05e8f8b15f100c606c803103d239ba019c219059e0004014830903be075c05e8f8b03722be2010c00d00660e9c0008c830042073c0168011007a071c082813b0286016c0b740338052000400681cf005a017c02080fb007e06e468d8d13060a0b041d78e6d16024b1401982d9155100e6014830900710106014805f1a3100e64c18013043200e4563403f8002077c38d803f15aa15fa01fc00103be041201ec001125203ec641818901fe02c201cc0290002100497287cd0ef61f1c7cd841f22421ccc0168aed03be003401e892900be03e405e8fa703ae10d452680d9154607d401c403d8452320c5e98aa280730ebc73d402d8012000428881108027260c02c802d13960024009932300523e7c3e38c61076d00d60dc8984805b24a4000803503be01644c189cb043200b456380010052318420087c70f922dd43c2853925122bf201ac059130600a410c89cb158e0204576842b0616081a016cb01060a00b2010c001004100ce000814302de2a0408280870af247ba018c0bb005244844c7402f8052017c689402d8052017c68d40298012230a012c7c10051008e34586ac8043455c90681f8803f0024513401d82a6207200dc153042500660a98eec8023015c5f74003843200f2000c219000205ec4e540018012006c001801104ba000400c817b0bd6308451a894b080203847d1401b8012000c0bf80110002222c00990f6800700240bf88c5001205fc0bd80110e7a0974000801901b2035c00180cf1b6d000e0048011000605ec0bf807f0bd61cf40f78f9f0f8e3182001c00902fe05ec39e80d901ae000a008c01102fe2c1a008c00904ba000400c8b010b7e10ac00888a72356006c3e389a7003a250443282711e2e218a00ec0090022229c00d87c7060e022a00dc009000210ac2f5801a8023002421580010bd62b1c008801d18c100460048ac70616097458091ab0856000400c85eb12be004400ec7c700373e7c0f6801382ce00c2008c00904ba00642df93d7019a0ff41388954800702846db400184ba05ec2d885bb00360004009800300aa42ec84540038002000c0098155001a196c0084013803624a412e817b020602fa001c001003624a412e85b10b76199ca1984bf0922157c02a8725017d000600080130006006c494825d003a066c147815d0922402433d8728803b05ec00080130006006c075892904ba0034318804102ba0d4c248867b1a19000e0aa817b04ba006c059814119de24a405f85bb0e3a1c9c64880030021004e000801b125209740bd8013016605041ab8cef017d004e000892904ba05ec0098a1d0c6241dc0cd401380820d5c05f4001800224a400987230335004e000801b04ba1b8424886270c3e1bc2000c01b12520974580817b003a007c37090bb092245f4804848b0cf61ca40aa800104120cdc009401f925216c43f181e1008209740bd85bb032e007c07a8002803b006c075892904ba05ec0af8041143a015490684910c3e19ec10b8d0c8037055400d825d160251e438d807c8037006c00e825d02f628740aa8e6100fa09740bd81970b761c6c39086dd0005007e004825d02f6289a00ec25d02f6287409d93e70209006e0aa825d003624a40068b01060a346c30482fd1d21006e00480f3013a09740bd81971252006c0aa860880370024079809d071e09745808001003615b40aa8e98803705547474017960205ac0b689ac80271c740008e070ae23a62008c009013a0044494802500fa056c075801b022900461e283cb004a01f47fb8fc91a19003600687270209003e004814c801b003c3938489001a189c001400f801e002412e80e7000614ba007c25d020e1c9c007400d801214bc00740098012005c00680131a321b0469040098372002434286ad0c4e000c328400d803e008400e800d0026043c086806b0012004401180b500fa009463280511816191c0f9801501b624a410c8911201200b41e78090805b10cc10240218012007c0068013021e008c03e802518ca44fc32381f2803f007405a89290e4e024200ec009001a004c086810f237e00740ca82891816096a00ec01303ba0034086810f009a46fc01192c31816025c14440098012005c00e86c71d4d002600f8009004206a400b801d0d8e3832010c01d002e1b1c68f401f80260024006810f021a46fc6da801d0d8e005a00ec00d0026043c0868e991a3200240d481af1c0e46fc6f24017801a39a4009810d021e3444004811b035e46fc6ee4011837200440b9824d001a005c17a81f51cdd005e0dc8219001a02845a44011837202e2004c0b51251001e0e684fb035a068420883a9027d000e0018007002e05c403e80750c8208640a1867b00120044034871b0e4e06cc8d48001160231741848296802301f403a823116f60042004c017001203b45804009800e086400b817100fa01d400187270cf60374233801d203632c402982a925b246d4004823112364fb40248e410496023403d80ef2145002600b817100a60aa4003807d0cf632c400194a917aa002441192d4803b001c10c801702e2) (ReplayFast.packedGroup 4 0x290026000c494800b001a02fc00080290006001c494800b02a605bc07d8009000a086400784850f6a150409a8014801f00a400b805d19f10036009800b001a1c7493e833a801b00a400980090016000c4948005043200344da89ab075e0d3a006c0290026000c494800b001208640078e01001a0ec4544400f80520024001892902d22a8a006c3b91c01002600480290016000c4948005037200b40088019001a035c06c800f223e2c04a3c871d03d603140708dae801f00a40168011000a000c494800b0032003410c80bf077e003c1678b6901a1006610c8014801700a400189290432002c00ac009033a00a2006c1cd0049002e0148153039a000c00280070016104c01b8129022604d4006805312520c240388293290d0036029802d00221c9c38e80f7001a07646119486801b00040cb8631070e0e0437085550075002e02a800b0252044c09a400b8052000402a815302de001c07d84bd000a000c0168011001a1c8c00580152176007c0d04015805200040048003039a054c0e8857928f60072005c0290002002402a815302de03ec260800300164bac00c801b23124202006c0010052002400386a100aa416c0a9816f01f613040018929000a06e40e6802d002208640cd8729022642ec24185790b9a40a4011800d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32628 : (runProg 6 (evenMask 217) (s32628,get4 s32628 0) p32628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h68 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have good : Claims4 f s32628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z5458,Z883,Z883⟩,⟨(R u29 Z1503 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z262,(R (R Z4805 u39 39) u103 103),Z262,Z262⟩,⟨Z1117,(R (R Z5636 u62 62) u126 126),Z1117,Z1117⟩,⟨(R Z1789 u33 33),Z6534,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2681,(R (R Z7445 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z389,Z4991,Z389,Z389⟩,⟨(R u56 Z1216 56),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1967,(R Z6768 u68 68),Z1967,Z1967⟩,⟨(R u124 Z3026 124),Z7606,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z547,(R (R Z5166 u39 39) u103 103),Z547,Z547⟩,⟨Z1389,Z6118,Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z6858 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3434,(R Z7823 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,Z5498,Z979,Z979⟩,⟨(R u29 Z1564 29),Z6394,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z7327,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,Z4842,Z286,Z286⟩,⟨Z1143,(R (R Z5681 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1825,Z6588,Z1825,Z1825⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7465 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z459,(R (R Z5027 u62 62) u126 126),Z459,Z459⟩,⟨Z1254,(R (R (R Z5972 u16 16) u68 68) u80 80),Z1254,Z1254⟩,⟨(R u56 Z2050 56),(R (R (R Z6789 u16 16) u68 68) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7646,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z567,Z5235,Z567,Z567⟩,⟨Z1411,Z6188,Z1411,Z1411⟩,⟨(R Z2266 u60 60),(R (R Z6941 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z998 20),Z5552,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4878 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1177,(R (R Z5725 u39 39) u103 103),Z1177,Z1177⟩,⟨Z1850,Z6666,Z1850,Z1850⟩,⟨(R u56 Z2850 56),Z7495,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z491,(R (R Z5094 u39 39) u103 103),Z491,Z491⟩,⟨Z1330,(R (R Z6004 u68 68) u108 108),Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R (R Z6811 u68 68) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7674,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5277 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1445,Z6246,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R Z7100 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4750,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u29 Z1051 29),Z5597,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1736 u33 33),Z6484,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2591 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,(R (R Z4935 u62 62) u126 126),Z356,Z356⟩,⟨Z1200,Z5768,Z1200,Z1200⟩,⟨Z1936,(R Z6736 u68 68),Z1936,Z1936⟩,⟨Z2966,Z7555,Z2966,Z2966⟩⟩,⟨⟨Z509,Z5132,Z509,Z509⟩,⟨Z1355,Z6050,Z1355,Z1355⟩,⟨(R Z2184 u108 108),(R (R Z6832 u68 68) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3333,(R Z7750 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z719 u80 80),Z5425,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u17 17),(R (R Z5471 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1527 93),Z6352,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z267,Z4816,Z267,Z267⟩,⟨Z1122,(R (R Z5655 u39 39) u103 103),Z1122,Z1122⟩,⟨(R (R Z1812 u97 97) u103 103),Z6548,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z402 u68 68),Z4996,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z5841 u62 62) u126 126),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1973,(R Z6773 u68 68),Z1973,Z1973⟩,⟨(R u124 Z3032 124),Z7618,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,Z5177,Z554,Z554⟩,⟨Z1393,Z6134,Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R (R Z6867 u68 68) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5519 u62 62) u126 126),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u29 Z1568 29),Z6406,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z7335,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,(R (R Z4857 u62 62) u126 126),Z290,Z290⟩,⟨Z1147,Z5692,Z1147,Z1147⟩,⟨Z1829,Z6608,Z1829,Z1829⟩,⟨Z2828,(R (R (R Z7470 u16 16) u80 80) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z472,(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),Z472,Z472⟩,⟨(R u93 Z1287 93),(R Z5980 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2074,(R Z6796 u68 68),Z2074,Z2074⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7654,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z574,Z5247,Z574,Z574⟩,⟨(R u20 Z1415 20),Z6198,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2298 45),Z6984,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),(R (R Z5560 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6444,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z332,Z4888,Z332,Z332⟩,⟨Z1182,(R (R Z5731 u39 39) u103 103),Z1182,Z1182⟩,⟨(R Z1867 u68 68),Z6690,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2859 56),(R Z7505 u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z497,Z5103,Z497,Z497⟩,⟨Z1341,(R Z6014 u68 68),Z1341,Z1341⟩,⟨Z2151,(R Z6816 u68 68),Z2151,Z2151⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),Z7702,(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5286 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1452 124),(R Z6266 u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z7112,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4760 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z6502,Z1752,Z1752⟩,⟨(R u113 Z2605 113),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z363,(R (R Z4958 u39 39) u103 103),Z363,Z363⟩,⟨Z1204,(R (R Z5789 u39 39) u103 103),Z1204,Z1204⟩,⟨Z1947,(R Z6742 u68 68),Z1947,Z1947⟩,⟨(R u124 Z2986 124),Z7570,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z518,Z5142,Z518,Z518⟩,⟨Z1359,Z6066,Z1359,Z1359⟩,⟨(R Z2188 u108 108),(R Z6839 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3351,(R Z7778 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z745 u16 16),Z5432,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u126 126),(R (R Z7197 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5479 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1532 93),Z6362,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z275,Z4826,Z275,Z275⟩,⟨Z1132,(R (R Z5664 u39 39) u103 103),Z1132,Z1132⟩,⟨(R (R Z1817 u97 97) u103 103),Z6558,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2731,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z5005,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,(R Z5954 u68 68),Z1235,Z1235⟩,⟨Z2030,(R (R (R Z6781 u16 16) u68 68) u80 80),Z2030,Z2030⟩,⟨Z3044,Z7634,Z3044,Z3044⟩⟩,⟨⟨Z558,Z5211,Z558,Z558⟩,⟨Z1400,Z6154,Z1400,Z1400⟩,⟨Z2246,(R Z6872 u68 68),Z2246,Z2246⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),(R (R Z5530 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1582 93),Z6414,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z7345,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,Z4861,Z294,Z294⟩,⟨Z1158,(R (R Z5709 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1833,(R Z6638 u108 108),Z1833,Z1833⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7477 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z479,(R (R Z5056 u62 62) u126 126),Z479,Z479⟩,⟨Z1307,(R Z5988 u68 68),Z1307,Z1307⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6801 u68 68),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7662,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z581,Z5258,Z581,Z581⟩,⟨(R u20 Z1421 20),Z6218,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2313 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4738,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1006 20),Z5566,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u128 Z1641 128),Z6458,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2574,(R (R Z7411 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z347,Z4911,Z347,Z347⟩,⟨Z1192,(R (R Z5752 u62 62) u126 126),Z1192,Z1192⟩,⟨(R u109 Z1905 109),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),(R Z7515 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,Z5115,Z501,Z501⟩,⟨Z1345,(R Z6022 u68 68),Z1345,Z1345⟩,⟨Z2159,(R Z6821 u68 68),Z2159,Z2159⟩,⟨Z3320,(R Z7716 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5296 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z6278,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R Z7154 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4770,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u81 81),Z5610,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1759 u97 97),Z6512,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2615 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z372,Z4965,Z372,Z372⟩,⟨(R u56 (R u20 Z1208 20) 56),(R (R Z5800 u62 62) u126 126),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1956,(R Z6755 u68 68),Z1956,Z1956⟩,⟨(R Z2997 u126 126),Z7578,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z531,(R (R Z5149 u39 39) u103 103),Z531,Z531⟩,⟨Z1369,Z6080,Z1369,Z1369⟩,⟨Z2199,(R Z6843 u68 68),Z2199,Z2199⟩,⟨Z3372,Z7787,Z3372,Z3372⟩⟩,⟨⟨Z750,Z5442,Z750,Z750⟩,⟨(R u93 Z1495 93),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z7231 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u81 81),(R (R Z5487 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1554 29),(R Z6376 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z7314,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z282,(R (R Z4836 u62 62) u126 126),Z282,Z282⟩,⟨Z1137,Z5674,Z1137,Z1137⟩,⟨Z1821,Z6578,Z1821,Z1821⟩,⟨Z2779,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5019 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5964 u68 68),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u56 Z2046 56),(R (R (R Z6785 u16 16) u68 68) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3080 124),Z7638,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z562,Z5224,Z562,Z562⟩,⟨Z1407,Z6170,Z1407,Z1407⟩,⟨Z2253,(R (R Z6935 u16 16) u80 80),Z2253,Z2253⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u20 Z994 20),(R (R Z5540 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1593 93),(R Z6424 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z7370 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z4869,Z298,Z298⟩,⟨Z1171,(R (R Z5717 u39 39) u103 103),Z1171,Z1171⟩,⟨Z1837,Z6656,Z1837,Z1837⟩,⟨(R u56 Z2843 56),Z7489,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z485,(R (R Z5071 u62 62) u126 126),Z485,Z485⟩,⟨Z1323,(R Z5996 u68 68),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R Z6807 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3237,(R Z7668 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5266 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1430 20),(R (R Z6234 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2317 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4743 u39 39) u103 103),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u20 Z1011 20),(R (R Z5579 u62 62) u126 126),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4920,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1196,(R (R Z5762 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1924,(R Z6725 u68 68),Z1924,Z1924⟩,⟨(R u113 Z2934 113),(R Z7546 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,(R (R Z5125 u62 62) u126 126),Z505,Z505⟩,⟨Z1350,Z6038,Z1350,Z1350⟩,⟨Z2179,(R Z6827 u68 68),Z2179,Z2179⟩,⟨Z3325,(R Z7741 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5312 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z7180,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩⟩,⟨⟨⟨Z247,(R (R Z4782 u62 62) u126 126),Z247,Z247⟩,⟨Z1108,(R (R Z5625 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z1763 u97 97),Z6522,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u56 (R u20 Z2647 20) 56),(R (R Z7438 u16 16) u80 80),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4980,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1212 20),(R (R Z5816 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1962,(R (R (R Z6764 u16 16) u68 68) u80 80),Z1962,Z1962⟩,⟨(R Z3020 u60 60),Z7583,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z543,(R (R Z5157 u39 39) u103 103),Z543,Z543⟩,⟨Z1381,Z6094,Z1381,Z1381⟩,⟨Z2230,(R Z6851 u68 68),Z2230,Z2230⟩,⟨Z3393,Z7804,Z3393,Z3393⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5452 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R Z7272 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z894 20),(R (R Z5462 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1505 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z263,Z4806,Z263,Z263⟩,⟨Z1118,Z5642,Z1118,Z1118⟩,⟨Z1799,Z6540,Z1799,Z1799⟩,⟨(R u49 Z2682 49),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z395,Z4992,Z395,Z395⟩,⟨(R u56 Z1217 56),(R (R Z5827 u39 39) u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1969,(R Z6770 u68 68),Z1969,Z1969⟩,⟨(R u124 Z3028 124),(R Z7612 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z548,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z548,Z548⟩,⟨Z1390,Z6122,Z1390,Z1390⟩,⟨(R Z2237 u108 108),(R (R Z6863 u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3451,Z7833,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R Z5501 u62 62) u126 126),Z980,Z980⟩,⟨(R u29 Z1565 29),Z6396,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z7329,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,(R (R Z4847 u62 62) u126 126),Z287,Z287⟩,⟨Z1144,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z1144,Z1144⟩,⟨Z1826,Z6594,Z1826,Z1826⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7466 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z465,(R (R Z5029 u39 39) u103 103),Z465,Z465⟩,⟨(R u29 Z1255 29),(R Z5974 u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,(R (R (R Z6791 u16 16) u68 68) u80 80),Z2067,Z2067⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7648,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z568,(R (R Z5239 u39 39) u103 103),Z568,Z568⟩,⟨Z1412,Z6190,Z1412,Z1412⟩,⟨(R Z2267 u60 60),(R (R Z6944 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z999 20),Z5553,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1627 u16 16),Z6436,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2552 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z328,Z328⟩,⟨Z1179,(R (R Z5726 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1856,Z6668,Z1856,Z1856⟩,⟨(R u56 Z2852 56),Z7496,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z492,Z5096,Z492,Z492⟩,⟨Z1333,(R Z6006 u68 68),Z1333,Z1333⟩,⟨(R Z2133 u97 97),(R Z6812 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7678,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5278,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u124 Z1446 124),Z6250,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),Z7101,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4755,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1065 u17 17),(R (R Z5600 u39 39) u103 103),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1749,Z6494,Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z4936,Z357,Z357⟩,⟨Z1201,(R (R Z5772 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1937,(R Z6737 u68 68),Z1937,Z1937⟩,⟨(R Z2970 u60 60),Z7567,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z510,(R (R Z5136 u62 62) u126 126),Z510,Z510⟩,⟨Z1356,Z6054,Z1356,Z1356⟩,⟨(R Z2185 u108 108),(R Z6833 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3335,Z7754,Z3335,Z3335⟩⟩,⟨⟨(R Z720 u80 80),Z5426,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5473 u39 39) u103 103),Z926,Z926⟩,⟨(R u93 Z1528 93),Z6354,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4818 u39 39) u103 103),Z269,Z269⟩,⟨Z1124,Z5656,Z1124,Z1124⟩,⟨(R (R Z1813 u97 97) u103 103),Z6552,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z5000 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1221 56),(R (R Z5845 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1974,(R Z6774 u68 68),Z1974,Z1974⟩,⟨(R u124 Z3033 124),Z7620,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z555,(R (R Z5181 u62 62) u126 126),Z555,Z555⟩,⟨Z1394,Z6138,Z1394,Z1394⟩,⟨Z2241,(R Z6869 u68 68),Z2241,Z2241⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3852,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5521,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u29 Z1569 29),Z6408,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7336 u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z291,Z4858,Z291,Z291⟩,⟨Z1148,(R (R Z5696 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1830,(R Z6630 u108 108),Z1830,Z1830⟩,⟨Z2831,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z475,(R (R Z5035 u39 39) u103 103),Z475,Z475⟩,⟨(R u93 Z1292 93),(R Z5982 u68 68),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6797 u68 68),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7658,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z575,(R (R Z5250 u39 39) u103 103),Z575,Z575⟩,⟨Z1416,(R Z6206 u108 108),Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z7011,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),(R (R Z5561 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6450,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z334,(R (R Z4896 u62 62) u126 126),Z334,Z334⟩,⟨Z1184,(R (R Z5736 u62 62) u126 126),Z1184,Z1184⟩,⟨(R (R Z1868 u68 68) u108 108),Z6692,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7506,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z498,(R (R Z5107 u39 39) u103 103),Z498,Z498⟩,⟨Z1342,(R Z6016 u68 68),Z1342,Z1342⟩,⟨Z2152,(R Z6818 u68 68),Z2152,Z2152⟩,⟨Z3317,(R Z7705 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1455 124),Z6270,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),Z7114,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5607,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,(R Z6506 u108 108),Z1753,Z1753⟩,⟨(R u113 Z2612 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z365,Z4959,Z365,Z365⟩,⟨(R u56 Z1205 56),(R (R Z5790 u39 39) u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1950,(R (R (R Z6749 u16 16) u68 68) u80 80),Z1950,Z1950⟩,⟨(R u124 Z2987 124),(R Z7571 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z519,(R (R Z5146 u62 62) u126 126),Z519,Z519⟩,⟨Z1360,Z6070,Z1360,Z1360⟩,⟨Z2189,(R Z6840 u68 68),Z2189,Z2189⟩,⟨Z3352,Z7782,Z3352,Z3352⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5435 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R Z7199 u16 16) u80 80),Z2382,Z2382⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5481 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1534 93),Z6366,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u128 Z2469 128),Z7307,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z276,Z4827,Z276,Z276⟩,⟨Z1133,Z5666,Z1133,Z1133⟩,⟨Z1818,Z6562,Z1818,Z1818⟩,⟨Z2734,(R (R Z7455 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5010 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,(R Z5956 u68 68),Z1241,Z1241⟩,⟨Z2041,(R (R (R Z6782 u16 16) u68 68) u80 80),Z2041,Z2041⟩,⟨Z3045,Z7635,Z3045,Z3045⟩⟩,⟨⟨Z559,(R (R Z5214 u39 39) u103 103),Z559,Z559⟩,⟨Z1402,Z6156,Z1402,Z1402⟩,⟨Z2247,(R (R Z6886 u16 16) u80 80),Z2247,Z2247⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z991 20),Z5531,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1590 93),Z6416,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R Z7346 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z295,(R (R Z4866 u62 62) u126 126),Z295,Z295⟩,⟨Z1167,Z5710,Z1167,Z1167⟩,⟨Z1834,(R Z6640 u108 108),Z1834,Z1834⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7481 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z481,Z5059,Z481,Z481⟩,⟨Z1316,(R Z5990 u68 68),Z1316,Z1316⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6803 u68 68),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3211,Z7663,Z3211,Z3211⟩⟩,⟨⟨Z585,Z5259,Z585,Z585⟩,⟨(R u20 Z1424 20),Z6220,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2314 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4740,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1007 20),(R (R Z5570 u62 62) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u128 Z1647 128),Z6460,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2575,(R (R Z7412 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4913 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1193,(R (R Z5753 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R Z6718 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),Z7516,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z502,Z5117,Z502,Z502⟩,⟨Z1347,(R Z6024 u68 68),Z1347,Z1347⟩,⟨Z2170,(R (R Z6822 u68 68) u108 108),Z2170,Z2170⟩,⟨Z3321,Z7718,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5301 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z6282,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z7158,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4771,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5618,Z1095,Z1095⟩,⟨(R Z1760 u97 97),Z6516,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4969,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1209,(R (R Z5805 u62 62) u126 126),Z1209,Z1209⟩,⟨Z1957,(R Z6756 u68 68),Z1957,Z1957⟩,⟨Z2999,Z7579,Z2999,Z2999⟩⟩,⟨⟨Z539,Z5150,Z539,Z539⟩,⟨Z1370,Z6084,Z1370,Z1370⟩,⟨Z2209,(R Z6844 u68 68),Z2209,Z2209⟩,⟨Z3373,(R Z7797 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z767,(R (R Z5446 u39 39) u103 103),Z767,Z767⟩,⟨(R u93 Z1496 93),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z7240,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5492 u62 62) u126 126),Z936,Z936⟩,⟨(R u29 Z1555 29),Z6378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z7315,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z283,Z4837,Z283,Z283⟩,⟨Z1139,(R (R Z5678 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1822,Z6580,Z1822,Z1822⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7462 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z5020,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1251 u120 120),(R Z5966 u68 68),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2047 56),(R (R (R (R Z6786 u16 16) u68 68) u80 80) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7641,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z563,(R (R Z5227 u39 39) u103 103),Z563,Z563⟩,⟨Z1408,Z6178,Z1408,Z1408⟩,⟨Z2255,(R (R Z6936 u16 16) u80 80),Z2255,Z2255⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z995 20),Z5541,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1594 93),Z6426,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z7378 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,(R (R Z4874 u62 62) u126 126),Z299,Z299⟩,⟨Z1172,Z5718,Z1172,Z1172⟩,⟨Z1838,Z6658,Z1838,Z1838⟩,⟨(R u56 Z2844 56),Z7490,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z486,Z5072,Z486,Z486⟩,⟨Z1327,(R Z5998 u68 68),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R Z6808 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 Z3242 128),(R Z7669 u108 108),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z594,Z5267,Z594,Z594⟩,⟨Z1440,(R (R Z6236 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z7082,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4744,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1042,(R (R Z5586 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1723,Z6476,Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4925,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1197,(R (R Z5763 u39 39) u103 103),Z1197,Z1197⟩,⟨Z1925,(R (R (R Z6733 u16 16) u68 68) u80 80),Z1925,Z1925⟩,⟨(R u113 Z2939 113),(R Z7547 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z506,Z5126,Z506,Z506⟩,⟨Z1352,(R (R Z6042 u16 16) u80 80),Z1352,Z1352⟩,⟨Z2180,(R Z6829 u68 68),Z2180,Z2180⟩,⟨Z3326,Z7742,Z3326,Z3326⟩⟩,⟨⟨(R Z695 u16 16),Z5420,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z7183,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3637⟩⟩,⟨⟨⟨Z249,Z4799,Z249,Z249⟩,⟨Z1111,(R (R Z5626 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1765,Z6524,Z1765,Z1765⟩,⟨(R u124 Z2662 124),(R (R Z7440 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4981,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u20 Z1213 20),(R (R Z5817 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1963,(R Z6765 u68 68),Z1963,Z1963⟩,⟨(R Z3022 u60 60),Z7585,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z544,Z5158,Z544,Z544⟩,⟨Z1382,Z6102,Z1382,Z1382⟩,⟨Z2232,(R Z6852 u68 68),Z2232,Z2232⟩,⟨Z3395,Z7808,Z3395,Z3395⟩⟩,⟨⟨(R Z773 u80 80),Z5453,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,(R (R Z6332 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z7278,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z900,Z5463,Z900,Z900⟩,⟨(R u29 Z1506 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R (R Z7298 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z264,(R (R Z4811 u62 62) u126 126),Z264,Z264⟩,⟨Z1119,(R (R Z5652 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1800,(R Z6542 u108 108),Z1800,Z1800⟩,⟨(R u113 Z2708 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z4994 u39 39) u103 103),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u20 Z1218 20),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1971,(R Z6771 u68 68),Z1971,Z1971⟩,⟨(R u124 Z3029 124),(R Z7613 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z550,(R (R Z5171 u39 39) u103 103),Z550,Z550⟩,⟨Z1391,Z6126,Z1391,Z1391⟩,⟨(R Z2238 u108 108),(R (R Z6864 u68 68) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z981,(R (R Z5508 u62 62) u126 126),Z981,Z981⟩,⟨(R u29 Z1566 29),Z6402,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z7332,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z4850,Z288,Z288⟩,⟨Z1145,(R (R Z5686 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1827,(R Z6602 u108 108),Z1827,Z1827⟩,⟨Z2787,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z466,(R (R Z5030 u39 39) u103 103),Z466,Z466⟩,⟨(R u93 Z1281 93),(R Z5976 u68 68),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2069,(R Z6793 u68 68),Z2069,Z2069⟩,⟨(R u124 Z3093 124),Z7652,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z569,(R (R Z5245 u62 62) u126 126),Z569,Z569⟩,⟨Z1413,Z6192,Z1413,Z1413⟩,⟨(R Z2268 u60 60),Z6965,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),(R (R Z5557 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1628 u64 64),Z6438,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z329,(R (R Z4882 u39 39) u103 103),Z329,Z329⟩,⟨Z1180,(R (R Z5727 u39 39) u103 103),Z1180,Z1180⟩,⟨(R Z1865 u108 108),Z6676,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2853 56),Z7498,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z495,(R (R Z5100 u62 62) u126 126),Z495,Z495⟩,⟨Z1335,(R Z6008 u68 68),Z1335,Z1335⟩,⟨Z2136,(R Z6813 u68 68),Z2136,Z2136⟩,⟨(R u128 Z3300 128),Z7694,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5283 u62 62) u126 126),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z6254,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),Z7110,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3613⟩⟩,⟨⟨⟨Z163,Z4756,Z163,Z163⟩,⟨(R u93 Z1070 93),Z5602,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z6498,Z1750,Z1750⟩,⟨(R u113 Z2603 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z359,Z4953,Z359,Z359⟩,⟨(R u20 Z1202 20),(R (R Z5777 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1940,(R Z6739 u68 68),Z1940,Z1940⟩,⟨(R u124 Z2975 124),Z7568,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z511,Z5137,Z511,Z511⟩,⟨Z1357,Z6058,Z1357,Z1357⟩,⟨(R Z2186 u108 108),(R Z6834 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3337,Z7755,Z3337,Z3337⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5429 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5474,Z927,Z927⟩,⟨(R u93 Z1529 93),Z6356,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z4819,Z270,Z270⟩,⟨Z1127,(R (R Z5661 u62 62) u126 126),Z1127,Z1127⟩,⟨(R (R Z1814 u97 97) u103 103),Z6554,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z5002,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1229,(R (R Z5852 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1975,(R (R (R Z6779 u16 16) u68 68) u80 80),Z1975,Z1975⟩,⟨(R u124 Z3034 124),Z7621,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z556,Z5182,Z556,Z556⟩,⟨Z1395,(R Z6142 u108 108),Z1395,Z1395⟩,⟨Z2243,(R Z6870 u68 68),Z2243,Z2243⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5524 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1580 93),Z6410,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z7341,Z2522,Z2522⟩⟩,⟨⟨Z292,Z4859,Z292,Z292⟩,⟨Z1154,Z5697,Z1154,Z1154⟩,⟨Z1831,(R Z6632 u108 108),Z1831,Z1831⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7474 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z476,(R (R Z5040 u62 62) u126 126),Z476,Z476⟩,⟨(R u93 Z1293 93),(R Z5984 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2078 u103 103),(R (R Z6799 u68 68) u108 108),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7660 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z579,(R (R Z5256 u62 62) u126 126),Z579,Z579⟩,⟨(R u20 Z1418 20),Z6210,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2306 45),Z7022,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4734,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1004 20),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6452,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,(R (R Z4903 u62 62) u126 126),Z340,Z340⟩,⟨Z1186,(R (R Z5741 u62 62) u126 126),Z1186,Z1186⟩,⟨(R (R Z1869 u68 68) u108 108),Z6694,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7507,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z499,Z5109,Z499,Z499⟩,⟨Z1343,(R Z6018 u68 68),Z1343,Z1343⟩,⟨Z2156,(R Z6819 u68 68),Z2156,Z2156⟩,⟨Z3318,(R Z7713 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5291 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1458 124),Z6272,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),Z7120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4766 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5608,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,(R Z6508 u108 108),Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,Z4960,Z366,Z366⟩,⟨(R u20 Z1206 20),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1951,(R Z6750 u68 68),Z1951,Z1951⟩,⟨(R u124 Z2988 124),Z7572,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z522,Z5147,Z522,Z522⟩,⟨Z1364,(R Z6074 u108 108),Z1364,Z1364⟩,⟨Z2197,(R (R Z6841 u68 68) u108 108),Z2197,Z2197⟩,⟨Z3355,Z7783,Z3355,Z3355⟩⟩,⟨⟨(R Z747 u16 16),Z5437,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3769,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5482 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1552 u126 126),Z6368,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u128 Z2475 128),Z7309,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z277,(R (R Z4830 u39 39) u103 103),Z277,Z277⟩,⟨Z1134,(R (R Z5670 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1819,Z6570,Z1819,Z1819⟩,⟨(R u56 Z2750 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5013 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1248 u84 84),(R Z5958 u68 68),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u56 Z2044 56),(R (R (R Z6783 u16 16) u68 68) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3051,(R Z7636 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z560,(R (R Z5220 u62 62) u126 126),Z560,Z560⟩,⟨Z1403,Z6158,Z1403,Z1403⟩,⟨Z2249,(R (R Z6932 u16 16) u80 80),Z2249,Z2249⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z992 20),(R (R Z5534 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1591 93),Z6418,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z7348,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z296,Z4867,Z296,Z296⟩,⟨Z1169,Z5711,Z1169,Z1169⟩,⟨Z1835,(R Z6642 u108 108),Z1835,Z1835⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7484 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z482,Z5061,Z482,Z482⟩,⟨Z1321,(R Z5992 u68 68),Z1321,Z1321⟩,⟨(R Z2082 u120 120),(R Z6804 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3234 u64 64),Z7665,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5260 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1425,Z6222,Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1008 20),(R (R Z5575 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u128 Z1650 128),Z6464,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2577 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4914,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1194,Z5754,Z1194,Z1194⟩,⟨(R u109 Z1917 109),(R Z6720 u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2928 113),Z7517,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z503,(R (R Z5119 u39 39) u103 103),Z503,Z503⟩,⟨Z1348,Z6030,Z1348,Z1348⟩,⟨Z2171,(R Z6823 u68 68),Z2171,Z2171⟩,⟨Z3323,Z7736,Z3323,Z3323⟩⟩,⟨⟨Z671,Z5302,Z671,Z671⟩,⟨(R u29 Z1474 29),Z6286,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,Z5619,Z1098,Z1098⟩,⟨(R Z1761 u97 97),Z6518,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z376,(R (R Z4971 u39 39) u103 103),Z376,Z376⟩,⟨(R u56 Z1210 56),Z5806,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1960,(R (R Z6757 u68 68) u108 108),Z1960,Z1960⟩,⟨Z3012,(R Z7581 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z541,Z5151,Z541,Z541⟩,⟨Z1376,Z6086,Z1376,Z1376⟩,⟨Z2212,(R (R Z6849 u68 68) u108 108),Z2212,Z2212⟩,⟨Z3375,(R Z7798 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z768,Z5447,Z768,Z768⟩,⟨(R u93 Z1497 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z7259,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z941 20),Z5493,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1556 29),Z6386,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7320,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z284,Z4838,Z284,Z284⟩,⟨Z1140,Z5679,Z1140,Z1140⟩,⟨Z1823,Z6584,Z1823,Z1823⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7463 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5021 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5968 u68 68),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2048,(R (R (R Z6787 u16 16) u68 68) u80 80),Z2048,Z2048⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7643,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z564,(R (R Z5233 u62 62) u126 126),Z564,Z564⟩,⟨Z1409,Z6182,Z1409,Z1409⟩,⟨Z2257,(R (R Z6937 u16 16) u80 80),Z2257,Z2257⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z996 20),(R (R Z5543 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1595 93),Z6428,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z7383,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,(R (R Z4876 u39 39) u103 103),Z300,Z300⟩,⟨Z1173,(R (R Z5723 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1845,Z6660,Z1845,Z1845⟩,⟨(R u56 Z2846 56),Z7491,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z488,Z5089,Z488,Z488⟩,⟨Z1328,(R Z6000 u68 68),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R Z6809 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 Z3246 128),(R Z7671 u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5269 u39 39) u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1442,Z6238,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z7089,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4745,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u29 Z1044 29),Z5587,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1734 u33 33),Z6478,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2589 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z353,Z4926,Z353,Z353⟩,⟨Z1198,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z1198,Z1198⟩,⟨Z1931,(R Z6734 u68 68),Z1931,Z1931⟩,⟨Z2942,Z7552,Z2942,Z2942⟩⟩,⟨⟨Z507,Z5127,Z507,Z507⟩,⟨Z1353,(R (R Z6044 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2182,(R Z6830 u68 68),Z2182,Z2182⟩,⟨Z3327,(R Z7748 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z696,(R (R Z5423 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1485 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3639⟩⟩,⟨⟨⟨Z255,Z4800,Z255,Z255⟩,⟨Z1114,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),Z1114,Z1114⟩,⟨(R (R Z1787 u33 33) u39 39),Z6526,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u124 Z2668 124),(R (R Z7442 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z382,(R (R Z4983 u39 39) u103 103),Z382,Z382⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1964,(R Z6766 u68 68),Z1964,Z1964⟩,⟨(R Z3023 u60 60),(R Z7590 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z545,(R (R Z5163 u62 62) u126 126),Z545,Z545⟩,⟨Z1383,(R (R Z6112 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2233,(R (R Z6856 u68 68) u108 108),Z2233,Z2233⟩,⟨Z3399,(R Z7818 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5456 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3760,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z901,Z5464,Z901,Z901⟩,⟨(R u29 Z1508 29),Z6350,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),(R (R Z7299 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z265,Z4815,Z265,Z265⟩,⟨Z1121,Z5654,Z1121,Z1121⟩,⟨Z1811,Z6546,Z1811,Z1811⟩,⟨(R u113 Z2713 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4995,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1972,(R (R Z6772 u68 68) u108 108),Z1972,Z1972⟩,⟨(R u124 Z3031 124),(R Z7614 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z551,(R (R Z5176 u62 62) u126 126),Z551,Z551⟩,⟨Z1392,Z6130,Z1392,Z1392⟩,⟨(R Z2239 u108 108),(R (R Z6865 u68 68) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5515,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u29 Z1567 29),Z6404,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z7334,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,(R (R Z4851 u39 39) u103 103),Z289,Z289⟩,⟨Z1146,(R (R Z5691 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1828,Z6606,Z1828,Z1828⟩,⟨(R u56 Z2796 56),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z471,(R (R Z5031 u39 39) u103 103),Z471,Z471⟩,⟨(R u93 Z1286 93),(R Z5978 u68 68),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2071,(R Z6795 u68 68),Z2071,Z2071⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7653 u108 108),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z573,Z5246,Z573,Z573⟩,⟨Z1414,Z6194,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6971,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1001 20),(R (R Z5559 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6440,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,(R (R Z4887 u62 62) u126 126),Z331,Z331⟩,⟨Z1181,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1181,Z1181⟩,⟨(R (R Z1866 u68 68) u108 108),Z6680,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 Z2856 56),Z7501,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z496,Z5101,Z496,Z496⟩,⟨Z1336,(R Z6012 u68 68),Z1336,Z1336⟩,⟨Z2150,(R Z6815 u68 68),Z2150,Z2150⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7698 u108 108),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5285 u39 39) u103 103),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1451,Z6258,Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R Z7111 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614⟩⟩,⟨⟨⟨Z194,Z4757,Z194,Z194⟩,⟨(R u93 Z1076 93),Z5603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z6500,Z1751,Z1751⟩,⟨(R u113 Z2604 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z360,Z4955,Z360,Z360⟩,⟨Z1203,(R (R Z5788 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1943,(R (R Z6741 u68 68) u108 108),Z1943,Z1943⟩,⟨(R u124 Z2976 124),Z7569,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z512,(R (R Z5140 u39 39) u103 103),Z512,Z512⟩,⟨Z1358,Z6062,Z1358,Z1358⟩,⟨Z2187,(R Z6836 u68 68),Z2187,Z2187⟩,⟨Z3339,(R Z7777 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z722,Z5431,Z722,Z722⟩,⟨(R u93 Z1490 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,Z5475,Z929,Z929⟩,⟨(R u93 Z1531 93),Z6358,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z272,(R (R Z4824 u62 62) u126 126),Z272,Z272⟩,⟨Z1128,Z5662,Z1128,Z1128⟩,⟨(R Z1815 u97 97),Z6556,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2726 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z5004 u39 39) u103 103),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1230,(R (R Z5862 u62 62) u126 126),Z1230,Z1230⟩,⟨Z1976,(R (R (R Z6780 u16 16) u68 68) u80 80),Z1976,Z1976⟩,⟨(R u124 Z3035 124),Z7633,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z557,(R (R Z5192 u62 62) u126 126),Z557,Z557⟩,⟨Z1396,Z6146,Z1396,Z1396⟩,⟨Z2244,(R Z6871 u68 68),Z2244,Z2244⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z988 u81 81),Z5525,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1581 93),Z6412,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z7344,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z293,(R (R Z4860 u39 39) u103 103),Z293,Z293⟩,⟨Z1155,(R (R Z5707 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1832,(R Z6636 u108 108),Z1832,Z1832⟩,⟨(R Z2835 u120 120),(R (R Z7475 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z478,(R (R Z5045 u62 62) u126 126),Z478,Z478⟩,⟨(R Z1304 u81 81),(R Z5986 u68 68),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6800 u68 68),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7661,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z580,Z5257,Z580,Z580⟩,⟨Z1419,Z6212,Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4736,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1005 20),(R (R Z5565 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1637,Z6456,Z1637,Z1637⟩,⟨(R u113 Z2558 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z4904,Z343,Z343⟩,⟨Z1190,Z5742,Z1190,Z1190⟩,⟨(R (R Z1870 u68 68) u108 108),Z6696,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7512,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z500,(R (R Z5113 u62 62) u126 126),Z500,Z500⟩,⟨Z1344,(R Z6020 u68 68),Z1344,Z1344⟩,⟨Z2158,(R Z6820 u68 68),Z2158,Z2158⟩,⟨Z3319,(R Z7715 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5292,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1460 u84 84),Z6276,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2329,(R Z7130 u108 108),Z2329,Z2329⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,Z6510,Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z369,(R (R Z4964 u62 62) u126 126),Z369,Z369⟩,⟨(R u20 Z1207 20),(R (R Z5795 u39 39) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1954,(R Z6752 u68 68),Z1954,Z1954⟩,⟨Z2992,Z7576,Z2992,Z2992⟩⟩,⟨⟨Z524,Z5148,Z524,Z524⟩,⟨Z1368,Z6078,Z1368,Z1368⟩,⟨Z2198,(R Z6842 u68 68),Z2198,Z2198⟩,⟨Z3359,Z7785,Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5441 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z7227,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1553,(R Z6374 u108 108),Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7313 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z281,Z4831,Z281,Z281⟩,⟨Z1135,Z5671,Z1135,Z1135⟩,⟨Z1820,(R Z6574 u108 108),Z1820,Z1820⟩,⟨Z2770,(R (R Z7459 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z5014,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5962 u68 68),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2045,(R (R (R Z6784 u16 16) u68 68) u80 80),Z2045,Z2045⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7637,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z561,Z5221,Z561,Z561⟩,⟨Z1406,Z6162,Z1406,Z1406⟩,⟨Z2251,(R (R Z6934 u16 16) u80 80),Z2251,Z2251⟩,Z3467⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3866,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z993 20),Z5536,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1592 93),(R Z6422 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z7363 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,(R (R Z4868 u39 39) u103 103),Z297,Z297⟩,⟨Z1170,Z5716,Z1170,Z1170⟩,⟨Z1836,(R Z6646 u108 108),Z1836,Z1836⟩,⟨(R u56 Z2841 56),(R (R Z7486 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z483,(R (R Z5065 u39 39) u103 103),Z483,Z483⟩,⟨Z1322,(R Z5994 u68 68),Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R Z6806 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3235 u64 64),(R Z7667 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z5261,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u20 Z1427 20),Z6226,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2316 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4742,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1009 20),Z5576,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1653 u80 80),Z6470,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2578 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4919 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1195,(R (R Z5761 u39 39) u103 103),Z1195,Z1195⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6724 u68 68) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2933 113),Z7519,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z5121,Z504,Z504⟩,⟨Z1349,Z6034,Z1349,Z1349⟩,⟨Z2172,(R Z6824 u68 68),Z2172,Z2172⟩,⟨Z3324,Z7737,Z3324,Z3324⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5305 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z7176,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3633⟩⟩,⟨⟨⟨Z244,(R (R Z4776 u39 39) u103 103),Z244,Z244⟩,⟨Z1107,(R (R Z5623 u62 62) u126 126),Z1107,Z1107⟩,⟨(R Z1762 u97 97),Z6520,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2628,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4977 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1211 56),(R (R Z5809 u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1961,(R Z6758 u68 68),Z1961,Z1961⟩,⟨Z3018,Z7582,Z3018,Z3018⟩⟩,⟨⟨Z542,(R (R Z5155 u62 62) u126 126),Z542,Z542⟩,⟨Z1380,Z6090,Z1380,Z1380⟩,⟨Z2229,(R Z6850 u68 68),Z2229,Z2229⟩,⟨Z3385,Z7803,Z3385,Z3385⟩⟩,⟨⟨(R Z771 u80 80),Z5448,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),(R Z7265 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z962 u17 17),(R (R Z5497 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1557 29),Z6390,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z7326,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,(R (R Z4841 u39 39) u103 103),Z285,Z285⟩,⟨Z1142,(R (R Z5680 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1824,Z6586,Z1824,Z1824⟩,⟨(R Z2783 u120 120),(R (R Z7464 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z455,Z5022,Z455,Z455⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5970 u16 16) u68 68) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3087 124),(R Z7645 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z565,Z5234,Z565,Z565⟩,⟨Z1410,Z6186,Z1410,Z1410⟩,⟨Z2260,(R (R Z6938 u16 16) u80 80),Z2260,Z2260⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z997 20),(R (R Z5551 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1604,Z6432,Z1604,Z1604⟩,⟨(R u113 Z2550 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,(R (R Z4877 u39 39) u103 103),Z308,Z308⟩,⟨Z1175,Z5724,Z1175,Z1175⟩,⟨Z1847,Z6664,Z1847,Z1847⟩,⟨(R u56 Z2847 56),(R Z7494 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z489,Z5090,Z489,Z489⟩,⟨Z1329,(R (R Z6002 u68 68) u108 108),Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R Z6810 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3263,Z7673,Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5275 u62 62) u126 126),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1443 124),Z6240,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z7095,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3594⟩⟩,⟨⟨⟨Z159,(R (R Z4749 u62 62) u126 126),Z159,Z159⟩,⟨(R u29 Z1050 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1735 u33 33),Z6480,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2590 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,(R (R Z4929 u39 39) u103 103),Z354,Z354⟩,⟨Z1199,(R (R Z5767 u39 39) u103 103),Z1199,Z1199⟩,⟨Z1934,(R Z6735 u68 68),Z1934,Z1934⟩,⟨Z2946,Z7554,Z2946,Z2946⟩⟩,⟨⟨Z508,(R (R Z5130 u39 39) u103 103),Z508,Z508⟩,⟨Z1354,Z6046,Z1354,Z1354⟩,⟨(R Z2183 u108 108),(R Z6831 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3328,(R Z7749 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z718 u80 80),Z5424,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3641⟩⟩,⟨⟨⟨Z261,Z4802,Z261,Z261⟩,⟨Z1116,(R (R Z5631 u39 39) u103 103),Z1116,Z1116⟩,⟨(R (R Z1788 u33 33) u39 39),Z6528,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7444 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z383,Z4984,Z383,Z383⟩,⟨Z1215,(R (R Z5822 u39 39) u103 103),Z1215,Z1215⟩,⟨Z1966,(R Z6767 u68 68),Z1966,Z1966⟩,⟨(R Z3024 u60 60),(R Z7598 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z546,(R (R Z5165 u39 39) u103 103),Z546,Z546⟩,⟨Z1388,Z6114,Z1388,Z1388⟩,⟨Z2235,(R Z6857 u68 68),Z2235,Z2235⟩,⟨Z3417,(R Z7819 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z776,Z5457,Z776,Z776⟩,⟨(R u29 Z1502 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32628 ok32628)
