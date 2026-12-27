import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s29846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743041) (lf 130850474541064) (lf 57349)) (node (lf 15369347237) (lf 13422362691) (lf 15369347237) (lf 15369347237)) (node (lf 8523341855) (lf 131951999451166) (lf 8523341855) (lf 8523341855)) (node (lf 794705) (lf 1130484879725854732) (lf 794705) (lf 794705))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7674728318260832927758) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 6715389545532692463640) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 7379517380278345973806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1130533258909286422) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 3441021) (lf 8707745999584586399782) (lf 117108257235091)) (node (lf 31339638579237) (lf 7084261378811794538524) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 8855337975369133785142) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735787) (lf 936856485035114564) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 204809) (lf 1144001175226966046) (lf 1098992666878574672) (lf 204809)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054145536024) (lf 8855401037858544992332) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16443547829) (lf 936826793187459080) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 3260681) (lf 738667313292935180) (lf 1335435)) (node (lf 15503515783) (lf 15033720928) (lf 15503515783) (lf 15503515783)) (node (lf 70922862534705) (lf 9372080983420424912926) (lf 70922862534705) (lf 70922862534705)) (node (lf 106994141370981130044981282) (lf 85221547442188) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891447050372) (lf 3162439) (lf 7674521155976508391444) (lf 918828891447050372)) (node (lf 131403519221931) (lf 8855220865286147522584) (lf 131403519221931) (lf 131403519221931)) (node (lf 4899512329) (lf 7896125293534955274286) (lf 4899512329) (lf 4899512329)) (node (lf 16175145191) (lf 1130504672680280102) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230220957683957892) (lf 810737553325326360) (lf 8560181059691454447664) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 8855211860285916020764) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 109964048269376) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 1130534361642156102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1286173) (lf 864786796906020910) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 7379481342685233922078) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 139653010145376) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 882795691481792520) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 7674728317161321299980) (lf 10000375941)) (node (lf 127555161342116) (lf 1144031961552699459) (lf 127555161342116) (lf 127555161342116)) (node (lf 1630403) (lf 105564659515436) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1130531059349127182) (lf 1876069) (lf 1876069))) (node (node (lf 122893) (lf 3391835) (lf 9076590800270807924758) (lf 122893)) (node (lf 35737416622125) (lf 9297978751853001097240) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 7379517383576880857140) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1130504673351368752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171548823) (lf 734173611149213724) (lf 9076861034940148318264) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 9297969746852769595420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 8265096213702441074752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107241) (lf 1130538761970434152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999886538786652302) (lf 963869282075697204) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150015983770) (lf 9371756724247253647390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 85222083428360) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 882806686598234120) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 1098955283483230220) (lf 10134610055)) (node (lf 59926672416805) (lf 8264843990133075312664) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 131952938975276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 936833944576983060) (lf 15906676933) (lf 15906676933))) (node (node (lf 663601) (lf 3408241) (lf 7674638258362913259556) (lf 663601)) (node (lf 16174686381) (lf 116558433779736) (lf 16174686381) (lf 16174686381)) (node (lf 121510062301381) (lf 138550545711156) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091565) (lf 96765613572123) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1677910037) (lf 810734798842003486) (lf 1062957272789778500) (lf 1677910037)) (node (lf 1515577) (lf 9298059818845317169180) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 139651399532616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 134149009473563) (lf 16443662515) (lf 16443662515))) (node (node (lf 532505) (lf 918839882200670272) (lf 532505) (lf 532505)) (node (lf 12685058205) (lf 9298023791147809767454) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 138002668584968) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 1107994367903711240) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 70926889394241) (lf 8707502790911056789516) (lf 155659)) (node (lf 99517413499013) (lf 963880284506996808) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 8265096195010743402526) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 1130504670935449612) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5167620109) (lf 3506491) (lf 882783600880680974) (lf 5167620109)) (node (lf 8707709976289488486540) (lf 94568200896536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 7896026214343152943150) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 85222218530838) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339658901) (lf 3359103) (lf 8707908129171172032550) (lf 99516339658901)) (node (lf 31339638464533) (lf 7895918118056491204636) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 8855355989767643299894) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 1130533261996294212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101165338640532) (lf 864785697394393132) (lf 1108013060272865384) (lf 101165338640532)) (node (lf 1515701) (lf 6420241643651337650206) (lf 1515701) (lf 1515701)) (node (lf 1007709) (lf 9371954907919625748556) (lf 1007709) (lf 1007709)) (node (lf 69826975031351) (lf 675621309442588680) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 6789194529629104635916) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 16107044931) (lf 11879637157) (lf 11879637157)) (node (lf 106115557171377) (lf 8264925065921484406828) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 738675560569667598) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3342663) (lf 891794098670321684) (lf 1171471)) (node (lf 131403519221903) (lf 7084360455804573614104) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874249) (lf 123156980039726) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1130517866820010022) (lf 15638241481) (lf 15638241481))) (node (node (lf 30238650343447) (lf 918823944382414872) (lf 8707800048277673082928) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 7084333436405832597532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241820741) (lf 112163071557696) (lf 6241820741) (lf 6241820741)) (node (lf 70926084202545) (lf 1062963871671484496) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121506572181645) (lf 13087653934) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548459) (lf 7895990176750040891422) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 9371909876321398472788) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 1098968476816801800) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 891789700623810572) (lf 13221666949)) (node (lf 3154485291) (lf 1144046257687216240) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 9298023798844391161900) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130534357884059662) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435940873) (lf 3514795) (lf 882787998927192086) (lf 5435940873)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388872717) (lf 8265006135112823734324) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1130512369932877872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488019) (lf 864780749122306076) (lf 7674737355146901635140) (lf 100615985488019)) (node (lf 105015777091751) (lf 7379562406379015110684) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 8855401031261475225664) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 1099008061853302892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080612377) (lf 1144013269854871604) (lf 2080612377) (lf 2080612377)) (node (lf 8389140541) (lf 7822239229252087496734) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 90170355646472) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 101163660148744) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3440943) (lf 7674584203072756809742) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 6346391613663047041048) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 8855392013067104190508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130533258775068692) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3277173) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 1466419) (lf 138548666662936) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 8855446060660679245876) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1130512370469748792) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677910025) (lf 918823944785068062) (lf 8707908146763358076998) (lf 1677910025)) (node (lf 35737953542169) (lf 9298077833243826683932) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 9298122893429356281928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 639588113840177160) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 954868685058244672) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 9298059819944828796958) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 138004547862536) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 1071971067906097160) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8707529812508821061644) (lf 1204357)) (node (lf 10847144912193109418018) (lf 1144024269602144328) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819226783) (lf 8855401012569777553438) (lf 12819226783) (lf 12819226783)) (node (lf 15101296848) (lf 1130517865075179532) (lf 15101296848) (lf 15101296848))) (node (node (lf 95118293049483) (lf 3408193) (lf 9002947934765865107470) (lf 95118293049483)) (node (lf 26941189316623) (lf 9371720692151699734552) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453641) (lf 7896071250339426730030) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 936838892849070116) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3473791) (lf 8560118009296671146032) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 9371657643955939688476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131955422757064) (lf 138550679928886) (lf 131955422757064) (lf 131955422757064)) (node (lf 9372026984762366017710) (lf 107760730013723) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12349284502) (lf 1008900885470511148) (lf 1108015259296120940) (lf 12349284502)) (node (lf 12953526425) (lf 7895981169550786134046) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 138552693194836) (lf 614427) (lf 614427)) (node (lf 13798700558169410289718) (lf 81372450553864) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 8560081960708442816524) (lf 2483101701)) (node (lf 15637815463) (lf 963886874261880899) (lf 15637815463) (lf 15637815463)) (node (lf 106115624304816) (lf 7527082324569524437036) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 1130500273023090702) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3490125) (lf 9076861015148939018260) (lf 96217938911367)) (node (lf 131403384938639) (lf 7822230218754297856024) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035271) (lf 8265096203806836424750) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 1130534359494672422) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447049751) (lf 954852741401444376) (lf 9076861030542101807152) (lf 47832447049751)) (node (lf 31339772796967) (lf 8264925057125391384604) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 9298077853035035983936) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186193) (lf 1130537660848177232) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 990895282651873420) (lf 1080971124630487086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564843) (lf 9371729702649489375262) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 9298240000213807661152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577798329) (lf 1062940778772611080) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 9002947933666353479692) (lf 1543577607)) (node (lf 15772000427) (lf 6420169582758764707864) (lf 15772000427) (lf 15772000427)) (node (lf 97926090784102505085681668) (lf 7896107278036934131756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549))) (node (node (lf 106505) (lf 3211625) (lf 8707908120375079010326) (lf 106505)) (node (lf 7583834161) (lf 7822320290746845429784) (lf 7583834161) (lf 7583834161)) (node (lf 100344827885064449117683724) (lf 7896107282434980642868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873101) (lf 1130531061630828592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782210711) (lf 1008895937198424092) (lf 891820486949388356) (lf 118209782210711)) (node (lf 135801968418967) (lf 8265006121918684200988) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 9298239982621621616704) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 1108015258960576620) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6509813785) (lf 12214362166) (lf 6509813785) (lf 6509813785)) (node (lf 4094009373) (lf 9371765731446508404766) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 138000520839176) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419772) (lf 1062957271447273480) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9740205143286557491204) (lf 3391797) (lf 7674638246268285353998) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 7526983234382605828120) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 9298167914032467279916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1130494776001740822) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 3309943) (lf 8781587017975575740452) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 8855446045267516456984) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 9372026952319524274228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 1062950677531951160) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677910025) (lf 954849988058832926) (lf 1098987169320435782) (lf 1677910025)) (node (lf 106115288719541) (lf 123155772080156) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272585) (lf 116561923440716) (lf 6510272585) (lf 6510272585)) (node (lf 13724936101521842143284) (lf 891789696731021320) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 7896125284738862252062) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 138005084798984) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 1062977062656868360) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 675616918509633548) (lf 1204359)) (node (lf 11745419399) (lf 1144026463994478659) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 9298167906335885885470) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 1130533258238197772) (lf 827459) (lf 827459))) (node (node (lf 112711552835717) (lf 3178821) (lf 9076861011850404134926) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 7527055291976643887128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416069) (lf 109962840309806) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960349040712) (lf 90170356400164) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6641530511650192507012) (lf 734173610880778264) (lf 7305793455477668479024) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 9371909859828724056118) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 1044943975603830854) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1286299) (lf 1144008874291871788) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 9371720695450234617886) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 138552827412566) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 936831191234035720) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 7674674273965792755724) (lf 4630618117)) (node (lf 15637880997) (lf 1135023665269669972) (lf 15637880997) (lf 15637880997)) (node (lf 581699) (lf 7379517379178834346028) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130511268139532302) (lf 1925283) (lf 1925283))) (node (node (lf 95668115988618) (lf 3211609) (lf 738672810851074070) (lf 95668115988618)) (node (lf 8781505959783715651726) (lf 7527091320773662916632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 127557309112518) (lf 8855446057362144362542) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 137999850405926) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 1080953530968047640) (lf 8707746009480191049784) (lf 100615582834835)) (node (lf 65424767508503) (lf 98966515908636) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 123158187999296) (lf 134705007206597) (lf 134705007206597)) (node (lf 111225898279995991999184944) (lf 1062977065811017832) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86441664369572064459407374) (lf 900818892459933748) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 7896017198347805163550) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 85221546491912) (lf 8389402717) (lf 8389402717)) (node (lf 16510779576) (lf 936845484885409800) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 1044912087954685964) (lf 4764852231)) (node (lf 1417261) (lf 7379400274593406222360) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 7896125292435443646508) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1130504671472320532) (lf 16443580645) (lf 16443580645))) (node (node (lf 663565) (lf 3244397) (lf 1098960781041369110) (lf 663565)) (node (lf 12953460911) (lf 7822338305145354944536) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082829) (lf 8855355988668131672116) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 1071953478740197424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7896026202252887867526) (lf 1144000075715338268) (lf 8707908145663846449220) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 7527172387765978988572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 117661166649416) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085497268139327664) (lf 1130538762373087342) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 237593) (lf 900825489529700416) (lf 237593) (lf 237593)) (node (lf 12953559213) (lf 7822284265248361283614) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 138001863180296) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703836) (lf 1044943972181000200) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11476770955) (lf 3424567) (lf 792711608333107214) (lf 11476770955)) (node (lf 130304007577765) (lf 8264852997332330070040) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044231) (lf 98967723868206) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1130511268676403222) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 1044925282094219300) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 9372080980121890029592) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 9371810780636921724982) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 1130538758749208632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759285257) (lf 1080953531370700830) (lf 1044949471350030416) (lf 31337759285257)) (node (lf 12953526455) (lf 7896161312436369653788) (lf 12953526455) (lf 12953526455)) (node (lf 6510256153) (lf 139651667968076) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 1071933684510195720) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773348923200854310916) (lf 1080971125838446656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 9371864810638310735902) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 10402922504) (lf 1843297) (lf 1843297)) (node (lf 70927023841393) (lf 1071986461069115400) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 155653) (lf 70927023611969) (lf 134149009473544) (lf 155653)) (node (lf 12148056197) (lf 13423370312) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 138549069316126) (lf 12953575607) (lf 12953575607)) (node (lf 1056865) (lf 1130494775330652172) (lf 1056865) (lf 1056865))) (node (node (lf 1155085) (lf 3359035) (lf 8560172033800502018062) (lf 1155085)) (node (lf 6936768500368374268044) (lf 7084324427007554584600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 7527091332868290822190) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1130534358420930582) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626131) (lf 3473789) (lf 882796795020214310) (lf 99516339626131)) (node (lf 31339638579221) (lf 7526983236581629083676) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965257) (lf 9298059833138968330294) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090799) (lf 1044942876092203076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 466969) (lf 783720904101576748) (lf 9003074085033454960744) (lf 466969)) (node (lf 106115288703129) (lf 8855446047466539712540) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054011318296) (lf 9371909871923351961676) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 16443416757) (lf 1062927584632881160) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 3293449) (lf 6494001588452941152268) (lf 1597579)) (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575993) (lf 7379481350381815316524) (lf 8657575993) (lf 8657575993)) (node (lf 1892581) (lf 137998105575436) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453707914) (lf 3211591) (lf 675621316556144660) (lf 918828892453707914)) (node (lf 97318524477583) (lf 9297942723055982067736) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259970569) (lf 8265060175009817395246) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1130511269750145062) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957885309060) (lf 819738699561877528) (lf 9076689893756261417008) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 8265042170506912530496) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 1130537660177088582) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1946329101) (lf 900827139535339566) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558540946620442) (lf 7527055295275178770462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 138554572243056) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 891802890870751240) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 8560172032700990390284) (lf 11074117765)) (node (lf 127555698213028) (lf 1080987068958376032) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663171) (lf 7896071249239915102252) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1062934733740933134) (lf 7315726437) (lf 7315726437))) (node (node (lf 3288457229) (lf 3473755) (lf 792716006379618326) (lf 3288457229)) (node (lf 3288719405) (lf 7379562404179991855128) (lf 3288719405) (lf 3288719405)) (node (lf 1053954476615417994) (lf 8264961099116549947444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 882802294390292528) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834823) (lf 774708756574732316) (lf 1062950675720011832) (lf 100615582834823)) (node (lf 93696104730988573316399126) (lf 7379517370382741323804) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364884) (lf 8855392024062220468288) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107217) (lf 127553751744616) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 999903581552459926) (lf 1080962877555081268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 7084369466302363254814) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 137998641561608) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 891813885987192840) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 6493929531958414721038) (lf 11208351879)) (node (lf 59926403915789) (lf 8855139800492854706200) (lf 59926403915789) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 138550008840236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1130517865612050452) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3457393) (lf 7674674287159932289060) (lf 1204243)) (node (lf 132504104607917) (lf 117657945423896) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323589) (lf 139650057355316) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 96767426166832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13745439023113) (lf 864780749256523806) (lf 1098986069808808004) (lf 13745439023113)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 7896161336625625464904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 134150821511284) (lf 16577880275) (lf 16577880275))) (node (node (lf 794649) (lf 12886237248) (lf 794649) (lf 794649)) (node (lf 16980091061) (lf 9371810767442782191646) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 127553751547912) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 108860241657864) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926084087873) (lf 8781289767206029213708) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1080973874818842696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 8855392005370522796062) (lf 12819292335) (lf 12819292335)) (node (lf 15101313244) (lf 882790748511567884) (lf 15101313244) (lf 15101313244))) (node (node (lf 5167751181) (lf 3522875) (lf 8560226076996030562318) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 8264916047727113371672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 8264961095818015064110) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 137998776664086) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 3383707) (lf 1044926381605847078) (lf 117108525703317)) (node (lf 64325255864357) (lf 8264852999531353325596) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 9371864823832450269238) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485231) (lf 1130534361507938372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268885140) (lf 864785690951942188) (lf 9076870070726705397868) (lf 10268885140)) (node (lf 12416622745) (lf 6715389548831227346974) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 9372081008709192351820) (lf 761883) (lf 761883)) (node (lf 13798732086116386390102) (lf 828743699054886920) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1089541) (lf 3162391) (lf 7231916387398939181068) (lf 1089541)) (node (lf 12416508069) (lf 16912769148) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305118384) (lf 8855220876281263800364) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 747682759824424974) (lf 1876131) (lf 1876131))) (node (node (lf 3154239495) (lf 3375437) (lf 8707800032884510294036) (lf 3154239495)) (node (lf 96218744414351) (lf 7379508360984463310872) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047028745) (lf 131953073193006) (lf 7047028745) (lf 7047028745)) (node (lf 1908965) (lf 1130531060959739942) (lf 1908965) (lf 1908965))) (node (node (lf 47830836387863) (lf 918817891968114712) (lf 936845488106897456) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 7527055294175667142684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433477) (lf 7822338327135587500096) (lf 7852433477) (lf 7852433477)) (node (lf 70926084186217) (lf 1130533262801600592) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 846763051944411276) (lf 1008901984982138926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 8855446079352376918102) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 90168543707144) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 8560226075896518934540) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1144052854756982908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 55531042086981) (lf 9371810775139363586092) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1130538755930636302) (lf 7852630117) (lf 7852630117))) (node (node (lf 401423) (lf 3195235) (lf 891795198181949462) (lf 401423)) (node (lf 7583703087) (lf 9298023787849274884120) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 8855301945472603127860) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 936845489918836784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 864776894858919964) (lf 8560181070686570725444) (lf 118208171532435)) (node (lf 101717107859607) (lf 7527136358968959959068) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667591) (lf 8855446067257749012544) (lf 7986667591) (lf 7986667591)) (node (lf 132507191877809) (lf 1130537662727225452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253981) (lf 900819991971561526) (lf 253981) (lf 253981)) (node (lf 4094074925) (lf 8264961087021922041886) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 91269867290632) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 891820483057057800) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 7674593210272011567118) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 6420178589958019465240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3162487) (lf 891802894763343908) (lf 14161191059)) (node (lf 3691421747) (lf 139648178307096) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 936849887965347896) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825410071) (lf 918821190502998046) (lf 8781695123058330501190) (lf 3825410071)) (node (lf 1405154423445291032) (lf 9371864809538799108124) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510272597) (lf 8855446071655795523656) (lf 6510272597) (lf 6510272597)) (node (lf 68727329169461) (lf 747674506507681800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 319523) (lf 954868679756505152) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 9371846796239801221150) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 130852286480392) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186097745982) (lf 1098992666072973320) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 6493929530858903093260) (lf 1335429)) (node (lf 10847144907794593103878) (lf 13690830915) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325167) (lf 9298122870339612098590) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1130531059214909452) (lf 843877) (lf 843877))) (node (node (lf 112710479093899) (lf 3473729) (lf 9076734911060837531662) (lf 112710479093899)) (node (lf 61026184060967) (lf 6641611576436974796824) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028807) (lf 8265006131814288850990) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 1130517866685792292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626117) (lf 3506559) (lf 8707691961886615994416) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 6420241642551826022428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430988) (lf 139650191573046) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 138001863671876) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12349284500) (lf 1008913530458210348) (lf 12349284500) (lf 12349284500)) (node (lf 1515673) (lf 8264916051025648255006) (lf 1515673) (lf 1515673)) (node (lf 104576584825608356753915930) (lf 139652204838996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086115580952630) (lf 747680004065902600) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 8707655913298387664908) (lf 4630585349)) (node (lf 15637880999) (lf 1008922875703066708) (lf 15637880999) (lf 15637880999)) (node (lf 106115624272048) (lf 8264952087519248678956) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 828747553117241358) (lf 1892515) (lf 1892515))) (node (node (lf 783713206178758790) (lf 3375445) (lf 1062930884510711828) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 8264952076524132401176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 9371900848231422787630) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908937) (lf 1130537658029604902) (lf 1908937) (lf 1908937))) (node (node (lf 84023517438318590189256710) (lf 954846689523949592) (lf 1062946277673500720) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 9371729701549977747484) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 9371864829330008408128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084186161) (lf 1130538760359821392) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8117414155484147122316) (lf 1135002774548742190) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 7084360459103108497438) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 9372026976508780085344) (lf 1810525) (lf 1810525)) (node (lf 16443580601) (lf 91268055351304) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 9076734909961325903884) (lf 2617319431)) (node (lf 11745452171) (lf 6641530511643681980440) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 792714901499109396) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288440841) (lf 3260777) (lf 1044917585512824854) (lf 3288440841)) (node (lf 11879702701) (lf 8855337958876459368472) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 8265042163909842763828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 1062946279485440048) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6715326495144419672198) (lf 1008913529384468508) (lf 8560226106682844512324) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 8855301932278463594524) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 9372026958916594040896) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587536) (lf 1130538762238869612) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 532511) (lf 1080963977066709046) (lf 532511) (lf 532511)) (node (lf 8389107757) (lf 7379562407478526738462) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 101165472088072) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 1071964470836232200) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1138699) (lf 3424565) (lf 8560081961807954444302) (lf 1138699)) (node (lf 130303739125901) (lf 86871619387416) (lf 130303739125901) (lf 130303739125901)) (node (lf 127008023060679) (lf 9371954890327439704108) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 792718756635082774) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3342711) (lf 9002947946860493013028) (lf 1220629)) (node (lf 12282405043) (lf 9298167903037351002136) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 9372080995515052818484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 1130533261190987832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410071) (lf 963857187447791646) (lf 1107994368575193158) (lf 3825410071)) (node (lf 12416639157) (lf 131951865233436) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 123158993305676) (lf 6510272537) (lf 6510272537)) (node (lf 16980549875) (lf 936825693675814920) (lf 16980549875) (lf 16980549875))) (node (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 8265060166213724373022) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 135250333057032) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443547838) (lf 1071984262045827080) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 6493992581253686394892) (lf 1335431)) (node (lf 15503581351) (lf 14228414548) (lf 15503581351) (lf 15503581351)) (node (lf 8657575999) (lf 9371954882630858309662) (lf 8657575999) (lf 8657575999)) (node (lf 827427) (lf 1130534357749841932) (lf 827427) (lf 827427))) (node (node (lf 112711552966797) (lf 3195205) (lf 1062927585975828494) (lf 112711552966797)) (node (lf 91277957943850287122169894) (lf 95667712540696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874309) (lf 7896107279136445759534) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 137999716188196) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822122132367603810436) (lf 711652308504789016) (lf 8707746005082144538672) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 8855446061760190873654) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1130531063107223622) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 1144008871808360492) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 6641611579735509680158) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 139652339056726) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1062931982679457800) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 8707691942095406694412) (lf 2483200005)) (node (lf 15637881009) (lf 1144030864524427348) (lf 15637881009) (lf 15637881009)) (node (lf 614467) (lf 8264961094718503436332) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 891797947900542990) (lf 1990851) (lf 1990851))) (node (node (lf 95668115988614) (lf 3277145) (lf 7305658333195195957270) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 100065759117336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127557309112516) (lf 9298167915131978907694) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726059) (lf 828759092217905179) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879251) (lf 1134996726496591896) (lf 8781532985775163473976) (lf 118207768879251)) (node (lf 65424633258023) (lf 7896017197248293535772) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 131954281152576) (lf 121510330671253) (lf 121510330671253)) (node (lf 111225898279995991998988336) (lf 1130533264412213352) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 105014031999119) (lf 918833290969448500) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 8264952079822667284510) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 137998104625160) (lf 6510321693) (lf 6510321693)) (node (lf 135256306679992) (lf 1044931877552914440) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 9003074034455920082956) (lf 2617434119)) (node (lf 24741897609229) (lf 7526974227183351070744) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 8265060173910305767468) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 882790749048438804) (lf 15638241477) (lf 15638241477))) (node (node (lf 401417) (lf 3162479) (lf 1107967980296126486) (lf 401417)) (node (lf 16174686383) (lf 7896125281440327368728) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871749) (lf 9298077846437966217268) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 1130534360165761072) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551489900678) (lf 774708756708950046) (lf 1044942874280263748) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 109961632350236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 123158724870216) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986913395) (lf 130850474541083) (lf 7986913395) (lf 7986913395))) (node (node (lf 6509797401) (lf 900825483422752832) (lf 6509797401) (lf 6509797401)) (node (lf 12953559197) (lf 7896071241543333707806) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 108862053597192) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 1062958370958917640) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13624254603) (lf 3473719) (lf 7674674275065304383502) (lf 13624254603)) (node (lf 103915728511117) (lf 8855148807692109463576) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789314) (lf 8264952088618760306734) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1130512368188047382) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 9076861023945032040484) (lf 83418980840616371656237060)) (node (lf 16308953267) (lf 6346391615862070296604) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 7822320307239519846454) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 138001058365496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677893641) (lf 1134996726899245086) (lf 9076861048134287851600) (lf 1677893641)) (node (lf 12416639129) (lf 8265096193911231774748) (lf 12416639129) (lf 12416639129)) (node (lf 5704851481) (lf 7896161338824648720460) (lf 5704851481) (lf 5704851481)) (node (lf 16980549845) (lf 76974403977224) (lf 16980549845) (lf 16980549845))) (node (node (lf 10773348927598900822020) (lf 1135012670153392192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 116558836432926) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 8590942216) (lf 794719) (lf 794719)) (node (lf 70927023841377) (lf 1099008059235991560) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 286725) (lf 70926889525345) (lf 135248521117704) (lf 286725)) (node (lf 15369412773) (lf 954873077803057219) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 139648580960286) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 792718755963994124) (lf 8657838161) (lf 8657838161))) (node (node (lf 3020005387) (lf 3391803) (lf 8707745986390446866446) (lf 3020005387)) (node (lf 8707709976289488486564) (lf 7379472332187444281368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 100067235512366) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1130537656955863062) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670547) (lf 3506557) (lf 7674737338654227218470) (lf 117108525670547)) (node (lf 64325255864371) (lf 86871887822876) (lf 64325255864371) (lf 64325255864371)) (node (lf 7584096337) (lf 7896125297933001785398) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735783) (lf 1130531062973005892) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825410057) (lf 810742501865848876) (lf 9076861061328427384936) (lf 3825410057)) (node (lf 12953526453) (lf 9298167905236374257692) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 8855446073854818779212) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 1071934784021839880) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335443) (lf 3326217) (lf 8707610877302113878028) (lf 1335443)) (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 8657575985) (lf 95669054717996) (lf 8657575985) (lf 8657575985)) (node (lf 1925349) (lf 698139315632504846) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980775231620) (lf 3260743) (lf 7674584206371291693076) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 9371729699350954491928) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047094345) (lf 116559910174766) (lf 7047094345) (lf 7047094345)) (node (lf 1908967) (lf 1130512369261789222) (lf 1908967) (lf 1908967))) (node (node (lf 1237015) (lf 864780748853870616) (lf 891809491833110576) (lf 1237015)) (node (lf 6936804533563976614036) (lf 9371720694350722990108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 8855337980866691924032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913489) (lf 1130538759688732742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85837127663780156267462668) (lf 11678277678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 95668115193886) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 139654083887216) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 936838887815544840) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8707745985290935238668) (lf 13221601413)) (node (lf 127555698294950) (lf 1135030264486920288) (lf 127555698294950) (lf 127555698294950)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1071934784021946382) (lf 7852597349) (lf 7852597349))) (node (node (lf 122889) (lf 3490139) (lf 8781478923887937257494) (lf 122889)) (node (lf 62125695688749) (lf 105563317338136) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679437) (lf 7527136372163099492404) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1130511270421233712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118207768879239) (lf 810737553593761820) (lf 1071957874974769208) (lf 118207768879239)) (node (lf 101717107957911) (lf 100066027552796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 9371900858127027437632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107185) (lf 138004279591016) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 999903581552459918) (lf 1135006073083625524) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 7527091324072197799966) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 85222217662472) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 936849882931986440) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 8781325797102559870990) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 9297861658262689251352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 139649520484396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1130531059751780372) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3482023) (lf 7674728330355460833316) (lf 1543675923)) (node (lf 16174817457) (lf 123155503644696) (lf 16174817457) (lf 16174817457)) (node (lf 114912724033677) (lf 8265105214304626065460) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 138000521494576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301653) (lf 864777994370547742) (lf 8560226107782356140102) (lf 31337759301653)) (node (lf 31339772813337) (lf 8265060165114212745244) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108003719927611542) (lf 8855392028460266979400) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880243) (lf 138005084897396) (lf 16577880243) (lf 16577880243))) (node (node (lf 6510092313) (lf 12885450816) (lf 6510092313) (lf 6510092313)) (node (lf 12684992669) (lf 109961766567966) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 138004279394312) (lf 8523604055) (lf 8523604055)) (node (lf 70927023792239) (lf 1044949469739221000) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 5534689831825006821388) (lf 1106053)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 9298113863140357341214) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 1130511268005314572) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217805837) (lf 3350935) (lf 8707800029585975410702) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 8855211858086892765208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416071) (lf 9371765740242601426990) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 792723704772952100) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 3408255) (lf 9076861025044543668262) (lf 99516071190661)) (node (lf 64325255864341) (lf 8855148809891132719132) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353737) (lf 123157516910646) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 1130537660042870852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101165338640532) (lf 954857684640227372) (lf 1071986462277091436) (lf 101165338640532)) (node (lf 12953526425) (lf 7527046288075924013086) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 123159530176596) (lf 778315) (lf 778315)) (node (lf 13798732086116386390070) (lf 936830091722391560) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 872488965) (lf 3277079) (lf 7305703363693911605260) (lf 872488965)) (node (lf 15637733541) (lf 16912449603) (lf 15637733541) (lf 15637733541)) (node (lf 869299194305118384) (lf 9371729710346070769708) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1130494775464869902) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 3391821) (lf 936830094944108564) (lf 3154370575)) (node (lf 131403384971407) (lf 7527082313574408159256) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614661) (lf 138550143057966) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 1062940781927301158) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447000599) (lf 10939990040) (lf 1044931879163985968) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 8265060184905422045248) (lf 5704818709) (lf 5704818709)) (node (lf 62129722695761) (lf 1071971070926241872) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 990878240020267148) (lf 1008913530592428078) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056381) (lf 8855220868584682405918) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 9298167937122211463254) (lf 2056395) (lf 2056395)) (node (lf 16577896681) (lf 882796790993436680) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1105927) (lf 3326245) (lf 8707800028486463782924) (lf 1105927)) (node (lf 11745468587) (lf 5829873772398985314328) (lf 11745468587) (lf 11745468587)) (node (lf 46734412128261) (lf 7527172396562072010796) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 85221681659918) (lf 7315693637) (lf 7315693637))) (node (node (lf 663567) (lf 3309923) (lf 8560226081394077073430) (lf 663567)) (node (lf 4362477613) (lf 9371810764144247308312) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947140) (lf 9298023803242437673012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 1130517867491098672) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488007) (lf 10940022812) (lf 8707755023276515573828) (lf 100615985488007)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839052823) (lf 9298167925027583557696) (lf 5839052823) (lf 5839052823)) (node (lf 132507057856721) (lf 1108015258624950299) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6509813789) (lf 900827140072210486) (lf 6509813789) (lf 6509813789)) (node (lf 4094074909) (lf 8855256897381701435422) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 137999849668616) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 936856480001851400) (lf 2072701) (lf 2072701)))) (node (node (node (lf 891803995751956615) (lf 3506479) (lf 8707610878401625505806) (lf 891803995751956615)) (node (lf 90673421238059478307602444) (lf 6641539518842936737816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736550504451858498) (lf 8855401020266358947884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 1130538756333289492) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3252619) (lf 8560226089090658467876) (lf 12013723795)) (node (lf 3557187603) (lf 8855392002071987912728) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 1130517868027969592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 204823) (lf 10940039198) (lf 1044943973791891526) (lf 204823)) (node (lf 1405158271937331224) (lf 116558702215196) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839167561) (lf 9298239987019668127816) (lf 5839167561) (lf 5839167561)) (node (lf 13724936101522781667380) (lf 792710503452475400) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 352291) (lf 963875879145463872) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 112160789856286) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 138004682096648) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 1107999865461932040) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 6789077436038792790028) (lf 1597573)) (node (lf 10847144912192639614982) (lf 954875276826345539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 9371909846634584522782) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 1062926485121359884) (lf 876645) (lf 876645))) (node (node (lf 95118293049477) (lf 3522881) (lf 936826796409225230) (lf 95118293049477)) (node (lf 61026184060943) (lf 6715398552731947221016) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528713) (lf 8855301942174068244526) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 1062939682415673380) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 3539327) (lf 9002839867066505691184) (lf 117108525670533)) (node (lf 101716973740181) (lf 7084324429206577840156) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430984) (lf 8265096208204882935862) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374702) (lf 936857584546742342) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 237595) (lf 1080958479508570156) (lf 237595) (lf 237595)) (node (lf 516157) (lf 8855211861385427648542) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 123159664394326) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 828744798566531080) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 9076590794773249785868) (lf 1409392645)) (node (lf 12416589989) (lf 1080980469741125716) (lf 12416589989) (lf 12416589989)) (node (lf 106115490054320) (lf 8855247897879028072492) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 1130504671069667342) (lf 1990891) (lf 1990891))) (node (node (lf 86871016292486) (lf 3424597) (lf 1098959681529741332) (lf 86871016292486)) (node (lf 8781505959783715651750) (lf 8855247886883911794712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114362699792580) (lf 8265105211006091182126) (lf 114362699792580) (lf 114362699792580)) (node (lf 1925227) (lf 1130538757541249062) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546404981246148614) (lf 963853888912908312) (lf 1071953476928258096) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 6715425576528734748700) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 116561118134336) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084153393) (lf 114359612211280) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1302559) (lf 1144009973803499566) (lf 1302559) (lf 1302559)) (node (lf 2056383) (lf 7527082316872943042590) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 9372081019704308629600) (lf 6510321749) (lf 6510321749)) (node (lf 16510779624) (lf 882802288551657480) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 936825696897597452) (lf 4764803079)) (node (lf 15772016811) (lf 6715317487938654404632) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 8855337969871575646252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 792718756500865044) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435924489) (lf 3309929) (lf 9076861016248450646038) (lf 5435924489)) (node (lf 106114751783085) (lf 9298059816646293913624) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 8855337974269622157364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 1130533260654116912) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7895918115861830975622) (lf 1080953531236483100) (lf 8707800059272789360708) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 9298023790048298139676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 9372081002112122585152) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 138004548026476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 794655) (lf 1135007172595253302) (lf 794655) (lf 794655)) (node (lf 8389107741) (lf 7527136360068471586846) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 138001057775624) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 107760730013704) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1006739467) (lf 3473717) (lf 8707655914397899292686) (lf 1006739467)) (node (lf 103915728511141) (lf 7822131139562495524888) (lf 103915728511141) (lf 103915728511141)) (node (lf 118210990497927) (lf 9298239971626505338924) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1130500273559961622) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 3449251) (lf 9076734923155465437220) (lf 46732801187861)) (node (lf 12148170899) (lf 9298239960631389061144) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 105565330604086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 1130534360702631992) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677893641) (lf 1008895937332641822) (lf 8707908152260916215888) (lf 1677893641)) (node (lf 12953526455) (lf 138548935098396) (lf 12953526455) (lf 12953526455)) (node (lf 5839069209) (lf 131955086458956) (lf 5839069209) (lf 5839069209)) (node (lf 16443662549) (lf 1044912086343319560) (lf 16443662549) (lf 16443662549))) (node (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 8855355976573503766558) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 138005219033096) (lf 17114587295) (lf 17114587295)) (node (lf 1148555359906676926) (lf 1108013059601661960) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 7674584201973245181964) (lf 1597575)) (node (lf 12282290311) (lf 14227767363) (lf 12282290311) (lf 12282290311)) (node (lf 35738222010417) (lf 9298239963929923944478) (lf 35738222010417) (lf 35738222010417)) (node (lf 942183) (lf 1130537656284774412) (lf 942183) (lf 942183))) (node (node (lf 774704907278172292) (lf 3293509) (lf 1071934785230585870) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 7822203197156533583896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120437257) (lf 8855337970971087274030) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551800392) (lf 792724804284579878) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7822230220957885309074) (lf 774708756306296856) (lf 882802292578353200) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 9298167919530025418806) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1062958374113345606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 810743601377476654) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 6715398556030482104350) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 131956428636256) (lf 1810587) (lf 1810587)) (node (lf 17114783959) (lf 82471962198024) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 828739305840508940) (lf 4630683653)) (node (lf 101166882275492) (lf 1144030862041055299) (lf 101166882275492) (lf 101166882275492)) (node (lf 680003) (lf 7379562415175108132908) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1130512367651176462) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3342681) (lf 747680010105831446) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 7822239225953552613400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7181279307) (lf 9371954891426951331886) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 828759098861748272) (lf 16040943819) (lf 16040943819))) (node (node (lf 87421443301511) (lf 1144003925751349272) (lf 882806690624864312) (lf 87421443301511)) (node (lf 65424633258007) (lf 8264952078723155656732) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 138551351017536) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991730552880) (lf 1130534363923857512) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 122606218043535) (lf 12080930868) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056363) (lf 8855247890182446678046) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 85221680726024) (lf 6241820749) (lf 6241820749)) (node (lf 16510681272) (lf 1062946276330831880) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 9076861010750892507148) (lf 4764917767)) (node (lf 59926403964965) (lf 85772107743256) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747289221) (lf 9371864818334892130348) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1130511268542185492) (lf 15638241445) (lf 15638241445))) (node (node (lf 663561) (lf 3285391) (lf 7674593222366639472676) (lf 663561)) (node (lf 132504104607919) (lf 8265060162915189489688) (lf 132504104607919) (lf 132504104607919)) (node (lf 112713566560397) (lf 123157382692916) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 1130537658700693552) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551422750854) (lf 774706001822973982) (lf 9003074065242245660740) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 7896107269240841109532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 131954818023496) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 138004682244206) (lf 16577896691) (lf 16577896691))) (node (node (lf 532509) (lf 900827140743299136) (lf 532509) (lf 532509)) (node (lf 16980123837) (lf 8265006123018195828766) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 138001997414408) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 1071965570347876360) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11476787339) (lf 3178809) (lf 8707691943194918322190) (lf 11476787339)) (node (lf 130304007577741) (lf 9297870665461944008728) (lf 130304007577741) (lf 130304007577741)) (node (lf 963880284776317062) (lf 9371756733043346669614) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1130531059885998102) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657363) (lf 3391869) (lf 792724802472640550) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 6420178592157042720796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 7896107283534492270646) (lf 6510223437) (lf 6510223437)) (node (lf 110621361578709332567834670) (lf 891820488761327684) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3825410069) (lf 1134993975838007326) (lf 1062963869859545168) (lf 3825410069)) (node (lf 1515703) (lf 8265105201110486532124) (lf 1515703) (lf 1515703)) (node (lf 6510157849) (lf 8265096220299510841420) (lf 6510157849) (lf 6510157849)) (node (lf 16980549813) (lf 882783596853706760) (lf 16980549813) (lf 16980549813))) (node (node (lf 12148121765) (lf 1144019869408149568) (lf 12148121765) (lf 12148121765)) (node (lf 4228243487) (lf 117658348077086) (lf 4228243487) (lf 4228243487)) (node (lf 8657838173) (lf 16845373448) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 1108015258624950280) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 548871) (lf 70926889525313) (lf 7305550241306580729868) (lf 548871)) (node (lf 15369281669) (lf 954873085252239432) (lf 15369281669) (lf 15369281669)) (node (lf 12953575583) (lf 7896161313535881281566) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 1130500272888872972) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3020136461) (lf 3473723) (lf 8781532962685419290638) (lf 3020136461)) (node (lf 8707655931444491223180) (lf 7527046284777389129752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528773) (lf 7822239238048180518958) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 1130538756467507222) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657349) (lf 3539325) (lf 936839990548758566) (lf 86321931657349)) (node (lf 29140480991253) (lf 7822131141761518780444) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 8265060179407863906358) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058031) (lf 1062957274601717828) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101715094462613) (lf 810742495423397932) (lf 1099005861018108008) (lf 101715094462613)) (node (lf 12416622745) (lf 9298239962830412316700) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 9298167931624653324364) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 78073915621384) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3244301) (lf 747674512547692556) (lf 1597587)) (node (lf 8486322024707295297670) (lf 16107462768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 7895990184446622285868) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 1130484879860072462) (lf 1990885) (lf 1990885))) (node (node (lf 918828892453707908) (lf 3293511) (lf 828743703887020052) (lf 918828892453707908)) (node (lf 105015240155279) (lf 6715425574329711493144) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436416009) (lf 117659421818926) (lf 5436416009) (lf 5436416009)) (node (lf 16175145189) (lf 936839992360697894) (lf 16175145189) (lf 16175145189))) (node (node (lf 47830433718291) (lf 864774695835664408) (lf 8560226095687728234544) (lf 47830433718291)) (node (lf 9002857885867424759972) (lf 6641611578635998052380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9371846814931498893376) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 138001997889606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386137229) (lf 11677491246) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 7822203200455068467230) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 139654889193596) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 1062939679260966920) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8707754992490189996044) (lf 11074183301)) (node (lf 127555698294948) (lf 1135039058432458864) (lf 127555698294948) (lf 127555698294948)) (node (lf 1613893) (lf 8855301941074556616748) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1071941932995690510) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288457225) (lf 3318163) (lf 8707745990788493377558) (lf 3288457225)) (node (lf 4362477615) (lf 8265006119719660945432) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 105565196386356) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 891809493645049904) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782161559) (lf 819744752848519196) (lf 1098979472739041336) (lf 118209782161559)) (node (lf 135802102669491) (lf 8264961085922410414108) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 8265105220901695832128) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507192074449) (lf 1130534364192292972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140077751713934) (lf 1144013272338382900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 100066161770526) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 137998775795720) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 1062950674377408520) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 675618018021261326) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 9371648634557661675544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1062934734143586324) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3195253) (lf 882795695508586532) (lf 10134659219)) (node (lf 1080969475564880044) (lf 131951596797976) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323533) (lf 9371909858729212428340) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1130511270958104632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910037) (lf 900806791725080606) (lf 936857582734803014) (lf 1677910037)) (node (lf 35737953558553) (lf 8855355975473992138780) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 8265105225299742343240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056519836713138) (lf 138005219115126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 794689) (lf 13087801408) (lf 794689) (lf 794689)) (node (lf 16980091053) (lf 8855337962174994251806) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 129752774836232) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634747966) (lf 1062963868517138440) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 6493920523659648335884) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1144024264971190339) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 15101313232) (lf 1130512367516958732) (lf 15101313232) (lf 15101313232))) (node (node (lf 81000834017453136196747268) (lf 3375425) (lf 8781587005880947834894) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 9297933715856727310360) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 105564793733166) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 882795697320525860) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 3441023) (lf 7674674293757002055728) (lf 117108257235077)) (node (lf 64324987297813) (lf 9297870667660967264284) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 131953610063926) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788374758) (lf 1130538759554515012) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 101165338640532) (lf 963864884029186092) (lf 9076897092324469669996) (lf 101165338640532)) (node (lf 1581241) (lf 94568603549726) (lf 1581241) (lf 1581241)) (node (lf 778267) (lf 131955623329876) (lf 778267) (lf 778267)) (node (lf 13798732086116386258998) (lf 1062930883167813640) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1409359877) (lf 3326231) (lf 7674638245168773726220) (lf 1409359877)) (node (lf 12416589991) (lf 17046683715) (lf 12416589991) (lf 12416589991)) (node (lf 106115624304824) (lf 7379508371979579588652) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 792718756098211854) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3457357) (lf 8707908119275567382548) (lf 96217938911371)) (node (lf 105015105872015) (lf 98966247473176) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147973) (lf 139649654702126) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974505) (lf 1130533259983028262) (lf 1974505) (lf 1974505))) (node (node (lf 47830836371463) (lf 10201096216) (lf 8781713125362212110384) (lf 47830836371463)) (node (lf 1499191) (lf 7895990175650529263644) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 8855355995265201438784) (lf 7852433429) (lf 7852433429)) (node (lf 62129722695729) (lf 1130534362313244752) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 990895282651873428) (lf 1080959579020197934) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564851) (lf 9297942726354516951070) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 9372026971011221946454) (lf 1663131) (lf 1663131)) (node (lf 16577896633) (lf 891803990382395400) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 8781587004781436207116) (lf 1006706695)) (node (lf 11611234443) (lf 6346382606463792283672) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 109962706092076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 137998239793166) (lf 7315693605) (lf 7315693605))) (node (node (lf 5436219407) (lf 3178857) (lf 936831194455736342) (lf 5436219407)) (node (lf 7583703085) (lf 109961363914776) (lf 7583703085) (lf 7583703085)) (node (lf 100344237589254090412032012) (lf 9371810779537410097204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 1044931880975925296) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171532423) (lf 10469531676) (lf 8781541999571487998020) (lf 118208171532423)) (node (lf 135802102669463) (lf 7896071240443822080028) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667543) (lf 9371954901322555981888) (lf 7986667543) (lf 7986667543)) (node (lf 132507057660081) (lf 1108015261108060268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253977) (lf 918834390481076278) (lf 253977) (lf 253977)) (node (lf 8389107765) (lf 9297978755151535980574) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 96767425511432) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 1044942872669356040) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4899151881) (lf 3375413) (lf 6789194530728616263694) (lf 4899151881)) (node (lf 97318390292645) (lf 7084261376612771282968) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 8855446056262632734764) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 137998642446356) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161207443) (lf 3277175) (lf 8707800041680603316260) (lf 14161207443)) (node (lf 7717953587) (lf 9371900836136794882072) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 9298239976024551850036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 1130531062167699512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 31337759301641) (lf 10603749406) (lf 9076861042636729712710) (lf 31337759301641)) (node (lf 1405158271937314840) (lf 117658213859356) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5839167513) (lf 9372026963314640552008) (lf 5839167513) (lf 5839167513)) (node (lf 13724904574675183108148) (lf 882782497342062600) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1351843) (lf 1008911876090232867) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7822338308443889827870) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 134150821412872) (lf 15101321375) (lf 15101321375)) (node (lf 1148555360443678942) (lf 114357799878664) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 8707538819708075819020) (lf 1138823)) (node (lf 12282355879) (lf 1008918479804039244) (lf 12282355879) (lf 12282355879)) (node (lf 9371810785588483047582) (lf 8855446048566051340318) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 1062934733606715404) (lf 942181) (lf 942181))) (node (node (lf 112710479093893) (lf 3547567) (lf 1044913187466313742) (lf 112710479093893)) (node (lf 61026049777679) (lf 7084333434206809341976) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 9371810776238875213870) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551800420) (lf 1071946881670430756) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136348821) (lf 734172511369134104) (lf 828759097049808944) (lf 117110136348821)) (node (lf 99517816152213) (lf 7379472334386467536924) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 8855401025763917086774) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788341934) (lf 1130517868967493702) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 253979) (lf 1135001675037114412) (lf 253979) (lf 253979)) (node (lf 499755) (lf 9297933719155262193694) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 131955757547606) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 891795194289242120) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 7305739392490930634764) (lf 2483134469)) (node (lf 15637815461) (lf 1080980466318344259) (lf 15637815461) (lf 15637815461)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 882790748645785614) (lf 1925315) (lf 1925315))) (node (node (lf 95667109314694) (lf 3178841) (lf 7674584207470803320854) (lf 95667109314694)) (node (lf 8781442908838841073806) (lf 9371756720948718764056) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 127556839325892) (lf 8855401021365870575662) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 91269868027942) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301523) (lf 1008895936929988632) (lf 7305793459875714990136) (lf 87421443301523)) (node (lf 65424767508519) (lf 7084360458003596869660) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 117660629778496) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129454063665) (lf 138002668978256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080563215) (lf 864790088998453300) (lf 2080563215) (lf 2080563215)) (node (lf 1466539) (lf 98966650126366) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 9372081028500401651824) (lf 6510321741) (lf 6510321741)) (node (lf 135256306679992) (lf 891809487940616200) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 8707908114877520871436) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 7084252369413516525592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 9371846803936382615596) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1130500273425743892) (lf 15906709733) (lf 15906709733))) (node (node (lf 401421) (lf 3342697) (lf 1062931984022339606) (lf 401421)) (node (lf 132503030849709) (lf 112160387203096) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082885) (lf 7896125296833490157620) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 1071953475719790619) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026205551489900690) (lf 1134996726765027356) (lf 936856483223175236) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 9371810766343270563868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 8855355999663247949896) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367650955440) (lf 1130537662861443182) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6510092319) (lf 1144014371850010678) (lf 6510092319) (lf 6510092319)) (node (lf 12953559221) (lf 105563719991326) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 107762541953032) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 936857579513495560) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597722763) (lf 3408183) (lf 8781442890692871716878) (lf 9597722763)) (node (lf 97318390243469) (lf 7895918115857467949080) (lf 97318390243469) (lf 97318390243469)) (node (lf 127007083520135) (lf 9372026947921477763116) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 1130504671606538262) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840616371656237074) (lf 3187075) (lf 936838891037130788) (lf 83418980840616371656237074)) (node (lf 16308936883) (lf 9372026936926361485336) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130537659237564472) (lf 1957999) (lf 1957999))) (node (node (lf 204821) (lf 1008913529518686238) (lf 9076843033735778336848) (lf 204821)) (node (lf 106115288719513) (lf 139648446742556) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256201) (lf 138552156323916) (lf 6510256201) (lf 6510256201)) (node (lf 16443662517) (lf 1062926485121237000) (lf 16443662517) (lf 16443662517))) (node (node (lf 1351717) (lf 1080969471201927232) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 9298077834343338311710) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465621446814) (lf 8590155784) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9408965512754617893054) (lf 127551939608584) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 8707601870102859120652) (lf 1204363)) (node (lf 15503646887) (lf 14362001475) (lf 15503646887) (lf 15503646887)) (node (lf 4362543153) (lf 9372026940224896368670) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 1130538755796418572) (lf 942187) (lf 942187))) (node (node (lf 918820095354028164) (lf 3342661) (lf 6789077440436839301140) (lf 918820095354028164)) (node (lf 97318524510351) (lf 8264925054926368129048) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047028805) (lf 112161863598126) (lf 7047028805) (lf 7047028805)) (node (lf 1621357445551784008) (lf 1130500274633703462) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7822230218758660702340) (lf 783715955561054232) (lf 7674737344151785357360) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 8264916049926136627228) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 9371954895824997842998) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202605) (lf 1130533262130511942) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269899) (lf 819750800632234030) (lf 1269899) (lf 1269899)) (node (lf 516139) (lf 7084333437505344225310) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 138553498501216) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 828752495148040200) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 7305793435686459179020) (lf 4630814725)) (node (lf 1044936280432230564) (lf 1080981565829988419) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1614019) (lf 7527136367765052981292) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 936833944174329870) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739465) (lf 3359067) (lf 7305703369191469744150) (lf 1006739465)) (node (lf 1450033) (lf 8264961083723387158552) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 9372026949020989390894) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 828759096714264624) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985504407) (lf 1143997876692082712) (lf 936849886153408568) (lf 100615985504407)) (node (lf 65424633159703) (lf 8855247889082935050268) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 139650862661696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111225898279994892218925104) (lf 1130537662458789992) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 855771350710796430) (lf 12080144436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056347) (lf 9297969747952281223198) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 137998238859272) (lf 8389369941) (lf 8389369941)) (node (lf 16376463544) (lf 96765613572104) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 4765048839) (lf 3440941) (lf 1062926486464200716) (lf 4765048839)) (node (lf 26941055082509) (lf 7822122132363240767512) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840311429) (lf 123156845821996) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 1130512368053829652) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219401) (lf 3375473) (lf 6789194542823244169252) (lf 5436219401)) (node (lf 12953460909) (lf 8855355973274968883224) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871693) (lf 131953475846196) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 1130538758212337712) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1253401) (lf 783715955963707422) (lf 9076861041537218084932) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8855337961075482624028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 138551887888456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 1130538762775740532) (lf 16443662547) (lf 16443662547))) (node (node (lf 794653) (lf 918839888039215168) (lf 794653) (lf 794653)) (node (lf 12685058221) (lf 8855301933377975222302) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 114359611817992) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 1098987168514752520) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13624270987) (lf 3211577) (lf 7305793436785970806798) (lf 13624270987)) (node (lf 103915460010125) (lf 9371657641756916432920) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035937878814244998) (lf 7084369475098456277038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1062934734277804054) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 3416479) (lf 828753599491670054) (lf 99516071190675)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 8265042165009354391606) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666995246) (lf 1130512371275055172) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825410057) (lf 1144003926154002462) (lf 1071971069114302544) (lf 3825410057)) (node (lf 12416639129) (lf 8855401011470265925660) (lf 12416639129) (lf 12416639129)) (node (lf 1549285556453179416) (lf 8265105227498765598796) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 16443547861) (lf 891790796242665480) (lf 16443547861) (lf 16443547861))) (node (node (lf 11611185285) (lf 1144019866924638272) (lf 11611185285) (lf 11611185285)) (node (lf 8523341871) (lf 123155906297886) (lf 8523341871) (lf 8523341871)) (node (lf 8657838161) (lf 698136016963354636) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 129750962896904) (lf 70927023743073) (lf 70927023743073)))))))
set_option maxRecDepth 524288 in
private def p29846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7844b15303a5fa4c060e792ff83c22f5a97ecac525f7074c53952f988160d52237c43908dd4bde3ff8a7ea5eb075453552f383c6075453952f1a5e22b926b9c50509fe35ca978c1cf17fd4bbe203842ea5db022c5b252cb911a235a42ed2cb10b911be237869ea5d719cc02f92e98d364b9e46788f711424a5a882c6710ce644120fcc1e9006e098c0fc52e581ce047a971c1e115c94b8603b80b6a5bf01dc05952dd80ee028296dd2d925ab4b5457252d983ce4b5e0f18ac4a5ab078469c52d3a3a20f043b282fca5a3168c1e052cf9516073c5c952cd880e4aba965c8ff12194b260ef8a62a397066c8e585b0a56b041495a52c7a58e2bc40ea8a7aa58f073c0f18c16a58b07c4961c68f044d496692c81d914c6072c53d52c183b22d3295fc1dd14b94af605b824f00ee0a2a95dc2df256f0e3c2194611a4ae4ada307c6110b2a183a95cc91511170e8c44b888a921f0d04487887991ea21e295bd2b714c2072c53c52b7839e076458552b58baa464a959c43f0cd248c4082846894df4ac495981e703aa29ba959d2b114f2074c56352b1839e078c0f08bdc88df233c93a846e836306640d852af871e10aa956c4050e211f7e3ef8a5783ce078c0ef8a56a55717bc30452a9a55207840e981dd14994aa69548a57039629ba954c1cf03b22c02953c077013d4a960cf8199013d239e47c88e6a54701dc05a52a183e6093c014529f866e085294ec40508554a6e00d863ea53319f494bc43908dd4a5621c805f08e14a4e42488e991ba23a2948c1f10d1618fa947c71510394a3647c881ea5171a6410992898e2a233a943c8a111ee2072942c019003e02d2941c901116b23d445a519d8f8246723b1c63f0f921d8c2d852818092119a93fcb830396305a93ec3a3111e242c441527b87e2109a229c43708a549e621c846ca4ef210c93ac8f7114149ce0d18a5ca4e307a40fc47d18f821f42937c0d101ba036c817526d82ea05a40bf909ea4d31f24934526b886e191c24d8452a4d31d7c2d852678c8e127c34d526586d6213c47b887ca4c7039c08d40a78bea10543fa40a38146003c05351ad881a46b2930c7c70be21ea43f947598d5a14243ac525f88121f1c3ca87f28b0f0f4c36587d48387066c0e144d58bda496a268c4d10b0e135292ec5c30d8a467292dc7c708121fd292cca63039e2c3292bc1e31b6b077c0ea8a4c9b6736cc6a78d4b0ff235326d9cdb51b661ff46d84db59002201c6da525595e22bcc4038ac68fbf1f7c53081dd158d1f7e0ec81e116a110d62eb87de82471f143ee87df0eba197c31f411d823a00440914433886a0e9421952538092118a408c523004e00642b185610d1a11fa407c00b1022203a35ec6bd0985494603d84d901414936034924ca49f1f1c3ca87f30b3e1d9a926c4410aba1a34241524b8cb61182924c7270cda1a72923c64903f1491620787f08a731d2c05d45358a6a14e42d852438cda1c8c34e52218f22185c34d4007800e0004910524185f60f0291fc44109621a0c240523d85e60d5a91dc049023d48e6024853d023d48de422887ea46b039c0ac47f78f8e1fda919c8d3110323744405231887e07bc0258028a45f138c3a78512a45b146c2d8522b895e2132274c66109d211a246dc8f711b548a67248e470b61489e334804b08c92276463889c908b23e442252258a9215fa911c4b1109b1a0c90e4815902a2132040c19f01014886323869b23d6115245dc8dd1175487e220847ca43b110423f52158882485290dc1ff005148661ee8b60a42f1f1c113868b0d1e1fda90ac69108fd484e0f88226a423039c0a9520f8a0e182241bc5cf106d483612682d30571482e1f281aea41304540828028a40f04040878028835f17540d752058ba21502901c441090548062208691090547d60cc91f491db07c43488226904f23b441351ff87ba10c28f9c19923e520a646e882891b323b446c51fd8b9a173c5b451fb8f8a1f7a8fcc8f9113547de47f885ca3cf06648f351f58bb247ce1ed81b0a3e32274463884a9173226c47c88b8a32b17648ca51e78bb6479a8f7c38f23db1acc3de47f18f8e1fc28f5c89b11f223428f4c19b033e02d28f3c3e90361479635c86eca3c70b648eb48e391c61cea8f0c87311ea24028efc24d0569477631786350e1d242631186250e1d206640c890491c7242448588de902f205c47151c387a2470a8edc1cb17c947668cc88faa3af0e3421551d58706465a8e9c097036147460f981f50781473e1268288a367213c47b8898a3631f048d8485987de46ca419c8ff106520368de84268497203442c824aa39b02c40e251cb81de070a438c8ff10e1472622184450b61471e034847ea38b1b1c13551c38b8e1b1c3ea51c185e646fe12683df078146f68cd8890a3770f848dcc109232546de0f081dd14b146d60d881ad07c2047a8d9c2eb068146c62e387d2a35f04440c951ad833604fc0e151ab8cca119a38bc8430e2b23dc42740bb8e2a18b438b40b98172005c05d4895922a109c40dc81b112946a61bd91a782860642435c8e510d5469614e88df10cb242c43251a381ce00a28d0c19b0389467e28d8542a33b1cec3ea88e1233723fc47e483b921620ea489c913108323244205199921624228cbc3d7085546560cc809b106f0f940d84819903220da0d7c199021606ba8c9c199035d) (q (ReplayFast.packedGroup 6 0x43b696588248acf1cbc34c447f8f2601c223dd38d0ace121487686830882471c23d90ed0f6643cc3d890f50eb611fc33d81eb00b6153c19f879111de23744298214826b03940b38134a72f155c9cb53a38d064e76242921ca38f471c85b5399888201a42ae848088ff43b49c686830882159c242847f21b9059602d8164a72717442a1447ba7264374871938d0882159c24290ed1f4a014c9cc800d00d242dc19a847b21ea19ec2a784a1253e059487290f3214a196c233c53d08cd11ee9cc801b001a3e94876938d0d0611042b384851d263a4425090e50cb6119c23285d108f6154c2ab87970b6212fc31f447ba71a11048768567090a11ea94fc0530cf64a7a9ccd38d0ace121442690eca72743b49c686830882159c242847f80d611fa9c7c179061a4d629c6d0e90ace12547d25385884634e29acc33724ca489245bc01f0179220e4858883074520b641688dd1041159e2b388b71f4a01949ac447b8d0611ea47cc409086122de876856711f243a47d287b121ee43d49c4854b114223dc45b938ea6f70a841e0457f82f614bc2bf536d83d64db247cd0e321d201349bd90dd11f242dc03093591f4923e62a688f8a6f73e940319358a6ef195c35c87410ddd4d9e31a871291f310e433e88f926bf0cd49b745678ace3e9294fd2250eb6151e3c8938510ad15162a285970a8d226e02f889aa51b0cd433e805d087215349ce8470a50310fc23348f9a6be11c2465c5d50359192e31287128c374b7c834461991ee20aa2b3d0ed0ace186422086830c36061487187b321e61944946461b8c32159c30d87b321e6192c32890ef21ca4e6c80e80d30476438230dd0e30c324e8c34184410ace186c30980db21c24e9411890dd00e2208c4638855244a085487a93770f5a120487984af0ca24392451c61b0c2619e619a82148c33060487480550c321ec487b867921e918668748619203a4cfc47c4619a1c643a402a85670c3242dc06d81bb1145186632086190c261534465847121ea22843d688f721e622dc32586510afe43bc8728527087e0114275846891f3034c451c8a321c123c621f80452731232e30c86170c26154499e8339114e4a043c8431b853e0f0218ac31b062a0f02451c749253d226e9b1935f24491d2602a86b5a6f601c233cd3630a96228447b88b72719159e9c993a526ce438c3d887b321ee43d4879875b0cf243a40c093a300e2207c41288f9111a226c45e85668cf310e49b1854b0cf2228c45388f9118e232c42a88f10f161f8c3f290f10cfe08c43a490dd03d6084c310828f0d6a1c429d2c053253f08c486e522583d64a7a2b3c567269e48929bbc337066a4ddc87a5367a7264d649d286b325c20b649b353a982fe01c29d3c0e502694e96068901ca7471a0c220803325194e8614780b6a73f10e419f933d273b4dbc9afd35f114d4e6e2208657008a12bc9ccc4eb08c94e5e2a985b0a72b19d494b539381b643829c8c8f911364d3a9c7c181271b180c2c044db89b616c29c5c7950c7d4e2602a9362a70f1d049bc5385911a23ca9c1c8f911961882940c8c711e123ae47b88eaa44b196c87245678d06489425790e5086e00cc2b3522588821204912852725014e060f58053253f19ec94f537f8d721bba9bec437006611529bdc825111a22a494c53798d721c4a91ac18724694dde2ae90b6a50314ac29790e5250242929bac25507814a3687284af08fd1e4e946889a8f1f1e4c30e878ea6e700cc9a7537183d619ec19f8214836f06dc834536f83d619f410a536d8522084a9b5c28f01794da6453935f04254d9e87b860f0c06108c6915363887219e42a58470831f01240c75105a20a3e94062849720d2019487451059f4a0134062906900c60194030910521d24d8c85b5365882a17d40e15363887215349a98470a683235434d427ba682215a138c27b04e20f029b0d1f911454d7e4638854a6bb003400b864321de191c13e90e509d602829adc6430d354d660629068a6af209444688a9252d4d5634387ab0c6a1c629a9c69b054f49d446741bb805e4294073803321ca10fc99f802b1d263a4406d80c521c241a403b802903ea07cc0d383c103760a9c96f41a784f6069c98553518526084a9a7c4370ca2159e29584548acb15942cf8566a69b01ac90a534b8a36158a9a4c75d0cca18fa9a3c52d08a946ae21f91aaa68b014409a800300e14d0e0b48070a66b0cfc99a5341911a235c34b533f806200b480e533d8cf21544238533ba626015499cc8d5266f01c41aec8c710450d6e1ad83af06b94cd60f5932ea66707ac19b821525121a72998c00d02a94a3e0f58213251e01c2997c67300b60852996c44108f505960f580e502ca0cd410a81352657214c994c8dd10590cb6032847e86570cb41d3832aa64f17242f58608a64b05042f98562a647042c2ea8542a6430f241e283c7186d056e2cd8595081e1fca0abc15b0032055a922c79f24894c7e0738118a63b1434307531b8b92182237ac01f012646d2378c6f50c4a1bc298cc7c10b86022c2c386cb04d64c5e481886191ca218298acae709fe2b5a989c6710d354c46124829ca61f19a4105530d8a6e16c247ec2490df20a7447e88ff10cd4c2e03b809c838b0eac1d285ef03894c262068411044d4c1e21f86690416040c08b8029012611a2982d305124a074c48c5305839e) (ReplayFast.packedGroup 6 0x23744774621919a18822c9c8c30b2522fe45f8592911323142c948879182164a1d1c8890745221644383a2902722141d1400b9026002a465c199119543d6344932c80b301649ca50f38b9e4aaa878c05f26dd43be24a9388865b110419650ed83e24c22874c1ef261d07e632781f8a1cb017c94c46bd88861af221ac7c50869438e21f9252a1c310fc9254837833220da86ec5cb23f903c60ce80f08ecf1f243b3425783e6095a3f7c7c70fdd1fce3e387f28feb1f1c3fa44c38886130a0d5c199035506b60cc81ac836706640d9420b83de082a231c43f08c511a621f84688d831f2c36047dd8f8a1f723edc7c50fb51f663e287d88903110424042fd83ea0bf2292c4450a4907060cd81c0838f066c0e341bf833606fa3f0c7c50fc142de1ea91b088cb10fc2324461887e1182852c68d273141a62079260814f1f1c05348ed80d623b280ec43f244d3e9627284649d27054410b80b888db19c421c935308d93a4628d855e9ab304dc01444e985fe4c7a241c49f09d10a3632382158ce607ac2418214850f0a1c1d4828c826b016c0f5813526564cba233c49f08cd23de346921c88fb11042a4847c91e3108439a836d24661a7a46bc689243922f635c86ea91434d8494b48578cc223c2427c40b238120be17f811e9057223442b48238b2e157a3d4c54902b11e2e0f582930e4e4a2a37ad2890d31186e0ac801f016d15fe20c836e8ab31a1c35c863e89d300f493391eb08cd136e9128483a5121a6a23dc6470ce24ba2113c5d90de906ee7d2847b095606de7d284e921ba014c23d84e921ba19cc113844109063e942bf90a5036e42dc2aa85590c36439426d88d5118e208c0c081ba8c3711ec0c09338836f3e940db84e921ba11ec33993ad21c205c499c90e50c361a6c34e935b0c82191438d90ef21e6488499f87a900e1186e23d8fa5090613a486e867302e207ac2a488cf11aa23dc463882b109e208c1098071051e000c99f861b026515fe7d28483044e13a486e847b0ce615240bd93af104a223445e88d711e6160434d869d0c2e15fc85b855d0f1643d22bfcfa5090606dc27490dd08f64ebc412888d0a9222f42bf90f30f53208c4638855266a1ebc87a44e9a77606da233c4370c8e4d1a113c4830a923e9423d869521d212e421c867100aa11c445388a1118e23dc46a881d238e4ebc87990a52626499c32090e5087e012423341b789064eb48708fa521c635640db804d00a6014402790dd216e41a40f886910546089c0a880d125be40720dbd0e31ab211047d2818508f6120c0db87a90aaa15742ac90f50cde4ce487284db11aa231c41181ba89b7012423d8e931d221a6c9ad86410c8a43bc879853d08d213a426d47a9a1c6356423d86950f5201ac12147a9890611ec8718d591f4a42dc41790f521da1a342208185275a438487b91050c2619b4339869f21e2437438d82a5044e1ea405d510588f64ce49a490e4a1ef11ec7d290b7030a233c46a88f7118e213c411867900e24f1486e50ed88f61a54416c1f1048506de8718d591f4a061423d84830a9242949d78825111a22f446b88f30b0206dc2ae90f50cde1a6c34e86170f171e2c3ff90f6836f120c2a48fa521c6061423d90a5275e207447b882b1046231c42a8d59275a438485b882f0cf220b407290f521ba0cbc09981f100d64b0c15181b69ab33e940c2847b0906152434a90e9097210e4338805508e24ce445388a121ca231c47b88d5103a1a6c9ad80710c8243bc478933e89074eb48708fa508f64ed46ac90ed21ea19bc241818701ce4414034822f246a437419781eb00a6085442b888d11ae48e2882c48308f643b487a866f1ab24ed47d2869521d212e402a93630a96229c50488c706fa235491a92670d36471c00690e50c82119c8794483a76a4eb48708fa5045e43740298d591f4a43b487a90a5220a43a4034844108f64ebc412888d11ae120c34493bca44311ec13e84eb277e1bba882c05526c64a1c9d750ed9ab24ed47d2834f21da42949109234a1db4ed49d690e11f4a11ec3d7822f21e64374322867300a61a6c87693ae9ab33e9423d90b700a24f1c86e8d5921ea153c19f93b09ab342dc7d28171276a01449e390dd279201c499f910508f642dc6ac868d278e43743398fa500a205c499c90e5087e120a9e4c47b0ce62094411888d118e235c42a869b266a191487a87af21e54f1e9dd93b4a75710e49d5533980664ce493353b588f61a549da8242905f153c41753c5a67e4eb48708fa5018a41a49e1c2a325c14ed69da93c180d64802986c0eb0b6114ee29d930ca69311ec34d935b0c8a43bc8799349277f1ae49ded0f1248643da9dacfa521c6061487480551ab242dc9da81bb80e206ec910c0c500c241a26acd0e908f61a5425c854d1ab120be19c816f2442223441752218cde488222ac43708a94eee9d6822f21c14ee60f582148cf307ac33986788c3744140da80ad0c354ede3389296a6d307ac9ca829726d14ed623d867126ad4ece3439378a6bb019c0f88353258544169d690e108f64d7488253b18ce607ac10a8857111a488646b88f3244120be412882f268920b602893af105a04d291cd2670d36439432290f3064248e29d7c02f02e94eb606d8fa4a757153423853a58e6a1a729a8c1eb26a14e36339936ca59701ec2d851c78c8a4c4a0bac17500e1))) (q (q (ReplayFast.packedGroup 6 0x4e3aa0bc35d11aa504e339869aa81b0a3c29c53ed8ce6499a9f2c54926594f46441885b04d54d9e3179366a79300bc25093d0a323108c8c853c789464cba0f4c66903d120be32a882ea78717cc8d047618ec20bf29a0c041087e14f4014846901260482900c04508c5462e9e48737095a45ea35fc669009611a235ec07b0d79095e35f8256a133506484c5069806601c2407c71b0c251bfe071920320d202ea30ac4972625038e071846fa0ba0c6e0688ffc83d3012c94041b5903a049e93a938e810b10e40f48051005a234446788d5108a49d41ae88c508e201c40938085101d038e9f691851ffa12ac0714133a78e07ea071cffd0266014c88680e3045e501a071d3ed01c6091c7fe8133009e4264029910d009a4f0a099c13327da461407190fb0c9250348c5866d1ffa01c41ae9340826706047fe40e3a81a3ff4a0990b101c64264027813300e205e40639141046a44c2099c0e32132462c9f691850cda20741ae941711b6235489887270d32185437f40e3a82642c402181ef281a11bc8b7844127da46147fe807700ca00a407192a3036a4f949008071103a1c5430c831b0a92052c09990d4a4033ff4028805321aa44340a59200a82711bc8b781a7a832069c84c431b80ca02dc901828f0d22504a0d3c043088207bc0328077005203a47fe8f531e9e4a8c05b841101b644c40d3831aa83303147fe54179ffa013c9f691852316207438a8229221a504614b9252a81b11bc8b78ffd006200cc87d915f0cd24eeca06917aa38b471404e53bb895a23fa237cffd00aa462c9f691850cda5044022915f0c8e4eec237541582c601c29ddd3ed27764612a09d253221950468c58ffd00aa4fb48c2866d252e50348bd8ffd00aa22a4453882511aa4fd49f691851ffa00c4019802f21f6457c858866909ca11a4a07c53d11ea463aa06c0dd1ff9502e11a93eb22815026336872508dd4fb67fe93ed280f036c89854058caa4f42a01c65b096623fa94cc049253123fe02288fea80322bc2c953518cee4d429ffcffd006208e487d522b80d648aa9fbc30b27ed4ff6034884ca7f712547fe53ed9ffa4fb4068905ca7f3195422953e78d064f9a9fbc65303f54fd60c08070a7e712fc3605237a46e0daa9f8cffd00a608c488653c7a78e03e29f7c52d27954fb611d914127d6462c118910d0cee3ff4029823721f608ec8a093ef04264f74147829721aa4fb484c53ef9ffa00c442a835d00e212149e793ef22dd4f3e7fe93cf091601148af53ef9ffa1a0c19680c521314fb603092e0a7d705fc7fe5227851e489a9f4c6530f66463a9f3c4b106594f960bd8ffca7c73ff4119818522814f3e7fe84850922122c9e753e182d23ff29efc03d061207ea9eec05b066a4ee2974c05f0ce6191c24492e8a7b7107c1b753d98b2a158a9ebc62324392a1e09d80f089df167c30444c989ee457c0fb913120ba0a1c277825f09922a1a9eac03f0caa4f44184889f102a07ea9e9c88106dd4f462968454a7931c9c9e453cfa2f6457c32d88fea79b15342468470a733107c9cc53cb8caa49c48f88454a793235c8c553c7905221229e2c33505194efe08483e1277b17648c953bba3161c8c8c853b5855202da9d6d13127570aa4970482f807e11540fd8527105d0c1e40f881d108a1c540fd927104264ee41e5830704920fdc4098877068113d602993ae89df13bc2cc84f4a74b19f402f8293244d114601e8450a74319f402f87152742084a9cfc2b10d16484a9ccc17306d94e5633892e6a71f01749d5538d8ee618fa139c27326bf1aec9af538990c222129b7c2550c7d4da62a787908dff0a5437f53618a7a11a29afc07904ad4d6633f9378898f131c93544518a5a11429a9c5cd0fb10d161a281588cf3016c33c5349864214fa9a3c405085d4cfe99d8612a67b439444c533b919e439693a90e4a6731054999c5f523414cbe323869aa6570cbc10a5319a3f22344933530f8c8a1a6a984c7370c2519463288454a60f196c23252df87b6464a961c407037d49862969260a5670be4078469f8bb206b234ec37f06b5184e34f86130d394a7e2f781c0a53314f48d5528f8bea071a945c4c10101137603d84dd0d7949869258647007a23448fc8454a4bb015c9c652538ce6084a925c6470d311d763df875d0f79489e91390e4a48f198423252398bde4682919c5cf0359489e454882b042548863488480a42f1a0c24051fd8ce64cca8e9c053251d473624b933aa38b07bc98351c38f8249728dac19923691e2e339878a8acf190c2b351c18ce64e9226dc67309b519d633a9368a363014c9ac510587a64c6287bc04b25653e960f8921692170f4c8e248ff887e3e9247ac493238d23be19b929e91cb014c9c748dd80a64db2451c05b1145233602f939e919310e499e48c780be4d7a462c1e9248d161e3e08586918717648e947d78f821f5a0fdc1e903f506960ca81a4889f10dc2274451886e114242cc36310b106e60cb81b8841f07ac1074471887211c2109c1eb042508460f58210916310448e647e78f861f9a3f6c7c30fd91fa63e187e8912f1f048e147d38f821f4a3eac7c10fa91fae3e187ea9073225c41c488991922222446c8c91161209644688248017231c00548a7918e229a457c8e5115d21ce47a8872910f23fc443481391fe204a456c8ff115922fe48588be9183) (ReplayFast.packedGroup 6 0x47861e7876b0fa522b68f08be48b1b238c39d858d115a2382a11c3d91ffa462aa0cc6f92385503e17188f8a3c347840e98d20a75b0f9c9d6540b8df21faaa03c66125014ffe40687d2a7f717345b053f18b9e46e29f5c8a509994fa60888542a79f173c9e753e38bda182a9e7c8372326010404880fd005143ee1e790fb0fa54eb62e6916ea75717b4304539d8a3e03c29abc4090bda10bc3d787f2a6870e340c852b9872210ba943c40907b210c47fed1e70bb609f48fd432982120ca216ac3d905aa3ff2923c51b0ac148de171918aa3c32b3c8d1c391232f0b7c21951918b9a3d4a8c7c6f911c519463138650a3170e4421951858a22183a8bdc4ff238521ee435887a959f073c567516f8dc247ea8afc0692421238e47187ea915b22b426951418bde46b282ec7c30f120bac82e513188060de4217510d8d1a4cb287dd1e10625045e08b9192a1ab1b2c5c350bb870a10ca858c77d0fb942663bd87dca0bb4ae43f64ffd880a10c27cbc5cf25bd3e4e3c487e89ea717ac305408d879616f40468f5181ea06927a6c5c90c15229644689048dff012492346518c6a1baa1b8c40306e2465a26ec217056512be2508f8488df1b2c82f43498b9e47ca199c5cf03610c6e034921e860f100c1bb842e835306a4183805f00ba3e4a183c1a91f5e016c7cb41a980a2014c02a90ba834f014c24a867d00e24a1c2384175a7ee0c2c91b4147808204840cc81a90b61038e0719099034e12bc3c9916f028e19f48868231046644c40ba831a828f43ec8bd80e3213212bc3c9916f028e3ff418390d526ae4d0a18dd0991ffa11bc86a831b2262034c82e807703ee038c11e806306910c6e0719099095e1e4c8b781a7046208ec18d910d2282207438a88c6860f1944237917b01c64264257879322de051c0d380a90dee3d347a88061060e207c40e88450e2a49c40fd8175079644c4118823b275644348a0905d21e2084c180825b0666507a0bac0e3213212bc3c9916f060e207438a86ff103e21148fc81752162039c03090fb08de07dc0d38ffd1ea63d3c15f80d320ba01dc02080bd037a13748af882f030e04fc9cf823c89bb010432d84dd114919460ba90b108de12bc32a865322be4a648c7430786360c1c898431ba1f645ec0d3823b06364502183c0db1ff905d6237917b01c64264257879322de051c0d38ffd1e9a3d4487d9185228208cc886867d0ca2462c1838174a31746148a0846f27d2069a328c0e3213212bc3c9916f034e46148a08233221a19f487d917b028e19447fe5185a1f611bc8bd81471ffa0c240bc8071104222048c8836ea1f7038c84c84af0f264fec8b7446f81c64264257879322de3ff424a81a721f6038c84c84af0f2645bc116910d22f6051c872846ea2f7038c84c84af0f2645bc0d38ffd005600c4019802f005a4ffc87d915f216241748a081ef045a10fc03b93cf221a4a3486a8e9380c2468a452c53b25011bfe0a3909901c60a3c158910d099319f410944af8d66069a18dc1471ffa4fac038414781c6069c33f90991ffa0134028805300aa4fc486a910d22de4f8c158822d11da1e4c25884af21f6480ca14917b028e01dc26441a7a132038c7fe81a7009a0144029805521aa44348b7868b056223b47499202834f0c6c87d88a522de46140718689213201949ce8ffd034e42c401786ff06ba235430993ad2262462c233915ea75b0c6c87d88a522de46140718689213201949ce8ffd034e42c401786ff06ba235441088bb240615243c982350452450488693eb0ce61a6c323915f095a1604300917a8dff4eb47fe41a7914a45bc0718689213201949ce831b21f63ff40d3905d005a1bfc1ae93ada80e01c4a0591308dff46149d6915f0c8e22948b780e30d124264032939d11aa184c34d871b0ce6443415886ff11d94eb6452916f01c642643c984ad275a45ea0d3c31b034e43eaa03cffd284a034c82e53e181d20bf2452c31b21f646147fe846b27c200ac019802f005a457c858905d0cd22294a0792810d7e139425c48a5a30a19c47fe849727c200b482e88a5051e426403b88d5016e0184a0c90d4914b42647fe93e1005a417403b803322be10fc01790b10056461424b8671063643ec0f780e3280e11c445288a9265220ac4129253221a018c115939f0052450419780e721aa05bc9a25407a1323ff49f0802d20ba01dc18d90fb0066457c21f802f216200ac0f794230052039ca035423a1320184a03c54d21a94e7e031939ea7c346143388ffd092e0c6c87d935708dd22de03088b702b911be7fe80712816501a18dd185213202a407186f71ffa3d347a881f700620c6c8b78055092e11bc031910d04820afca1193e100e1508e3248031103e20744228715118a07ec92983cb0492508a9f0d09900c24f8486a446f88de07dc84c80e300ee4eac1208349856202da18dc1f72132038c344806524060c6c82e80772756091c120939f056250a41a480bd0be6070aa12d09900ee0194071868924063ff4a1290d5284e014c8869429a73e0ac40a880bca84f4fd47fe54259ffa01449a154238ce6014c92993b928430bac1fb941f853a21ac44253ada13201940718ffd01aa037c9d6905ca83b17b43f9479380ca235a23fc47f269d119e01793af0f26119a328c163036a01c2298c5310ca1506e01991cca1cb439440e5419914e)) (q (ReplayFast.packedGroup 6 0x3ce49138f2903364cf47838de709460cf238bc71724e14cf602284e52549313e9138f2907760eac0cc92231e3a379ca588231046e3ab474a933d1c2e0a2c24a8b5b010e313a99ec031244e3ca43a894030a223c1c262848b267a4fe2a58d2271e52379c9118f1d033637fca018f0709160cf2a55cf490f5a3d3aa54c19d033e07c40358028a44f52aca5491e900c6489c75654ad855202e2913cf1d0cfa017c6f384910336489c05c54a9a952385c27b94ad1da652c40cf819b00ca0b4c05954b18b5e06642ce819f0146027402284eca95f3b4c13b809ca95b037c6f354ab9c8603246f354a981aa379aa53c6430d3152962e383d50fa9224e4308892a94740742718288a8db05c42a681a69b7351b406d80d71b71528621089dca93f1e941ac53ab87760ecc9d5549da3d20acaa4ac3ab0b3a525411e549b8ee61f72a4cc7730ecd525e25084a71e014eae15a93aa9c1700b40198e0a8e53374c1d583b31bf210b43948421192952563d987dca89f011ca275493896e0cf2a48c74326f1523e25084951df9523624288d70956376c2448dd68937126c25184a91e01126e6ef849b1bad485690a8240901f2354407548b80924c7aa44c05508e1521e1918120a90b1ae4948548383de07c411f5481887e110425b5349833a06642ce85ab02364d2408c547f923a021c48b547d9d863b2ca3bc66128ed51ee32386491d86012c74654798cde1a6aa3bc4e308c951d602a93a8a8e718b437954718a96069aa37c71d0d2d37fe6ff946d9c0a03446e74b17962e0224626546b83360cf2a34d1e91c854dae0688e1691bb067c0cd867d11ba4daaa33d1e91c4937fe6ff8db923d2030c6de4dff81a637faa32c4cb0946114a9d3c495094e3c5205ec19f03360ac405e416380a2058c9d353ab833e066c05e536b84264dac7214dff833e066c06380b51bfd1b6e0f393aa8da31b4436d863ea8c711142208560a20b0fa42ed910523f61dcca16546183e607c4159545f8baa01fc03b85b1075a06c2a2ed1e700822b3a0a7c14b029e00a2a2dc51b0a81513e1918d64a85b1b64367863e82a310342f9815103854fee206813f037d4fc62f98141038109b62f98141038509a6136839704d14eae0ef81d51601127624e849b1fed4d5e8ab8fd50952456a90cc5d50ef64412567c5db159d478e084832aa3b7176c882c3e90fb935be34a87ba9adb197c37686350f0935ae2ed942c9acb199c1054c238bb6308a6b0c41305771e742f887f2856f0aec1d882b69197042c4654be587c2513a19ec33d17ca34826afc21706b5340e3848c9c9a03042c2a04be583a62f9267dc145032133562f68c9d88261fd262ac5cf2375308e0848ace96bf17349d54acf87d2464a456c3e923ce139c21a486f881251521d1c5cd23f50cf64568be5159e0cf41c683a3287231521d1c38d074650e4437488584920b0c882486f90de07546b5486f871a50e466a83d703964fc45af43a398460f2c1c6819708660afc17282d9193a072c05683fd04922d7c1ed81af0b9e0d24a2b83071aca464c0418d6f1a0203cc3e185e905d64f4444183a3110a1b0c437884110d643740dc82991ada0cd43b5831299830e34a1c4c2383aa0e34a1c8d6a867b2f9419e8c22990310148f14c2383aa356a19ec71b067a4f8c3078b438b9614422c3c3dd0b9a4d5c3ee433d9ac22b3c19e8403286a161a215c3dd060d0cf65f28401115a2b3c611833d03960b3c5a183db035e173c1a4919319f6020c079810919820f2c2158d0321ba1b0c95c84051902092437c8c9b815a2406a18829d10ca216a215c3cb0d8e1fe42df876b0faa2404481887310c2242ca1883a119020c4c202836108550cf65f2833d0df2072c5678c9928b22d6a2c3d1db16b50cf64568be5159e308c19e858719361fe40e593fb1abe486486e53fb8b9e4fea90cc71b230a183c27391e716b543761ee91fa9937308c5ae85e90802072c06688e30d861b1c36490dd19360f6c90c4c9ba3f6357a215c2d908552d7615f918a8b0f072c48985e90802161c486883d0fda06e43c381251872326c5ae9459880a50d61ed92b8987317ac61c4b618b2e182a2c3d19b286a17ac30585b30b9e172c2e68b6116b21fe42c354359226326c5ae8c5787b631462029434867b2f942f484010f8622b45678c23032e0b141248c5118ae244c14e886710da21ac0e5884112222d740dc87ed07b6173c8c9833d0212204c1e58cd098af02b45f24c5184920b1405685eb0bd2100414e886d10d6210448881b90fda04943c38c398c16165c2b14c2383962c5c1ed85cf28ae315c18392b91872101461180ad0df2244c7a98c50922717a420087891225515e2e793e2a8ab0f5c1c1842ea8a710042f487eaa8a31024217544f821206aaa26c6c507a313ec471408d87a202343b58839120e50baa25c5c30fa9512612493d0a88f0b148c7544587ae10ba489c1310fda244c0dc54439106216c1335441870a10ba567cacf17c950fe40c81a4a87b17247a9543b81e606aaa1cc2e5086550de33386630fc150d616c8430a867101416e8430a8630924162826aa85f1b2c2e187d6a85b0fa48fd542b8b86161aa12c3e9035d0e761e394251122109c1cf839d04d60c4c439885ea84b47dc4389424a8531dac87d54278d5e091aa12c26b07420c4a9bfc65f26fd1b4e36e86d30c7d) (ReplayFast.packedGroup 6 0x10404c8e5500863a340228ec3017a0eac11993d51d790eae04c83ab1d8e003405e8e171d9603248f48e2e875700346ff8041013239540218e8d008a3b0c0158085017a195c02a8ed31d7a08cc72d8e9d1db24eac33a8e2e813300346ff8043008a00ac05e849b01320eac7158ecf046638ec02a8e331c4a05e471b80711da6207493a8e969c4b00346ff80411c4938ce0638e329da73bac0bc9337109538ee0638e3a9d9f0034730cdff03364a8a723c4b5067938ae0068dff008a523a1d5c0bd01321a140068dff010a195c35c87410755026604c800d1bfe021405e86571cb600349d580c71c5502660068dff008a126ca47820d0086021405e86571c8e1ae43a094950131396e35c87410cfe0eae04c86b9002600541d5859d0e1e048c7694e47841a00349d580c71c764e94723449b801a37fc05e849b041a385c02080451cb63b3c06f8e609d9f0114a4b8053008600ac9d7881f23f2037ca0281ba81331bac04c86ec9cb7037c780449b817a00349118e5b093602f40068dff0086010402280df04663b3a775c65527bd3b3e7808e6103764f547754e5b817a385c06f8ea69c2f00346ff8043033a16942d5819b247e08f41c987b106fa054c2b1449b801a4e8c05ec0851b7202f424288571c2e125c251849b1dfa3d3c00680432429385e05e8db9010a121442b8e16902b07bc0218028817b02f406d8ece88cf13ac95240bd9b7202140cc819f102a110478180bd005600cc018802f29523c1c72d80a51e720a040db40bd9e0620546dc84671e523cb48f88f29088252a405e8045244d3cb66dc88151e06119c79484411e5a52a402292289e5b36e440a8f0308ce3ca4042819d033e48a49188f3903763cb47658ea70c923d22914d1e9244f3b0c71bc0c71c6d3ce633093ba9e530214783800d2549119e78188151b720214233800d00ca237479c446788ce3c0c40a8f2923e347c491391e91c51489e0428e4387760ecc72151f1810a0eec1d98ecb1c8752747214f2988ce191c7818db91e523b2c7a7804304813d3e46e80849e5347a40638e2b1e523d26029878a88cf3c0c40a84411b7201aca5480411e92031c23394669e9301ac8f480c51c5d119e233806b018e3ca4336872724c1119e22094a90086010403580bd1c4a119c79ccecb1c53031c71f4467810a066427380a304b238a402784669c534fbc7144e259caa031c7124f298b5e16942ce85ab23d248a2781cf031b72011427b819b09760cf2781cf391b723d240428199033e037c04e8f0323e23ca27a4c815088252a46dc80850332067c052828104813ce66dc808501be228272dce8f1cb6198c140820b063a091240acdb901b620547634f29898a139c2758ecb24d63b0a781c08504b20a044628e8c914306640cf8f02902b01540428199033e3c0c0428199033e228404f88dd013a13142758ecb04b20a04761926b1d1a227c40a88c4914319c40cc80431d1a3ca40228ec328f619c426288a108a53ca60518259118a49dc94b4f1d84b20292783c4e709d63c02781c02b006600c47618e8d09d63bc614080a49da716941d987f29d5b191c2294e979c52016474b4e95895a51da73fc67726a2084c14b8e2e9ccf12b46f34e438d721a243a187129c2f12847814de789c64072627ce550a5a3b0a46ec4e7254922664a881cb12e913a60ce819f0c6e18e401441198d0e1c4a042cde709d23c7402a80851e0e046474a803f189e121444c8e7f02e201c462784e9010a12dc78e8f07090a207c40e91f924ea4dcc87794aa91330314721806123d113a60428f0702323a5401f8c4f090a13a49fa88991cce046474a92271e52313c2588f39010a3c1c32a803f090a066440f835d23f2211446a937308aa07eca3c8f490a4e0bfc7a7811d249a1ebc0c84899a44e3ca462784b11e720214783848508ce13a6026804f28d1046608c8de700864daa08cc0851e0e313c24292271e52046479c84b11bce3c74019805504723bc411b822d030a01c47698ead103a52cc38a88dc8233379c0428f070c8e07bc6278485033a06640cf803302323c742208029009a01a42338e7f1cce05c4038881f23f211549b98527290e3d2208cc671010a3c1c32380d100aa02147838033189e12140cc819f0336385c08c8e43013e47a4262806308a602e47568899051e52d208cce170332067c06394ae810b489c7948085267a385a042d2271e52313c6f381191cce05ec0428e95033e0674918802d095a3c7402a84b31e7219c4242819b00e2207438a927529124e3c2a48e7f00c2019c7218ead24ba43c4769832f046a064c0ab4119810a3a5402592271e52313c6f3802d095a3c7402a84b31e7212140ce8199023201c41ae88d511ea3d2429e94868233012c6f3819d0332057c0c28119063a3bc2042cde7005a52c47338049244e3ca46278de7005a52c473384b31e7219242568f1d0ce212140cc94b71e9223d44688085239a211473f815f09d207eaa5bd4b11cce489c7948c4f1bce12cc79c8649095a3c740ce81990a7a046c0af91cca963489c7948c4f1bce12cc79c8649095a3c740bd91cc989f313ca3594b11c860194a5b41338ca60c3c09954b1a9623c1c9138f29267a030470b54b79e3a12546f354b58e2a084aa59d46d1cfe01840638e42a963066c19e84a11bcd313e6278e1723d203047214c4f989e)))) (q (q (q (ReplayFast.packedGroup 6 0x1040504ffd8362464c02092dc9f270fbc6454f4f995202b45ff4f498386468479cc061016d3cb602284688c3717d420a8d67038646843ce80610c353ca600f81589e3b139c2894f158a2635cc8954f0785a20b346374f039ace046405347f78bea10543fb4f018b7e1b1c3ea4efd8e1a18fa6f9c5d51be53b0e3658ec29de30f9404d82889dd702a48d04ed98e120b5c3aa411787c2045a769c6c528953b3e08885449d97115c2a24ec78f321e8c31f4ec3811609aa75ec3e123253a9e38187070c7d3a761ff94469d2f19949a04dbd8096471237ac8011b79123e24486f481f300ec07c4467891e119a74ac673294d3a3e0cc945e9d1b014c9d44e7f892a51d2739c48f28110a3624f828c88f7122423d4227801e089a730c3ff2815371616b8dc49cb71914a3c449b8ca6126a72ac3dd25710ca61f083289c8f0f9c7fe44f5895613d2721c05328210d1607683448497015c9b641ed83da092a712c2d31c4937ae2f48dea9ba70fec6e949a987c626a2264c05f099138fe2df91e09c770f74a28453189424dca01ec03d0a6138de1e9942e822f175408b48c98b9a4f8a02ec05d119138ce20392389187066446148b1833622c218cc3db035d0a06331828081d30c6407444e98cca13a21d1c3dd074538be03592209c57012c87445598812496c2ac87f29c53101c1364e2588261c3410d91de9c2f17bc3054e0ba03a215c1414e05836251740504df3a32606c403b92089bdf08741204deb88021fa26efc21725f1374e2f28f929b9f17b420787f29b97172c28586069b930f949e74dc584361c1c8ef4dc18e12029a19dd1990fd61f9c2c7833b1105137620584dc9b7b0fd437c82c911c5359e2fa84150fe5313e2ca859f0f064fa2519c13f081a0d524d4c77d0fb523761ee88a1880e4ae2417c3b7074e07f4142481d80c64b1240ac6e908691e2e20987090fe11d063cd938a8e5310542fa80a70fe61c149c546fd882a4a3a140c0430502082a37ac0330c8e47343388647262600cc46888cf23f249d422a856f291119d635b86fc8c1343b40e1439b87360e642c945ff806219248e640f98a5e0c3c07c40e981d21d822d7c05324a516ae8fc8845105d13a60249360833f06740cf8814896b1a24387449b861e07ea233c05f28110ece006921c852b1bd410941b78e1e1e748864155866a0852067c4e30dd5026604c81b71bbe373c0aa80cf1b7906de0aa80991b7202141dd81990766139c0db829505660ae42338de30936376c22094a91e7200ac02080431bae52346e08dc9014614b412c93ca893702642338de302aa0ecc14a9461036e36e40cd846b0926126c0229492893706740cf819b0052520419e4467810a05541dd83b3052a0ae43a186b9056606dc04c8db909ce0efc2d7819d0b4a16ac32b822d2806488c9bb86eb1b92375c6ed8259007e121c9e585270a5614b46f78dc10efa051a14ac15501320214233849b0e9a1a149bc82331b7a373c6f582950e51126e23381f1036e02640aa8dbd1b9e36e40428de3093637ac14a87270cda12d46ed844129523ce40208dd71b82127c93044b5833a067c2358493135232640148045096d126e23380850d165242233c1b7013205546de8dcf010a372c148805708ce376c2648855114e126c6f184930cea4d8c6f58df30e864eca24dc099010a06dc0aa8dbd1b96015c2338ddb1b721d34a018dd7090e19d49ac8dea88cf372c6dc84e71b9e3ce47218dd71bd6126c2338de28937191c24f878a88cf11040ce819f0cae1d3470b84e900521bac0f79494836f36e4042800d11b905566dc80851cc2003446e80991cc201946ed80611b8a15340318dcb0cfa16942d58561009a16746ef848d279a233445488a71be620ac46a88c71ba61ebc3038df91bde17fc47a8d670d66378a05ec393047d029602f86748133021405e8099014a0554a478491274d05566dc809902aa021406f80c711ba38fc03291e8814b02640528f4f1b7102960528155036e037c78a41b7836e47a43048154836f05540328608814b36e404280bd013206dc233803102aa029406f81ba814b021405e8099036e119c2358199033e066c14080a509d6391a233c031006606640cf84911c163a3c2738ef0836f02640428db911ba06dc0aa809908ce18240f8846b033a067c0318029087e12d4501446787760ecc0cd82b5017218220dbcdb902aa021405e86570d721d0423386eb0dda139c14081b7010a139c33f87410d721c4c147849b0562182606f8e288937021427384c500aa037c7538f07099246cc9fc41b781be06da233c0851b7202640cc819f013e1ba404e43ab803a4a6a0aac0850756126c0aa84b51b72021404c84668937021404c88dd1b710eae04c81551d8e0eaca354491896651da1d5c48509161244a3e4155813202140aa84a709423b2c74a8ec282ab05540328e2f075602fc70243ab82aa01a473981710766110404c94a9077601941598e9d00a602f43418085114201c440e87151cfe4e1c76c415588820264a548e9d00a602f4042819d0332067c6ff802911424e6c0f78ec31d1a19542508f4f02aa39cc0b88071103e47e442293f924e2131478e415583de08f476585a50b3a16ac0aa81870a82313c3048601146505560ce859d033605549a4945b1caa313c0bd8930813300346ff804501323b0c250800d1bfe) (ReplayFast.packedGroup 6 0x4bbc8f38acf08620dd407482d905be164239cc695295502ae37c939b0fce0a6c14e873b0e7202ac28193b0aa671b1c1e9919b05d2162c3ea54fda3ca1ae4a7e546785d6134a174c24907a61f048fb881306024cf214cc83d107e204c43582e928ce0a62a98c3db080e52d61c7842e9b0f48546c38c710d9236c290ad4b50d8a4852a5ad4b518dd20561f38814a9370f9ca4d54618042006ca30552f84020a0aa80c3e7078128ce10b837b14653c067809501192554b61008286aa371744279951b09e154ae100823eaa530e4ca93c6af0489536ea6d8d1caa4b0a0c35c86630dd5548e010801b016554863b0951f803e006405b551d8f3a4d2aa8dc4570a2954661b28340aa2f0f6416f88f8aa2b0d8c686550f85f60d5a188c2eb062136e63fe8d9e855f0b4c12691cf1b720a0c36b86e703de1f1415783c1004e543aa89c2d3042e102c8ef5497882218cc31c870f292d18ee31986390e1d009e31d802705f9543e10d822d045618fc3b9950eaa23007c008809eaa1f1d943db550d9a3a38fc68a550b86c63472a66d0b70f0e5332a84c3cf1da5541e0ff8246aa0b08043c255038f4a1ef2a80cf010596352a84cc5d3213153fe65486f91b3953f63118710a3af101c8eb52af85be101c1ec92aea9f704b448754f986fa0d5aa7bc6e50e8153d624a867d23a51b962eb86e4a9e70d8c68d54f18ef61ee2a77c0a705524ce23d1c7a327191b9637294ed8ef21f629c6c5d7086a1f7436a86e5271953ae1ba842ca9d31a0c31f53898ef61f62181c30906064e2413243a187960e82a73c6c30d9210d45b24eeb8df2398414e85dd1dd5347e68f8c8b07f632f2a72c6b30489538e5dd83631795538617292b6a9bf30ec1b18c4486d30d941b48cf6a9bb0be46ef54db99ee201c68d54d99926201c65c54d783361f1c20a85f52672029c15d81c327f2056407683c120bb0ab403e483187ee1be42f2905c874320c441a888310c20e841808264921f0fec3c4890f1ba5535616c84329117222c48387d099db33a43fc8ceca9a71fe437c9144a9a3197414354cf8f0e1ef2a66c7690f71532e3bf87751df94446889872b222153263bf87bea98f145488754c581d20f02a61c77f0c7d530627f9418a3ff0084009809e8ee3101416e91fe8edb1dc430b876ca97f101472a4efd8e163bf2a5ec3c704d552ee006811aa9730ae415a8063254522966ce85031ab5134626888a528554d1e90891929b0b0f5c9a34d7d9afa36126b9cd731b3952de47d90b6a96b1b2c6c254b384a6024c94554b1814206caa57c25d0fa152ae281873e9e0f3c1c62282cf1a9552a6363946aa40b115c90254a78a2a44a2a4ec65f0dd9525e0f981f1056952561e982cf0d8e242ca49d3170fa1518605a9460a923198c376537584360ada0a6c7cb26e905260a681490051523e0208043065552361f190b0a45b1744916547d882a4a3a976c00d016d095e9768b1f0112316a03ec07d04ad048e2ed81991ad6048c35c80a6a5db021c976547b81161b242de858ca3931b1c37c8f46942f06648e485d9142d51ae1e9826b262e1f5a8d9d1b328d6324aa3bc7690fae16fc3c18cb0a8eb170c36287d6a6bf0ca41d79454911b0b0c431c2491c6d16469af83c089a709ac9e888630b222234269546b858e0b0c62254698b8a02242c65467841a0d5a9b5c6ab04850cee1ff886506750436086936aa8bf01840a9545b8d5a1efaa25c3ff0df20a7271bc3d31c6e4c5c7614d1f87ee0ffc68f54478662220a8eac40723a950be63880871709482612692088b1b13fc16583ff0df21632091c7c51ace029c2fa86870245504631886370e1d502e2d0809101010bde29087970eee0bdaa04c68f0f7950160b38f90a7f3070c03091a082270f7c089809503554fbe47d91991ba54fa62cf81c2a7bf4b840df53d59c9a37e405f8e20a79f4de495e53cd8d66090a9e5c6c51a5949c62fa9270a757121434d473d8d2a1cf29d3c21f06ad4e8e3cf8d66a73717947305221812a0a0a1b3d22106ce201c68e538ba5261dba7d2c5f5082a3e929c3c77d23b5478e43184f923c54dde1d7928ea6e71e0c088832aa6df1a1c3d5536d8d92361a394c0a70e021ca26bfc4ff1afd048e8e48122a6d7080c195536187620a2a9acc6df08694a5e20a85f5252d03ee030818a81ef1acc3df400381f6000c07b53498d5e1d529a0c11105ea4cca8f4c70d0e1647a2952c7cb04a20f028f1c449111a13428dcc3e1277e2f948dc85950b661f4c3b4832923c60ebc952433b86760a6a6acc13d1ab14cf6363824904cd494e9298cb8a66f2c2c0568b30a66704dc9ce52f98a364c8a952d1a100864b728dfc19d05ea46fa914c0b124510826104810d06554a6e88390cf066a44fa94bcbe5251f468403b8f48a22b444c88b87cf222949de2fa91aca4e30f04935d1a100fa3d22081c103022600a2930c3f107e62eaa929c0ad182d48fe2608f489f4b3e9403193329e030b1c1688cb88c97188c3254d7d9da6316c7808d7c8777359c3cf861a876f0edc1d483bb23c148a60578028a397070c8e5815885ef0bdc3b352278d661eea910cd1b06ce2bc290ac6c718b548261698284a3e30bd401451e9944a18fa6becd7d2856319a874d19321d206c28f0d1d126de0f028e2c3f307de2f2a8d9c2c7059a30a27c9c3f11f2543b603284b6a1d3)) (q (ReplayFast.packedGroup 6 0xfa40cc87c5082247441368a2518be0c4c1e3873c8fdb0b9c40095548f472b7414d45c1a5c60a6a181c3cd0605163e1c98190886b102c6b591db0cbe1e8c10b92dd0dde095435c82bc86272b3c07e954f27f50c0e2e08f50853734e412bc8fd234602ac47e94bf11fa0e4418180ab07ba23f41838257184635ac36191e70106164468f8433057e10d456780f323b61da42c7831305363372189c6f9159e03f4a2e8c2323b635946b5865f23ce264c4c88b932a6e02b496e86ef18b61ae427f83128b1f02ac12b91db060623f46118d6b23ce164456780fd28ba359432f89ad135654dc65192dd0dde13fc35c94ff1e9e0c4e289908e85370f2c17587c30df20924a188ab310b6217c2c7919910ca21cc3f6829b066e0c4a21acc3b1916330c5e586f904920f2c64d4257815623f41818a33297e23841ee8a79153e0c1c39c83fb0f86225c37c82cb04922acc629838328aa0ebc53c8a9f086a1df43ee832701ee175c102833d0a2e095c05186ef0a061ae48274ab384920bac1e5941f01824f42470c195032e2c2a21aca79086a26a412b80a318a638544704a9f8d86539c364843503962fca53ccb1f03962e4a519c0ab11ba23f60558303071e0f743e18433085e0afc1f684070806101454f8611157e476c6b58e47159e479c3b486c3259e03cc04188fd0efa2aca47ec24905d60f2c9e89431032e217c53c887329550c0e05583dd0f860c0c1838d1b07f60e441ee83071a3610cc21782bf080e101493f8c17197235ac72391e71846065c3618c6f010633a412488e187960bac9e84303a58e2bc40ec8591170502ae0558393060502ae0558d9e83ef197c3c240ab83ee367405588fd1466238256ec1dd16e128ce16881dd1b660b4c78a919516e123f60fb80ab1b6602eca7f88e103ba2dc48ca8d730a2645fa470c0ab1a7107de05581f711bf34e444ac1d317fd21b62ec81072aa1210609c94dc86770cec0ee81d316150cee5a881cb17b907de0558f07060636cc19d841104da07dc69c81dd07922dc46868d950e7a374c8ec91b88e7b0fd46868d952aa60dd644a8dd283ef0cec055830327f646b405785951a7207745b88a2514660e9c87481f503ed0cee0558f071b660b9caaa43258d8e4854a6f93bf18650c0e05592d484d30f241b18e3f237a49ea0fbc3a705f2230c91440ab815607dc13492af07222bca134c1f701560b546ce826906ea347c192919507221fe454f83030df20b2c27f85c30d8a16348bd873b01820e5c8d2432587221842181cbf3039e2b72134d2af015507de8cb80ab91be0e4439e88df1b3a10cc15f80ab18e230640e584010bd22e141ed842f080a32ec37c8249015a0a744368841037204940c840ab88660afc39e88df1b3a1fe40558b93039610042f48b1f07b60c642178c67080a30a437c80ad1cc22434488919b10d638fc14e8c33072e4efc8bd8d7c81571cf446f8d9d01560c0c0fb840528aa10bc5dd83db11c107de36383d30ff210cc15f88fd07b60c6421783af18d60cec63d810917ca4d7c192808328ee07dc1344c6b9986322c68a93bf28f6341a47ec3d30ff2225c19d8739968e072c5e543038156367436383d30ff210cc15f873d11be0b6468f8303063223f419d8bab196238fc47d89032332205c6f5878723de1ef439c833c91fb2f2c645950d015a23f2181c3d30ff20c0c19d889681571cf446f8403060e51541ed80ab18a72eec470c1cb167909a698b82688157237c18383db065e367436387f908660afc39e82d9112e0ffca699533121a219c47080aa912f2eac0e58b308e7b237c1c8873d1b3d20c612488308e7b101c21783db29fa237ca2a8e291b3a1fe439e8cc319ca30cc44b8b3c8e7b36743fc8433057e101c21783db078653f446f8e2905b232d458f8c2918d61be49cd890d1222466c40b90b70ed203dc62987bf0a061cf265ac7f906060cec5988cb5112f4fbc44b43038d8e347c3e18b471916021c2e382490606534aa7ec8df25e30ddc676c13f0321237e46f92f095672eec0e78ab295e72bcc0e78c18953f2eac0e78a9e957f2f2c0e78abe91bf101c6ce88df288a30cc6758ced1dd60f4c16783db259a4bbc16c837518f60cec661544587025112775cab303b22cf246fd5311dd50cee37c87c30d8e092419d885b11be50c406c873a9dd73bac1d0838f1b3a2a2c167955d0d8e0f3c3fc87c308660b64aad86f929a609241b2833b14c223ec44b4eebaaba367454586c70ff2101c1ba94d50866556c15f83ff0492534ca99890d10ce3baaa69c7f929a653f48a14a8b9516076458f555d95e607645c2555b9662076454f43a1968e076455f4303832a0e8418181a491170f64898425b8796096c1858301111555661ee9098aaaf0f141895555817653fc89a5553aa2a33729b6d21526da31c2aa8c0970359377e17c8ddeaa9f5174914554d827e0632aa5c27d05cd55261e4917aa9e753cc67440ab849202aaaa1c7972a85551e3cb85210abd55163cb87a10da5550e3d086d08ec71a343b1523f8b4248faaa0c2490796204a966c3db25991b8e3718ef0aa7f1dac604553d879e1f5aa9dc28123cd1e8e1c983e9271a1e8ca9cc6a50f79377e1be8ddeaa6f0fa4049938d005254d63528221048552ae1b283128bef17dc2d853b19aca090a3f3cacf28ba047a2c8cd6b23b60fa43e28199080e) (ReplayFast.packedGroup 6 0x32ea076c0ab082a17d40e1933900fa048c13792cd014e359c0cc87c701de3c04783870b055a0f948ca91d10782095c0768113105e046431486ea81df02ac3e3807d0bea029c37b812304de4b341a8933905364e7c20a81c3033209c419880ef04de09c41c99117015601f42fa80a702464b3499c829b273e10540e18d670332095c11f83e5086a1acc35591e5068244cca7983252a1633aa138c26f01de02ac3e3807d0bea029c37b8123259a0d4414d82710c3610542fa81c305764fe40ac80e7004a359c3ca80a70f8e3bf478a86ab0bb244b40d68367239509c66a581e115e103be05587c700fa17d405386f7024609bc966835126720a6c9cf841503860664077827106632f941f0833100ee47446ac427181de0e4c03e826f259a02ac091829b29b617d40539339273e10540e18d670332095c11f83e5086a1acc35587ad23ca09c41a094f3100e0d8c67543418156029c03e812323ca09bc9668d4b1a9a348c1928503294d09c6055807d024609bc88a91131b621cc4a63423fa67210542fa80a70f8e0f04156926a81df02ac20a82bb0f8e01f42fa829b03864fe40cc815901da03bc1f283c1049a49aa077c0ab082a17d40e182bb05364fe40ac80e701de009403e826f259a048c92a83691ace1e543e380a70dee0d4499c939f29ae0f8413884d90e163bf435581e11a9608fc1a0856f0f5e4e4c6a044d98c3602aa1c0c1ff24410d9e26f84d922661cb48954123882a06643e383e923a2048a1a0c6f126da144c6b99128847f08fca48911084e30d9c92a426f87020afc05580a70dee17d403e87c704e246b41a094ef1c8e3e941f2835104dd0e7604a810703550d4650b8a45148627cc1a8954884df53bc20a85f50386359c137839d04ad0d465228a43100e27ca138c0ab082a17d403e87c706a24fe40e182710e7b10549d182bb02b109c61f2819901da039c13881aa86d336ac6a388071b590d461c083410155095e1a8825686cf0da41b38cc8870302ac03e83db25de0e0413acd6707b64bbc20a85f503860d3c9fc9339014e06643e382570782417413881ab057648d203ec2750e7a1e8c3b2833b0fbe02ac2fa91ad014e4ce49cf84151ace01f41c98795047a091410086b31dfa1454452928f0fdb49bc7b980d71f7109d639e833b015653bc03e8275073b359c05386870bea10549fc933907be07f49e742758e7a0cec05587df07261d9420a85f5038646b40539339273e359c0cd807d0f8e0e7412b827104de09d412186b30f5a145445281bb0fda0c2c82880d11fd51fb681c80d11f891e8e4a881dd13e109be1c9841503361f1c8e892a507821d04137936a8ecb254c0ee89f28e7b01f4a8b80aa8e73003c97646e7801e003405a45c1803e006405945898756008c05943cd8dce1de43ed43479e9e144c6b9907a84cb12dc28a4119a452046203ec0ab00fa0cec1a09339014e1f7c2fa91ad273e359c13283cd13520d1c9d943cd8fbe0e4c1e684350cba082c0238192886b0e4c12243cd872608f21cecb3d03ba33221a0d4ef05cd0a6e9d180aa80fb0994055840900fa395430842998daa53da03ec0ab081209941ee87c70336359c05385f51c764ce40e1807d20ba0f04a22825781da0c4a03ec25700f90996132829b01561f1c19d819b1ace029c2fa8415267246b40e1813720ba0d041c38347073a0a641d0cb8503ba35321cecc4503ba2c7a1a3c33b082a17d40e18137235a029c99c939f29de0cc41a381dd12a62544914434793e627c49144331870e080c11e4299868e1b1c1e987c101560cec0539339273e02a437b8f0705ce0a645a88b31168e3e4c40382491dc2445c87e8331283d0a660ee808719ee0a6464943479a9607745c1434187d64b4a189c76505f9099614d80ab081251541328ce9186633ac6298b3d059e1b1c1e980a70bea4ce404386f7235a02a41c68cc308660b6463d829984920fdc48042658156102414d82991b622e14638942f059e072c60c8d67014e17d499c87870dee46b40e180a91a3a04941328cbb053b53bc8c5426585d60f340ca824907ee0a74a0f886710d2162441991f710f20694132830906810a6662f829b06260e3421982d9112e092447080ab081210bc1d382bf079e1f0415d8347266e2df458585e707fa0a6439c82eb0262550441e81b885330ff43cf829906b204940dc434783962ffa189c29b06261b1c1c6843305b20afc055840928aa359c05385f526721e1c37b91ad038602a409283470d0e0e721a3c6c7079e1f045988b4704920fdc1758347053a162c433886923ee466c43c933d0fae0c2c1a0439d8bea0f3c2e380871e921c4c9bc928f001e189481d820b203e0c2c184943f2a790d1e1fb8ab286270e3421982d9057e0f3c3e080ab170649fc65c8195014e17d499c82490dee46b405494211a350a6e3ef86112aba2a2c14d80ab081217d40e18125267202a4a228eeb0626556ca7792b686270b3c1e987c1014e1bdc6b3878704924e8c1d082eb07ee507c14e819510d2298443c951885372e0c0ec8af084af1f1c1a3834f07820ab437e407d8f8e0d1c1a783c100fa1bf2055cda101560a6c3d18257102a391c6ce82d110023c5212bc0ab0f46479c04185c1159e03cc6b586c323b61da4611945d0536074c12b8f071b3a20043f68313172625d44bb8bbb073a10d4a7143139846))) (q (q (ReplayFast.packedGroup 6 0x140427e8d56962b4bbc19e4b138ba214fa585c01929752bce5798185094244f2579cfd51f92121c0b98fe3214a3e72439c3d710e610ba578c5c915e11db6949876c95e314fc55fc59f0c152ace1ee87da953f17248cf4a8b8722516a138c00f001a09c2543c2eb29f529e620885f52672070c09b922885330a8414c8d66948b0f749ac4a4386c6109a519c4130fe12896341932c942f1b549f949f3872603da1fcc0311cfd089e0cc8226879b0f9c1e6432587f20c92420c37b108104361c3810c935b040499949ab8b92385a24dc03b0935264e1fd8c7e93230fd41f883ef191925de1e987d285eb0e2c9b940ff81fe0bd22efc5e10bc6177c60a4953882e0f024a8c0690901240600b800d013923f6348863e91f3011423244df89d6137a470c069038122961618c4a90f30b1c1668c2c90e70ebc1d2832690d3007c00880a081d703ac08d483f83de20fa433c5db0fc121761eb929c8207040c8c9483f83e60a12419d48f25b90bd629182f4905f20bc58a82c7162520be16682c3165120b680e846121c61994195481d8bb6479c03b8e048fdb196432e832681c3196c94040d98fda49bc06c80e11ed91e9e0f7882c8f471a3c9ae86088b1307bc2c4476581122bea398c465002618fa30dcb9118261b2c5f842f585ea2a1a2e9c62328e502ce007800d016516260f8823c8adf198423044df8cc23cb2207c40f0f4e543a26cc4cb1899134e0458087160510d61618c90876f0f840cc91d123e20f021b4c2cd058e2e221b3c5f914dd0d4600b8f28868f092426943318032003409043258bce04c40dc42af8eea530a156d43110ba3982150c5d327110a6e1d287f2838f066c1a081c684eb476c9bf8d6a84e3481c0c9426f84ea4b3211fce6123b23b4a0add1d90fa9009e013823f1a720b446ce40ef87b653aa076c409288902ae1ed945080fb548c2c4863e804f03b403e80ab004e03bc209946104de476c3bc877302b647a43f8415b80fa09bc8ed87730ef235ac055938701de104c15d802702b61e7c3cd87af0f5a09c412294810536521490684d88537476c3d687af0f3e35ac1f49387048a091ca408281055e1362138c515114a4cb4887911f224e124c67f8d2306c6334a137c0ab00fa009c0ad80ed04de29bc1c991ed04e109be05580ef08260aec03e802702b603b43cf87950f3629bc137839305360ab4138c2a104e10ab61c980f706ce064c12393bf0216199c3c242a18a2a229469c8423221d0a6e20994610f8e1acc3558515114a3bf41db94b90fd909c628a88a5225503be03e802701de4e1c8ed8d6b066209c2077c0ef04e303b4055807d004e056c537839301723d3c8f682a081df03b4055807d004e056c53783930f3e1e740779117064a3d3c83c40ef8f3a1e7c0ad8a6f072609bc1a380ef0536536c1b483f7017241bc2118bdd0262179c0dc883f10d609c4359876484e341cc138872326220ab2192c0ed103a22dc19290fd066a430a198c7af0f5a54ec12342ad988a201c63842a18a2a22948384271a90641cc12387230e56080483b90750d721d020adc3db11f1009e076807d015608fc0ad8351082629bc1c982710fe21fcc15082a5055216548dd80270662343421a86b30a2a229415680c51fdd0cc60768a6f0726536c3de86b30a2a229415680c51a72108c7e2427181da09bc5378393068e4ac4055841305760b4c147807d0f2a1364138861b0f464efc39883310182317c0668d3903a63064a7186c7227e40f42739142866301f405582d30f4617641c98413212e137c198856f01ed0cc628a833089bf0e4c84e8725212a145426f80f68e6317641698413295a0a8c39885a10fe91e8e9b68d730a261bc48be44d98f361e5420987c7270e1362138c0ed068e34e40e982708ecb1454452938520f51cc68dd839310da1cc49d880f68e6321b48dd83930a2a090c715820b0cc613b2013c41303321f1c1f491db0ef21dcc8e883c1004e3bf2156c515114a0ab230dc0ab0f361acc1188237265a145445291070376459c7f7803129e915be15282430cce07bc77e44df8fea42742cf871d213635b49178d0089b306641f485db23b61de48e8938d23c20c4c074801f002252c21a8c15b047e03b47a7835101da0d1c537839305ce01f4905919509b21ef435990e1067a145c281915709423fba26cc35101da0d1c537839305ce01f48ca8e4729b613643598231067a145c28180b9055b424c156907a89b30d440768a6f086b0e4c3de435181da3d3c055879d01da0d1c537839305ce01f49059195086a0d9c1a8833d0a2e0c942819095103a22dc94d443587261acc870833d0a2e064428188b71f021284840435185ce01f472380ab0f3a03b41a38a6f0726482c8ca8367067a145c2818351017241ec84584230e563504696908d08921ae4375866121010d4605c835086cf0e4c07b8193032203f4274815d00d212da1a8c33d0a2e140c847872321150d1e6a581d3182d0d0612b83c08663229484a432599ee074c5e542ad866e41aa14dc0ef24a602b45ee8271900e30620adc23f01da02ac207879f248a0df40ad82a529f207d417d87bd0d563bf4137c97703a627ca0adc0ed01564914a56879f02b60df411f807d05ce3d3c1f28e470362465413e83471ae6144c84a908d0846352c9e58d4c847f01f4055811987b61024a5a40efa9b2) (ReplayFast.packedGroup 6 0x3be475a83351d0d187e30f8dd9092a3bfa30fc4870942377230ec7cb0f92168c3e386810f56518c31f433b8db60cea304c7350e4e3d722c0c75b26d1156e346855d0f55155e344871889231c9476486891db512263438718883b1f2c3e481ef087e19a431f438d8ce219cc752434b8c261c6c05d42f19e363c142458de48523191c3228f0c849707a428386be841b0f743ee41bd8e8e06f428580a304963dd20dec24b0a16028c3a1850d0e360bc40de820d1ed21e4c148420d9eee190c106829189263dc2106d34d1ed60a4410641bd8a1a0cf412581bc86872afc2a142f18e963db2125c50b01461d1c3a1874b0a1a1c6c12580db2062408c81984ab0bf23a5446988bb05e240b434488d7265a01a42a4901302e21602178d33b1d290a563328a9e8497142c05187470e861d2c286934d04960a54824902d208e190c25582f1206e0614478832f018e4e7c80342f1818e401c158c37d273d0a56286850b0e961d0c3a380a30e36092c338849701b640cc3218699119e235493a835d052a52242a4805526c64e3c9d790352026403c1a6806724690a56814848f07f240ac80e901a8497036c818420d8ce61a5c4678715049613247b487931ee106f63a5850b01463db43a3850d0e3617bc0658f69041a06f41238241273e018c1a58608841b028c7ba8f6d01963da43c98f710ce23dec212901d1ede122492588cf0e2a49d41068f6b273e0ac4115914108662b0c0ec882e841b17bc10684c921e22e0c122828f05860cbc2a48c3d080e00dc1c6825f86a23d2208dc11b28aa04820fcc64709124c4a0f6c3db035506f633f868b048106de339829482eb0f64171843081f3070c19e40c387c61734858407588121fca01bc5ef080e070a004c0330c9a1152001c003090a1ec4579800318d6314c01b8075001208c42508fb2811f314c6388fe280131eb43e78003006e314c6358075094203e48018fbf1f5600fc0044075a2063f548a8823127ce44740639088806f1eb43d887cf0006121403a9163006e08dc6298af31faa439c8a88031214a023c0ba4037806e455c88e80c32112031c7ea40c3a7ce314c8a8408f866a432203ac4850942121c03a90a51fc501d63e780030f62121c2508485011e01d411b8c6b15e63e747f18fbf27ce0cd402d8f870522083c429888106da107c7df408f8f5a128480140758f9e14ac2508fab061601d47ce403789ee31aa001c003006e023c0618cb081f308b47d940c3894e48ac7d9408fa20e48ac6584037800600dc658407582e603e201bc003006e3cd42538df8806f1eb40018037036e01d424290a501861f3c355868102e606f425381bb03de07a480e852701f20c34856932d087e023a0dec0370f5a000c0db8075090a4294061843f0f9e1aac3408fab03de07a480e852701f20c347c8932d011f1e5c2ab808f0c7d03e619a836b10fa03e438a88a2836f4604253900280eb1f3c0018485214a030c19a86ab0616194c03a92810a4e03e40b9836a81f321fc43e88e70e2a1872061d0cf094e3e72047c4bf0a7501d60158049193605d201bc0031e6e129c6fe4003887e1abc24286ab0d02500c00193e700ea00dc1da83ad0f920ef43e58e4f036e18fc3988f5d03de07c4271828b1d363ae415e8f5504c60a5c4c1403780ea000c9f38485214a1f3c3d680371ec63a24726817324563adc6fc8335005a031c0ba8ee3046e3a6201bc485000600dc00184850d020eca03ac003280601d4915902680eb500c3e784850006429480c81731c421eb48308e23066a00dc015804b02ea408201bc0350d561eb4340928108ca138426b853b18dd00d62ab910c80130c2c9fb884911024f6a001c0032806034424a9048800700d43d68cb50d561f3c0049403090a3dec7d98fe3018608dc646830b0ca600dc07c81fb065e0cd4421884710923e7438a882710522204264836f00ea438423285270092000c7c84075806e13142718fff04c606f403a81dd011d06f626b828f1bf237f47c381ed1f220124940853b0ab606f445b41ed8a5e000e0d1800281f3499487840c39ef6035c7df403583061f3a004d403090a08b41188c8d196a0024024928108ca124429384c5030600d424a8cb8806b0c2c3298fbf1ef63ffc0fc825f006e211c424817511b223a419780c30ede3e1c30f939f0d9a1c848004009993631fc07c8f911ef600d424d8175109200249e940f98062330c9fb400987de212447488291086194c1068787198637dc6fd8fbf1f223dec20e852f01f2097c3b7800901ca0bc430f8f9d06864d7443b828f03da204a661c84b06ba0fe465cd12501a6412265ad003092a45c2658ccb1092a129c8b34cb19fde12347f14c9b830a05f47c84c8d9f5612548754c7f86120c2c85a4c7189424542635cc6b1faa12647f74c6b894e12848ab4c53890e12547ea47cf8f623f243d88c530f621f3ca018c6a98df467c9964c6b81ba44fa629c0d120791f3e3d88fc90f9e036c88b47cf8f6244f43d691471f9214c444f882500661f3c11890ff189b014c9fa4b838cfa4a523e7c7b1170644f23b6c7cf0ed918763b7861d27b91db601f852b06161db49fb4c3382da3e52616d13709423f0a609c41503852eee2e58f529713172c3054b8389423f225becfc1090e3f0a5a8cfaf090e3eb25a3cfa1090e3e8a59ec1df16192cc62f592469653)) (q (ReplayFast.packedGroup 6 0x3822247c41d0d123bd43418eef0cd6184c2548eed1cce211c77941eb82ca3b9c20e81eb0d4a3bba0f5c1651dce10746ea8ea100a61a5424b8245267e19ac3e3871b0cf23bcc38e872d1dea3bb49ad88cf0e2a5034109416582ca3ba40f58eef091e37520f5cdd502ca3ba42458ea103de08dc32e8ec103d619fc26341eb9d823a843e587c90c7e07ac263d3a51de907ae35781a98f8e50420b2c7cb0f9207bc22081651dde1974a7441659d4207bc0158dd500a6059477c867b08821a54251824503521a2477a81eb249611f638d871d0cf23bca0f5c05311aa0d740c081b48353191c33d8dd5006610dc02981eb0f961f243e381ef0c7e198c3338ef31dee4f1c3ad88d1119e4e0c8fc87150d6e131c1098ef51dda0a3c3a5871082cb11043e585ad0f920efc2d1859b0f8e42942ae868d0ec612143d586410d560cbc10a8eee8057187411b802b1baa3a847778e7700a619cc0b28ef9035211f4773932f11aa0d740b881b488fb375411b8eef0352014c3e585ad077e168c2cd81ef087e19a43b18ee9272a168c0f7843f0b361f2c2d683bf0cd21d8c7748dd5046e3bbc0d4867311ea3bdc23e827926b63bca23ec5a303de10fc2cd87cb0b5a0efc33487631dd2513c72c802f28d906a625184971dce3ba4346841c82cb00ac6ea8ea100a639dc30e82371dde4cd442a871506ba233c0b284ab1cb63bdca278e59005e50520b2c61d046e00ac7778ea11cee4cd438a88cf0ce6375417082791de6059424b8ee9096a211c77a41658c863a8473b93350e2a233c3c386730ede1a6425a871d1de9049e016864328c900ae30e8237024e06a40158eab1cfa014c33d938102de21541ae878d1e0a00cc038848505e246c417f81650c3235941058f3f0c464f944774165801a011c732847d02c91e3611b8eab02de186471582ff2361186611b861784ee01760688e128057187409381a90056017433c86171d5e190c38e84ab0c31185e02e86790cde06a4029938110aa1c541ae88cf108e3a040b791b105fe185c0da8f088c2f19e4715827701a2386202ec66f03521c6c170805d0c261a5c25484a3092e185c321836b066e4e0442988c10f1a1f9478987459c560bfc0c291b086d73aa47518ea51cce3aba02ec8cf11a6235438a888106ba4e047388051067205bc1b581b505fe38ac751402b824e19bc30e81a90f0e08dc02e802b05c2204c7388eb100a205bc3a587451d523abc25486430d321edc46a944f06ba394401780709027017402984ab23f900ae02e86791026190c740802b1d5d204e3378697119e1c5430c938110523ac230cc66f0d2e186402984da8c3323541ae88cf0c3239c419c816f0a9e4d1202ec66f0e3619e44098eaf1ce23ac432188290d36233c93a805d104d20a624b8827896a3a92409c71b0cf219bc02992250e2a233c0158e831d024d6c24b84b51cf519e63e587c50cf100ae02992250e2a233c42a835d0cde05bc8d882ff0956136c03880d126b61904015820b04f209dc70c44b58f961f1c25a41a9846e37946e68dc70352204c3e78ded0d12377424988cc90274cd438a88cf10a6230419b86730d2e185c9b447cf8f961f1438d871d1bd219e613c949083534cd438a88cf0ce61f2c3e487c703de10746ec864703f21a5c6ee871b088218fc3318de90e3a1c3c6f641278c3a08dc09381a91bca37346e38df50ce619e43468715083a233c9338dd8835311043e585ad077e168c2cd81ef03523aac7388eb500a205bc3468763083a199c7518eb30f9e06d20d4c053035219ac3468f411d0e19e40b788550e2a0d7446784ab102506d625190688353014c22087cb0f9207bc20e863f0c82199c0d488270ce6014c0aa869b1cf23a140da88d0904f06a473e8f051e7e05bc019847e8f9f207c0dad1f90a6106a625584a11e09049e30e823707720ed41aa8127083a187c0d48827036a37946e693c51bb106d641387cf0369209e3e487c71cfa3a1c73d8e79071a1eac2a48471054e07e23e7c33502de1f3c46386791e351f3e3e487c710a62154994835d268a01c42a480330f563c3a0daceab1ce23a94751816f0c8e506a093c1a90c3a08dc33587cf1d5637347388ea5092e06d40b7849701a201c4701802f04ee3944a278eb3261e049c46747cf8cd606a430e82370f9e1a1c7a08df51d0e3c9424b867902de215438a835d119e204e0688071261e387c0178f5f04ee513c73647cf8352187411b83b9076a0d543e783351b8e39f473d8497272a204a3e7c5a30b52158433593b90e2a233c42988810c4608dc3e587c51052204c3e7828f05a60b6c3768827105e37946f68de9108f190ca3748278cd6209c6f2935b1bd1209e311866b02de474c413836a90533c6c790882924863c9a414c4ab1bb91f3e33593b90e2a233c42a835d10a62204311823710261f3c38d82e1105220bc421c4931bc920be0b7849706d60bc417f8e2a9053184c6f2816f06d601c4413c2ff0056082a409cdc71cfa3a0c24b92431d151f3e3e7848525191f3e2d183b50f9e204c6f68f3d092e03e2409c7c71026153468c48138df2153468b47cf8a9a322230ec2450d4a1872366cf13091637f230ec1ef07720ed41aa82450cba18743e587c9083a1b3431f476f9d4239dc77488cd1df11b36220861f0d66168c2d484410ad20ee41da83550f8e27345048a110f12) (ReplayFast.packedGroup 6 0x1c20d3d44f0f7502960bc88e523623cfc17f8d6480bb059401681a91d56049c015824500123d049c0885506ba014c235805d1e0a0bc401993a880bb06a40168127005605941228eab001211ac3e3841d0d26017405282d3017502963a28f4080bb3d041708e2b0f6e0bfca2791b102f23992004c5a3001207bc2cd87cb0b5a0efc0d38f05087e1d8c78d8495034e3c1420e86871e7a168c00481ef0b361f2c2d683bf087e1d8c78d81b7014a390403080e7246201dc02e41b780a6399487293ae834f0024223803303d6069c746881f23f2081479d864d036e4f24a278e64840b1f2c3e282790de6513c26284511cc9069e22381a703d7121485282f0834f3cfc019853100a6069a0dbc03300a609dc70984cb08a6069e44f88252751002602987c90f8e188c3318667040e19a41028f3b1e7e3c1401981b71e360bc433e800927720cbc3d58549030a069a0dbcf051e7e014c3e587c90f8e42942ae84850f560cbc00493b9041e19dc1478f3d0e221d2c25d40098066214442a91f906ba00f400480711cca149c0af92e483531a940f7865d01aa08dc09381650f961f2420e863f0352187c76483ad076a1acc21694a11e4d06a62d183b50f8e0ee42d481b7091607ac1ab81a90d6628444e687890abe28220d4ceb51dbe0ef41da86af0d6606a415a8f590526268a0f5c1b70916166c3e287c70b521abc3d686b30a7e282c5068a11140e1fe42958f64836f3b141d683b50d6610b4789861f2941049e016816503de379411b865d0d4a107406a87cb0f9218fc30f8dd1075a0ed4359842d294237f206ac7cb0f921104a74402d82ca00ac1da83b90d2a091401680d51b9a3764339864725d23774093800100ae36fc92683571bea0cdc0db94130d2e12143e787931bd906de6fa86470ce61f243e288d1119e47e438a88eb04220a3c0db85490f221d6c24f84831be211546e1866704f506de0348647075a166c18d92e1036202dc2428d6f001e007c1a884550326149ca434127a5d2377433987c90f8e4fb44678715244a4ee46fa832f0ab503560168695048a059401580d500aa11ec24b80550ce23a8c0938f0f03d606dc30941eb892e015433887c7119e1c5493a8213277211c4147832f0a924d5478580a51c72018497080d11c19049e9c0928903d503560168695048a059401581ef024e3a8c02980d527021c5446784ab03d719cc8fe81b7a6b61c6c33c8f0881ab3bfc3e487c71e1e03542ae868d214a19043d584852655049e0b2802b0c8e128c09381eb036e47e4468869b28260e349268eb4836f059409384a30c8e0dac1ae88d5282606da1b5c165024e06dc029817f036907ae25186470cde1a6c46888cf23f21c549c081b78a623aca093c4a30c8e00cc3e587c90f8a199c0db866f0d36234446788d523f21c541ae937d08a64e0429384c50f0a080c0fe83230de639447578179024e01c4701804f25ba38b20dbc6670946191c3e585ad0f920efc2d1859b0f8a07bc0f584410c7e1d8c335869b11a223548fc835d26fa06dc13dc52706461e120f5c4a30c8e00cc752941311aa0d740f541b79d6a39b40298179036903563e585ad077e168c2cd8f0f1dfe11043b1402d82ca1a5412280d5036e131c13d849708ce123c01684db0c8619147a5836b1d19136e01681852399131e13d853d098d123e34a8245091e10743e286430c8a38747a5827709d6174a247c1650d2a091406a81b704f6119c24b92ea88cf125c02a841d08ce00b470182771c56513c759864511ea233c93a90ef1d6a1a1c75880591ce638b475484e51065119e0c2848f239a09e4322944f1d6509ee24b805504f6394401793af091e0dae1ae880f0cf109ee0c2849700aa11ac20e869506d612e435a8497005e09ec7318857113639a473686430d0e119c735436b830a125c20e804b06d600bc13d827709ca226c96e8e6d1c4e1a1c0528e6a898f125c02a846b083a19ac334804b0d2a1f243e2846903d21e1425c850905fe07f419184e509c609ec247818500e2474c410828f110215fc173448f9d5e061432191cc88fb4b9c987436b892e1d2213dc02d005e38020dbc0d50d2a09140b28dcd083a124c44d8df50d0e37b43e7933e81ab1a5406a827b1bb9035620e8695048a1f140db836b1e3e09e433c85d30e9e13ac78b80d51c1d0dae34a827b8cd210fc3e585ad077e168c2cd81ef0ec61ef20dbc1650d2a09141b5802b08fa107434485a30cd207bc21f859b0f9616b41df876300d2190c33581b704f6034470193bb01ba3aa20dbc643083a19ac75a8f5900a612ac9ad81b711aa0a5c1ae8e4b09ea0344736848f1c3d11f632181650d2a09141b5841d0cd600ac752827b1e4a1a1c790847d119e235438a835d1c8638f403084f501a2397c707848f84ee01dc6de447d883a19ac321827b1e4a1a1c4238f2084f709ec9c0436b883a1c6c33c836b1d4a3c7c02986430e3a3c84343847d1e490dae20e8669087e1f2c2d683bf0b46166c0f787630d120dac7ac871d01c50dae20e868906d63d1c758864300a611f625584da86d719a4223871d0e4a0dac79593812776215470c835d005a07ae2558e8c82cb00ac6ea8ea102ca3b9c20e81eb1dd21a0c34482451dde3bd423e841d0d123bd43418eef00d2012c21f81ef091e233c46a871506ba390c71a84f51cb2039c014807701a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23f2002c007000208ac114822d0f961f240f78de51bba1104348841d0c7e190433186670402081c6f48dd51be23744397861311a6220446891f91bb210dc03586910a564d3c2278005007213146dd802d1bda19b4004402d81ee235a004cdd10dee1adc9c1875b1bea0024909935d065e4e646e34009877a0ed496e82b8800f0004114822d000e37946e88671001200b44679275005e376420e868f1bea152c93c402f800208b4115802f0cce1efa017c007000208b4115846b088e12dc004822903de37546e887cb0f920eb41da842d1bfa10844ee94090c7d00b698981f90c2619040528dd8801300041168843000f001c0008229045a00aa003c00104521f2c3e48671092e001c21f8669252200243e587c526b6184c38d802d005e492479780cf1e8d00be3e587c51daa033c766402d8e6e1c9476d4009892e19c402a92e6800f125c000822b0452001c0048ec11dce3bdc016820303fa07e401988d123f23ab426280d3018e382496e8e348013015423d8008805b199c3e487c50f0a149c0fc91eb041d00260c280071e1a00041148ec5092e19c402a802d00125222016c8a9114e209446a807101a2159c0178e0d1e123974191828080131524000854d1cf200248778f0e80131f243e3868f06a61eaa003c4970ce2015423e40018002002411a8e9f01b63732000c02d007a00046ee8493007a01744678715001208d46e880011bba017c9a88ded09920a3c00386871bea49d49b140078f961f1c38c4001807a00b402e88cf0e2a19cc3e587c903de11040b280010d1205a420e863f051e37643338213000e14ac6f84001805a19cc01e8009046a374402e88cf0e2a049c19787c90f8e37b49a8805b1b8e00042ad8df4800300f46f68dfd001208d46e8805d119e1c549a88001052600b439383bd076a0ad40b288db0ce608e43e387870fca1ed433a8cbf034e37a43ab8e671bb1059601e8009046a00b41c48485077a0eb424f84a51bb2378433493bb294638aa093c21121e20a3c1498ddd02d237b2052c7cb0f8a1c6c39b872f1bc2033c6f4405d807a01746ec8669001208d46e8802d0ce61f2c3e280a526b6184c6f4871b0e6e1bac2718de0814b00f402e8dd9001208d46e8802d0ce6121405286970c8637a46f384a51bc1029639b872f1bc2379c6f4405d801208d401e8dd1005a19cc32381f90d361a5c6ee84850e4e01746f6403d805a002411a803d10a21c548fc88cf024e06dc0168127052200b401e8715119e18540524127805a029424b803d0e2a233c42a835d001208d40938165238e3b720b2c009046a00b401e885506ba1c5446780a5092e049c069816511ea38740d482811e95049e33487c90f8a07aa052c03d0e2a233c42a835d10a247e40168673001208d43e487c5014a09dc334812703d70c7c3c281eb0a7a12ac27a91c11cdd049e20e82050c8a049c76e84a9261102960528277836e0a442559412836f1f243e2831f0cce1e14293820f036e3b12107c64709464df20dbcf1309564702052c4f7014a049c0f581b70956184a052c673014a07ac0db8696814b19cc13b80a5041e12b47644277a756379a107c0a5090a12b40b28f1e814b19a41de83ad0b3616a40f488ff0a860a240524205840a12a434c8737092108167668f170d123cbc3938696807b00b4255803c836f1c6c39a8609096a3c9a093c6430c8a3d2c7988e671e4500f60048235005a049c06d803c82d31f2c3e38556807b19cc0298ec50066191c0d38edd0d36191c46888d523f20d749be803d036a149c72b815f008e0c7408f80e702d239d20d3c6470f921f1418f86670f0a149c22a91eb2825049e0168009047208d420e8127034e06dc3448edb24863b920dbc1a7083a16bc1478ec9238e3b740f587af036e1a4a0f5c6690f921f1418f87850a7a13d472b41a7883a014c4679275034e3b6c34493b71d91069e7218e31034e037476641a7919e19cc0d380d11c0d069e93a8669277601dc764938f2742018473a412780a64d4409381a701be3cba0d3c127005a1074004868701a607ac0d381651cb606a4102828126123842102d3091e5506a633487cb0f8a0c7c0fe8f4b1c3a13ac37941a7805a0024339805327724974093841d0d0e069c2d7828f036e0cbc4679275035107ae06f8f32836f1f1c1ae88d50695069e20e868901be3c5a093c05326a200b492e841d0b5e0a3c3398127119e034c0d386890d0e06dc71e8f251c1e4cd403b8f391cf506de20e802d0ce649740299351024e233c46a835d01a6069c343927527720cbc00481a997061524339938f09ea43bc7438e6d1c96018491a41a7a4ea19a47248e1b277601dc79093a1271e0184741412780a64d4420e8669087e00b400482390f9616b41df85a30b3607bc09386870ec63c8447a87af1ead049e0b2805326a210740d38689024d069e20e86931cce3d1a0b2c72f1d29049e20e85af051e1f1c1a58692814b0c74715405d8f960ef41da87c70d121e4c1598718805b002411c82351bca00ae06d8ed080130ed41dc802b02ca00b409381a9048a3aac00483571e82017478d81b70096185c0d380a51cc906de22080091e820cdc3e585ad0f92166c3e381ef1e0a06dc170820104f209dc169863f1e7613cc70986890996320c79e8d0b0df234220dbc0331e824e0442a835d00a6069c73281790942) (ReplayFast.packedGroup 6 0x136000804d1d3505be0008e9b01923d143248007000a3bec6fe8f670cde05fc9a68f27092e17fc989815f02de05e44678e8b1cde49d407387a9291105fe06480010485032606487b9002a03247b38dfd1df606140008e9b00621f2c3e4865902fe18fc06a86851e4e51c475c417f81923d9c6fe8efb030a001c0008e9b03e23ae419b91b113960c242508e6f25323c4a064c0151df6000474d87cb0f920eb41dc86810d561eb4001863f1eca0c9c18589b8800f05fc00380c91e4e38bc1da83b9293e42943de417f800e07c40648f2700123bec0008e9b1bfa00c432c865b1eca3c4c9fb884b113a14c2064c015000e07c477d80011d361f2c1de87c9075a0ee40648f450d0a18fc32c865b0cae1fb41188f650d9a3d5477282850616098461740c980023a6c6fe8efb009b05fc2ff4007865e3bec0008e9b1bfa0ed41dc8eb906ae0d548528006800b3bec0008e9b1bfa0ed41dc8005065e013475c835500d2001e79390f1000e2152026c21d000b3bec6fe87cb0f92168c2d4800500d6019c7938e8b02de01347b385690672154467e82210d9a125c1d5865b1e8901360358f271bfa000474d87cb0f921a3c1d586ab0bfe3d12002c015009a006c77d87cb0b5a0efc2d1859b1d7200147b380c91e4e01a43b18e8b0d561efc33283351e8a0a3478940c9800a3d9c75c8efb0f961f1c33e80c910aa13249ee828f1d160184727829709123d72064cefb00023a6c6fe800786ba0fe2002cefb1bfa3ae4026922510aa229c19b83bd076a127479380651c9e031c0648ee51e6e001c0028f5c893b43bc6fe44718d0e1f243e387ab0a9211c424980031e8912467898f5500023a6c1de85ad075a166c711828b09e6098c26c448f8a3614fa245c01505120a1403b921a88fb49b47c581611f29067e00a819f1bfd11ee0089330881f00542078efc88cf17b43f744558bea496a229c2cb07fe463a228c2df23ad113e2f08e60888b0f646404443880e05d2220c3851b0910fe172838f284d0d161a283c0885b1ab43de44238d923a72210cf5504c23b921c6c3bd071910769c387e6871b0004142436b893a4d5a1a9c37d1abd0d2e2049434863f1414594431d8e7a304a178c41505750ae63c18ece85671b846b542938dbe35aa13cc5db07d235ac9ac827885230f9c37087da84f70f9c8b742798dc2381213bc6e121b906ce1f481b2846b1054136422d882a3d22114c3c927fd08461e7880d1c7d083e2039440841b1d2c0534207840e3de4062900a840f03440608f84840b385c19e40db840a034406d9032840b3ef406b8f76840703040628f76824f3e0c0689008802b049c00a41f98f0a1efa0f5d05f0182426a00ac015140506de20393c2834f17bc069c5cf0c15032e208826c80af16548c9402387b2503a00ac485002a10fc22080230d5e00f624a84ab0942452a011c0230d5e110421f81b7003b121c2498fce802b005400e4023802a121400ec51501a5005600e8015087e015c24a84870882034c047848500463ed421289f90e66035c7e88f6f09ce4612011c01d00ae121c24a843f09263f3c220808f0476069c7e0401d80ae121c24a843f09263f3c24280150882187c069808f071e10cc11882df05b23eb401e8fd10c6e18c400e843f004602dc3898f7d1fa61c7c14b89b0807b10fc6eb918503d6139c7be80c11edd005621f8057092a121c06984931f9e1d447da850b087e007400a80cb01ae3df401e8f6e836f3f2c0d4c49f1fb1015e02b80d30352110421f84ab0942452c3a880db223106a6220843f01a6015c7e5849f1fb21d447db84410a16007400a80cb01ae3dfc7b8803d807a4a9a02bc0d3087e110430f84850352023c0db80571f6e07e47ed8733256e27e20fcc441230a139c06b8f7080af1104069843f1f96127c7ec81b7046208dc5a88b47088208ec7e181830c6e18a402b8fdb03f23dfc10286ef09ce080a102c44104fa080e0608f7083f311046ed801d004607ac16980b683d718dc314801d0886111401186ed0b9a16c42f780b480af10fc2208fcb003a008c3b68fdf0f5a3f8433d833706da21f438a8211244a0a3c02b80b71efd06de220843f1f96127c7ec8423084a2df411d8fb68353034c21f8441095612848a8914b0352108c2128c2d047644620d4c43f0882454400e8023035245340db89f9018a036c38f907f22324ed48a741b7887e110400e8023071e10cc16c80c5016e41fa0d4c441002a10fc01180d101b640fc88c84e704fa02820d3c42313cd034e0698441087e069c7e5848d1f99069e24c84871fad034e25080d282d3171c9f594a482cb10440e14127888210fc35984b681a7110421f84a7092a4522067c6b90d760ae2052c6230c5a1bba02ec051006205bc038405587b650ca01ec5cf1c2e4a8a01cc3d30d8e16e43ea402f807e1152016c5cd0419001e3e587c70d12001a015d319269d001e3a5870e800b0af414b8c84800300040028485269a00140038001045a37742558f1a800b00ac003800104523b2406d8004805700b40028001045208b40f786910012198c333802b007a00bc01c8ed4805f1c6c3e587c7005d00f601980db1dba184c9c888d080731f2c3e3871b0e3a1c3c76d402f8e5e1c9c3878f46805b00b400280010452036c762402d800a001c000822903de19a400480db1d9100263e587c90882)) (q (ReplayFast.packedGroup 6 0x1bac41f425d8142184c1c985510c7218ac37682bd0c2a07742d685ef228216ac12e859d01a6251a2cec5510b5618e431586ed0c66445c2ce8363292e270c4e3899d130a1c4437c86c7225d097699081ef138a265c4ea83ef06c60bac88990df084e3aec75f825d24f916ae2f785690b55185616682d113290af605080b5057a0b9a2acc9c70ab2275c1f784268b5b074c4b642bd81420e4c0f881f3003600940108191032616b49f18e171ea6057431d82bc8143184c1c985510c5618f435780a10f7e1e144d581d303ba2502309c0b513c518261c982d30b11174e10181cb12f61366363895a8407255c3638942816b0e4ca1c86390c5615448d186ed23160b6431981f10026006c01281f500421e9c0c881930d6616b49f18e170c163d4c38880b50b46057426c8403013a08141ab82070006049c38f897903962552093c203024d16b600980250b5916be2a88a2a8b5b17242e781208b57034c4ab45a99122466c50d8e3f137902862a8862b002618f401086af0c1e520c3df850b05c21e1405088ca8b3b0d7ca2b894506c6251a2bfc5c927c515a6403855b28ae25522abc2bf05a2155c52345678c66006c286921c8ab71ff44038a488aa317340f8801b004215441f48d6b0d86159c70b93e30c16183c0d885dd09ee139c2ad80b51c0a18ec72382b7231615a44bc897f12be1bd44b1456987d217340108e051c8e462c0e989e28acf154490c80250fcd156e0098021275a4d6405045518aa2156c2b381c91259159e2a88917039e156a2abc6af290515462ad8557085615422abc5cd1ea6385c9f183930aad156e2e68e1712d915664fe836313ad155e31980130036009431e815d0f560634a7881208aa3074c0e589488a7b17c4a8e45298a0e183a27ac1990f8a0fa48e844f38026008404e93bd014113660cc84d889b724e4363893a89b3100c1ed91d08997020ca3f91f512510af605a840b0579131e36784c70fea16542d091fb07521b02263c3a5076247ec2cc86c0896b098499c44a981160224592449d803a3f2a24dc017001a027a15cc2b9203a0bd224bcf4d0f0912463748ef08913104491c425584aa285a116c5f50459120e3cd870d14650056208801488e30b0493d442187b6173c1998421232508768d093f9043911b6291814b0ac5108601b83b71c650fe61c5818c80eb17b403a43e78a86522c29f40158bde48e400a81c2877f1b0c86e40318062014c38b93b8877b17b405d43b98fba16542ce87f323a208520dac64700a6505c0da43b780ee010400a43aba3420e940d8438d87ce526c1e691fb0dae01721afc79f1b9d0d76032921e86ab49a429a8784869f17ac748434d808a137c23486650fc1005600a8e928533005414c4339802a29e2138c01504e10cde00a8730820700540814335802a0eda157c015055d052600a8148861300546ac42a7802a550a152c0152a890a5e00a938c851f005477e428d802a532a130c015245108be00a91e084430054394421d802a37ca10ac0150e81084e00a8dc882ff00543694179802a3a9a0b7c0151d8d055600a8558829f00540a740f9802a481a06fc0152209032600a942c80e30054368405f802a4a8202ec0150c7d00a600a802880b3487431684c280a317c43ce87ee809b0dcc91e403fa36e2b0c0ec8b48805f138c37f402b805600bc61886c5186900be36586c719b100ae66d8c370d9233ba004c001077a0eb414188570719001e6cd8ca70df2365a002c0071e4e001424a8dfc800b00247a280071e4e001401587b10a963d9a015c0091e8a001c793800500563d7401788a9105608cc75c805f26a208ec772402f970608cc75c402b80123d140038f27000a19fc3e587c7046608ec75c8dfd1dca19f402f8b83115220ac109828f01be1c443a38f368013001c79380011d36192424980091ece152c236400980123d740038f27000a124c33880011d3619243d7869b1eca2344467884524ea126c9c780591cde3a2c727818701ce0d3c03081590a9252246fe4009800e3c9c2498671000a1f243e380091d721a2c015834d0f5e1eac6fe8f650a92522415388f4805700543e487cb000e3c9c0048eb925221a2c0f884930d2a00141b085a30f8a16a47b3855f0a9635a43da87810ed20abc3328cd11ac63c4c294852d21f60bac1be8cfc8013124c0008e9b0c92017c0048f6728f20a9c9b1400980be000474d84930ce21924a098215119e0cbc93a8470800f001c7b385a3076a0ee42d480091e2600ac74585630a9e38bc75c835f067e33f42508dfc805700240038f6700564ff47a2402b80023a6c7898655007e00143e487c50cde127c015848324ce3d9473788d10642039c0c391f90b5600bc020852703ee1242004c0090d063d14028800700121a443418eb900e237f2004c0071ece01347a280011d36192402e947911a221140028dfd006223140388eb903e200241178661084101c60008e9b1ece3d143249479006223541ae8c4c80bb01347a28051895637f2026c7cb0f92196c1d5921c800f168c1da90a501f2001c7a2868d11ee1f2c3e483ab1bfa196c2508f12800f37f48528e8b02e2000474d803109560144038835d11aa1924a09934d1d7100160008e9b1df637f4002800701923d14324816f009a3c9c8528e8b0956014402e815506ba3ae446a92c50d36091c33682a51eb9) (ReplayFast.packedGroup 6 0x10860e5894e881f1b14a5243b78be6491a1c6ccab015a3002018c33f00610dae12683a705f20a14318804300510ce626b930d24750cd616b816f269107f617081fd048d0c3e16984dc8613138c2b742f587d22072157c6c31ad50a9e1f281b083f70baca144133861e4e2c0fd4013802604ca058c01301610a9600983b68533004c1c640158026005214bc01309690876009821c851f004c210428d8026122a138c013081d0986009829884bb004c19c4221802609c206ac01301a9040e0098102842b004c157421380260c22101c013054d07d600982a483e7004c14b41f180260a3a0f7c013051907ae0098260838b004c110417f802608520bcc01302fd05be009817882ab004c0b7414f8026055207cc013029d039600980f881bf004c06f40c980260322038c01300e102d600982128143004c74b405d80260172014c0130051016e02d9370813b16540e1407d8a5e00ec072401380fa004c21f407d93c6004c95b403f8492512a012d35706d645e42518fee804317ac6e5401b8d8e4672009c01b05ca07ac510801b014200fc0128c5509b6252400d862b002607bc17a931d0c1e27a494089d90a161d442b389df23fe11240449043092640fa00dca2700360284515401b80fa156c050807d0036008431c862b03320f948ca86eb013a009c0f3802713be1b147aa84f523a102760128c55034e4c12010c80713c5006e03e80a1002607cc00d802105ce02740f881c513121b1c0fa80b50f8e104ca7783350aad07d631586390dda3d5412e801303e6006c01084f3066a104498241c5900e07d436381c504b907d631586390dda3d540e981e104ba004c0f9801b004213cc19a8411123107c603e802703d7079c4f141c589e6078448e409d8ab601f605081f100fa0b641ec83db0c5618e437680130042027400d80b7038a009c40281eb03be080a03ec0a103e20f641ed83d705b218ac31c86ed0026008404e86330c7a01f40fa8805004a009a0fac5d303d507c605086390c6618ac0f884d905b207d42d691d10e220b7c376855112be25fc8e4895a8aa3168c2a841f5814218e431581f5010a0b7c37641f5833607d426cc1f1085e075431f802683eb0b7c26c41f18c7a18ac31c84070c66101403e84090ad207c405082df0dda07d44bf895f12b61be4363918c83eb2694056909d21361be4363899883e3028431c86330c5618f40fa81ef0ff22014013863f085e0fb42018409080e10144eb897f0b1201f40cb80ad004a0c9c3b48783147616fc16f87c10c7218ac0f886ed13320f4c36382490fae41f4836944711f518fe1c2802489e70f8408484f317c90526100920882670f7414b40b1816202bc01481491bbd015e02b81c281cb039409943598f320bec1ac463b8d565322268c6cb09a118de3dc80030f7d18c616b91ce88ff0fa443340338066128423f4629802200340ac461f90061fec565420f87ae083a00ec49500390d961b28a86889f1ffc227446d8be611b2247c5c9091d00e6402803884b7098c12d42e9858a0ba230ec2c52a6518661e5883082070f84081461787a63b0a077c40301dd18561bf95028c27102415d4609a51e232a2d7c24d0dc516b60f981f50f8e10241e045ab8f8a54022d4c413078116264d989af0ff226d22b4c6390c66102495644f58b1215a2050c4f5014116264fa8505082210542d444f58b12079c51043bf86c60bacaab40a193c653842c480a10b5613d4013840508120fb42ed81d512fe257c4bc85e10df21ffc28282cb077e238a2d5c0a10b12226405081df03aa25022d4c9fd134227d42cec5e108a5162606180248143066c3e280a08ad315a44b181e712e915a60ea81d313e1156e26d89e28ab31fec6e9455180423d2226dc1dd1299132e2f68d02887f10fc1c98588887f10fc1c48588887f4adc12e81e103ce24da0d9c5db03650e7e3fc8e60863b16e43fd89768143101c1ee91d0804b07bc12e843f014209742a8831d004a248449d89310ed616fc1c78589057e0b6416f891f123a092426d8e37099651aa012c0a104ba0c740098025023e0e3c0bbc1770302060c7c54337871e03da18ec0a11e9a17bc49681cf12d90af60bb818102da3e22047c903120e218440d94bd073e109a01fd31d0c7218cc315863d0c1e142c2b38337260a17bc15e80d3063a00fc49d8925127a1ff4047455781424c1212ec0a104ba155c2f793048aaf173c7a981990142004c012863d1e9a183408f91b50a4a464c1d683e524a216c212ec0a1063a0974492431d83c207644a442bd803600942f7831c84bb077448b40b5816a156c51540b593f627d43fc89fc8143154430980a1016a097452388011496515c0ee895684bb02d4050861303ba15a205ac61303ba184c2d780b504ba02842a883c90aae173c8ca82bd27c60afc16981d312f2257c4b494c112fd155e0e98940816b097405086130726154431c86330c56004c8a08609016a2714523855713aa26cc1e2836305d60fbc213889110e207744ab85cf232a482c1f293e308d228e48c98a4b0e2203cc37c95570a5644ea05ac61303ba184c1e480a104ba18248a080b50b3a0afc4a685cf21e6465490593e309ee15644e9899f139e50644eb45598ab2270c4d78269146915664c883c90b5215642138363133a50644dd459d814209742a8894d057b18e4315919507ca))) (q (q (ReplayFast.packedGroup 6 0x276a15dc1e713fd0a6e0df81e7035906fe30086030bf616e43e08437087a10ec262843f07361b0c36284cd076e0a6c45f88ab099e020c4658be50d7e0eac0df856b1c7e27044c382bb07ca4d8214dc3b70bf6180c30084cd0b720e6c36286c3087e13140cb85890c8a178c0cb85890d7e180c2458045012211a432d829b0b5a25c214dc5b90c060e643e987690ad638fc14d8109076919164c6899b12ba15ac11a898e8b13482c18c81e713150ede2fd86030c0216e43e08437087a10ec1db8083099e22ac2c488be8bc728f44c0856b1c7e290432389c88b1310dc78843b78bf6180c30084cd0b720e6c362843f11962f941d581bf0ad638fc4e08235076d06fe465898d146e008c0df44cd8b720e6c36286c3087e13143e08437087a10ec47d8903117e22bc267808311962f941d58f110917232c35f848a875728f44e483ab1335122e5f281970b72122c266895d12c20eae1f2943b075513362b5841504da270451f81c50ed619947b0448b919626344b883e505164d940d5824f020e084a1dac38b06550eae21b843d0ed638fc9418532853727043ce87b4835b06b41d582350536178c3098964853708d42f885b90f8210dc21e843b0c2627ac4f089650bb24efc0cb89b7117e1e743b588b30a6603cc14d9192875706b450c89ff0bb221b48fa92df012603f41c88cfb005106b60d6834b148215ac51e40b7816e0eaa1d6ca1f0ad628721d5ca1f07560eb42b585730ff617842dc8601076a079c26643b5863216241da848b073513364f589e1241610fc4c543b58632162421f923713190eb62b9892e8757287c2b5857303ce07541da83ad12ca0eac18c891a876b47d434f89eb0216249a1d6ca1f0ae615c40f3892f0126025c10983ad268606b21d6c319035e042c4ed83a527d248121cdc437087a10ec26688af12060e6c3ea43ab92e615ac4b841ad93da15ac4f540b7835a1fec2f085b90f8210f421d80b7035e4be41d283c30ed209b41d587d2816f06b43fd85e1143a0eb4714814104da4fc41d283ed0822191c3228065016e01dc0d88597264a1e1c3f4890d23360ed2322c7fb0bc215943c387e9121a466c71f81e7136d0eb61d6845982120e2c0c943ab875623ea1dbc1d512c10eb63fd85e10b721f041d688fb076b38fc4df43ad887a10ec1d5c8bf032e25ba0d6c92f0afa15e40d68a1c838315e450e41ad83a206b4322896e835b1f34331811503ca276a08ac5f3022e146c2ea8199022a467c8c98541035a1dfc1d283ad08b20d540e1807b01f104562f9851b020a04540e08e8f01f200a423a83b6838317cc28d85d5033207048d083ab01f20ed4965466383ca259221fc6cb087d19760f289ea8cb317cc0db840723ce2b3c32ac2a50385193694791f48c930b8c9664647828204241fc46458be60872320c70500a106fe0f389ea813b084c04e40fb821606bc43688cb074e024c4d6821300520e9407d81be8c7b10440f581be8b8b024c2d6c21326c9164e2828a2888ff17d410ec3db080e08721a6c3e90bb60d340d9804909d211a4330847e813b101c04e92de89e707944f24337841e09ba0caca2302d30cdc0ca81690ada280226cc8ad0c1d06560ca8a1d0afe28ba0cac4f309b2065418c8a1c832b06544a744d9866e05a4497857514010cde19b8a1e832b0cdc0ca85dd0bca3d3451841958b2613cc30783910b5a28743e181692ab213642e28401145a06543e1843d0876171c4438889121a2414a6687e88b8b065421e843b12ce25f431b85c70ed218f226cc4f70f8628b43fc8a290a16136450945ad8bde1f0c19b860f1e9a385c27b8a310b96179426c8a148b270cdc0b485930b5a28122c9cf4d0bde25bc0e4892e89b3171426c44f389e6279226cc437087a10ec0ca808909b104d619f81348b13285418c892a887f10dc21d85c327d650aa19bc5eb01a613cc4f2843f0bd62eec320894f032a07640e5864501121f0c21b843d08760cdc2c9860f115e13dc2674337866e1622322c96b1c5224aa21fc4f30c8a184c4ac843f039638a44c04645929627fc0ec81cb124e08d44b246418b66182a21fc43f12b118fe4568b5e8c7b22fca5b455181ca00a422e854089e713cc2a846398b96385a319d32d243e188c00684648c57119424745d380d248722d6c5ad0af615d451845ad926615b449a45898bd225ba2b4c68d065900561f288370122464c04a80148acf1734305455b88c6118400693d68aaf15b419e455183a625ba27ac4610ade19943ec4421a3ce21a420e4169884205a4279c1dd034e253a210c42112dd1376163927a866f38a449741698c1e108427b85070a1a0cdc0b4896f09b7173470b416982d2279221fc1d9127d05a621b843b145a28bc5098a2912de1fe4362828f02d2253a19bc50d0a0e13dc2108437087610fc4f28a2d142628a44b785c30d8a0a3c266894f115e0f5448194750ed20cda21fc58713c9108621f8421119228ba21fd31d087e108451484db039e24ba26dc5cd03a6279421594bf13a2182c4d385eb0df2244c50f443f884202b44d381cf125e52fc21f44d9a802133a210d31d145a074c2948420887f074c4f24421884210fc50984ff145110fe26c8a12884310fca2b842089b31f040cb8437087a10ec2e188bf1156133426786c5010627dc1a48420896b172c907448b8d8a28da21fc5e9145d) (ReplayFast.packedGroup 6 0x2f2228c709098e340c2ca878b0f361e5421080c929d905fe1e6817e884305fc519441fa432108217ec095005108be1e680a703fa359a074c43708260fa40cc87c5270e107c8ed8d6b0ee61de405281f1045e491407482fd10d206ca20fc3e923b61b940f98773083d10de1e682992936107e0f8879b146507f63ca81f081af389438484130d5e3b643f8879502f1001e00382bf092215e406b918b057e07f420f84cb0d5e0e4c3ae84370f7910d634787aa883f122c23a41fd886a13ca06bc007057e12448c584af03fa15e400382bf092234dc06b842503ba074c20f860f0a1616bc584848907261144953903c8b5f02d42d6c2192a51114635783932a0d07f600384510af20afc24885ad0b5e07f40e581dd17b507f64d583930d5e07f43df875d2a0a091a2d7cb4f058e2cba2d6c6011a6d15e621c849116ba001a279cc27058e310a266c411049a0f941ce80570c7a07ac109940b2341015e09b80fd00ad12be00384f31a6d122e16682cf1a9111d662182d118d911462288c9105a232da228c2c7059635220d0c407286902762e593e2800f3664301800709220b648c54007800e02740e58bfc813b027431c81a0834b0f6422841a1800e068404e84910c06183c1c8918b034a0b8c3a5874f0ea2028c2d784d50f7e1ef43ae848b017211d480481cb0c35122e2f79141041e1eac3118496834b180c04e860f09ee001c0d2848b0af212bc3fc84cc8af3072c60844cd87aa12bc0e58ba928322fc2257c1cb1829122e0d28491081217b443792b91e9a0f640e58bf1180e2ee40468b90834b12441c883d50b8e06842f784071c6600dc9fc820f25de26ac09b83d9014616bc378848b095e13342bc81a501e6064a2bcc835107221844838579196e11fc63645798ff216b4a3a44afa3160e4426a93b5001e046c0c9448ba0be15e465b8d81110a31b2003c4910c06001c202943516dd001e04e84910c06122c31c85cb0c1e462c29493e30a1614e405c8475000e427419e84af17021fe45bf44af8692139425790868917027424886030c2e17145b7918b0722183c18c83db1f2e041c05c84750c4250e424546218a724274003931d0ea22c542319097093e42222e2c5ef051e101c5978b6325723d34a2a83d916f22cec2e28b1c8c2f515c5b746039a6e077469b809d16de18060d384ce813b36540ef8b6f092210e420c9459013917ee31e859f01fa4aca2d6cce70ed636a221ccd9503ce34da1cec3e50739027669b809d1b290ab698b890a813b077c5b781d5013a12441a58439182a1fec2d691f5010633041564573a3ea21b40498213268510e61ed88a109210276248809d175246545f8834b182a02dc91b8c10816f1fec27e86c50b3902762489195013a0c641a58649087202dc6508d811af6360c66b83c3889e476471f409d8ae62f940848091013902de0038ca71b2e366c1ff83c28017002c05b45e385c254aa23ac47517f917163b588628b5f16bc0458089163916be62c808716c516b65d48bf1110a2e422c9c7130fed162640280268afb14146bf45798d8a1b1c62c4573820e02540f6449189222b8a29ec7c9248113ce1688d96802b173c00a44cf83a62ff2008c011250112460f0843c816f02dc310400b816e002a21ecae3087a1242245c48b1b2d13366c087f91b0512460ec8b6e872f16fc3b5953c872b1be436284ff0596470c39d8397072a469223fc2c30492185a21ec43d08fd122e3fc8d9a88ff073c5fe42ad982a30445d48b910ff20f4c3639431055a21842c289030fa911d60568ca6887b10f41478d3688e70b5c2d7446983d652ca21ec43d1b2910fe16e92cc887b078c571443b8a0a13f46c044398ff620146d74437848a1a3c10b87aa886b0b3421a43e383aa078c53b43c38bc22014a2642a5959e0a948f3436b82f20daa1dbc5db04ed07f635781fc876b462c3a7860e8023004429243af8b96142c95543ad849a0b4c24843ab8d1a0eaa0cac66508c102de05b81df03290eae901924d00ca1bf21cdc2fb29310e663e2948d13520f8c3be85970b2a1b6436783b902fe0ebc3b387ef0e0a032215dc6af0f7d0a6e3d0879700b9080e0a0853c8383101c2f98655036d05a60a18096816f05a405b8a22837f1ab43de82030eb106b60f591a0816f253c0d681c1035a0eb405b81ad145a0a6c0df81d5067a15dc4b841bf959e03f4a2e91e727e201dc0148065037d0a6e05b81ad145a10dc14d8acf23ce03f40df847508e6025c06f8593069a180c8ab429b82d22b3c8f380fd037e11d4239809701be144a0e0c1c1125d06fe6b584370872479c26f860322a1025e0498097005106b605b8a2d035a509449741adaab213ca08ac1af074a09b205bc0b7035a04540df829b0af215cc51e861314610a6e49f89330c2615ac49a41bf822a06fc49f8927126615ac49a82f103ae246a0dfc5790cb9045630187cd022a0f6c08b8437087218040df893f0c2624d413791310ae20cf448d892302ae04c486490cb095a433a0dfc57d0ae607440df89730c2626020dfc47f037d04563e6829b0afa15cc0f281d113b627b408a89648537079c49341bf941e045452041ad83ce16e421d843d0f8217ec05b829b11f622fc0cb81bf035a0c6446582bb13c2259443685c4853706fc30185b905360c640d7810b07861f4c3b492f903ce27844f68ecb0ae2)) (q (ReplayFast.packedGroup 6 0x77c52e41cd839a074453941cd83ae074456281b703a2315c0e646e985b61c1c9ba46d3972a1b2c60e41e5842e090a0e8c1e503a21b4a0cfc001033d1b86401880b1b491b4e5eb81b718ae1b4a36fcb0d0ffe2c42369c1db03a22c120dbd2d90c2606dc211c1e315ad0c5e0ea81e314e106de0db81e3153506de37092d90da6078c2118659036e0c5c0548aeb0cb2008c36f844f122221ac01f8395151d1b7e57a88851519108e0f18aeb03c61b8421187ff15cd108e2f081e30dc2008c36f84230dc717e496346d383c62bac37081e30da61ffc96446d38bc2008c3698423259113ee5738ae914ba0f5411f442389f6108a370d4e125b11b7e0ea8a688da7077c52741cd839a2972368c6c921a91b363c391ee8d6f02b460146b58ff62ba2354c08b0ec91a9636286c9172d1a8e044808b16351a661ff8a6a847f1fe411f43958ff20e520d9c1b30d4511461f2869881d31144074466d8726064a2d6c2db0b5900fe162803e8b3b1ffc2ce46698cda36ca2c4c3f30cd1113638d858887371e641cd430f849a0c3a1aac66506a9096e3e0825a811f0f1c04743438b920d0a20ed2190839112e1f883f507e62ec2005c44d0896002a207ca511546103c5504471878e11c2351cc4105860b3c64a469f8df234ea349c8a5192d128e17b878100b906ce16882c7059a30aa023c20b008e010c0d943139c5612da0dac4a30369067e126819e85170c4c145436b8f421a4a17dd01d1c160a12018c67b0061088e1c687ff0d09067e11182fb033e0f0217dc2fb044a0daa34dc65729a11a6695a82fc8d1f0804120468b815a32b2342cc05015a32ba33fc55f0ac519f60c984e9096d157e9fe855e80c7018c1224679871e54e20fcc75d03f10a9e2cb85c522be157a127c51b054d020612780808bc71abc1c985e288db11b469f46778956127c7e646759012200c6d3466d8cda202c40188091b6d19ce4048da28ce334ec3ff8d3e8cdb19b43fd87ff1aa119b66a988051aa9197632e8bd68cd717c4681466987ea0fbc5e846638cae09022cec5050b3919760568c8e8cab158c2af814511ad08563d082148ca307a414345018a0214146ae46498f0a1ed2322c67b067e1e3c479882b277116a63e3824d0b51188603092108c3702b46524617a0a63fb405f90928b8f3f947f4871d1fcd04ee0a2813b0b8d180e16382d11541180612186bf096d17de16882c71759177e28284fd1a5d171e17e91e68b8b165c9ec45af8d8201722d5c50509fa35d22ccc7b506421ef2290c3f507fe264a265c74f0a2d131e35186a900b90fe6290856287870f3c3e942158a36085414d845b16250e0612682d30701047e08f8029012206ca1dbc37d04790e061f2838081ff051407f42fd81220bf218ac2f90b550a9e1f285970a460a9c8c98095023d0a966988d2b1c7e3312141c24d05a60a0a02fc3b127f2017a0a5d19b1c7e34d2011c14b004609be0ef817583aa2c12011c14b02ea008c62b836682eb008c222817481ff04ec0144023829605d407f826f004617e40f181d5258e1ffc4028a7f250e29f2011c3b70046078c0ea8a7f0ff629f2137c14b02ea03fc91b81d50c26508c089c113183e201461041138ff61ffc60e40ff82ea052c0f181d504de03fc535919503aa078c53885f90c264e1c53f8a7d016e4b1c17190ba81ff044c07f428b80be0f02137c1d503c6052c5398175284605d491b83190c2607548ca814b04de2fdc5d18bf517f22ed41e18bee84df052c0ba8613246e075460181d5174a300405b8c0481ff042407f8be5012200a40a283f882eb07540f38bd70297066c2f9815109960f948ca814b082209348d081c3015e0a9407c8095022606ac15380470b360a0c14583c105ae19449f0414b898e101c71484cb0cb20f940f18315085e05d40a5826f062f0c5c57b880515f10c5e3fd87ff15e90c560f184c7062a38a43098aea862b078c26383170995052e2f984070386052c9fc819b0226017c94791f303da166c18a43178bc217cc20381c302964fe40db8e290cb246541f2819b0c922ba42cc811300be4a3c8f981ed0b360f0418b92bd0d862a6c98a845315cd166671491950b322ab455a80b7152516667148a9b0be6087471491950b322b6405b8aec8b3338a471f88fb233215f62278ae6810302440408599054d131e26392d888db1fec69e4065873a4fc40a0856508da4c940328597005201dc153457980ca00a2279c1df099f078c52e44cba55e295c263c1410b1d12be0ef8b4c88eb077c1f1c1e7169909de00385db087209dc8f990dd23b62b3c07e831908ea06643e2918b06961dcc29283e304f21d3c03d860f0bed0f8e13b80070872476c3b9918b1c8e0d2c2ed91f32376437414083dd060e004c05287ab07c6122e307843ba3de14421f1c007087209dc2ed91f32376437414080131caa10141a586c308ea009c21d81d50915004e1c88acf01fa176c8f980132a6a025a13bc0070bb610e41f18a4504ee107a1f1c00708724e1caac87e70bb643748f984af10d2139c23a83e30c1e009a257c439000e09f62ed91f321ba09f495b44918436090200cc019001a047a074c5db01d1122e2ef8c11175230543ff8452887715f421d8daa88eb001c2c884398872133c69b44398872136c0034335a0aa413c3f2905285231b8414883cd0ee60cd205ec2db0436) (ReplayFast.packedGroup 6 0x79c015845383aa2f5a0d5c02b03aa2e9202fc19b073a0f9402b91ad27f251f402f828b03560f043fb93e10c4e07149b3402b8b0a00ac0f38453034a331a2b9c1df166d00ae2c285c108a6175c01581df167100ae46e85f907b615cc378802b0bd216547fe859d0a2642340628fe68bd3101c2fc859d0a264a3c82680d11fcd175e2c28cc10b83114c2d4c1e7198d0066972801927bd16762828cde8b2733c43fd8cee8b0b114c21e447183be2db21e8c2c507a1114e22981e703be11c42a8c40728a914961c184fb8212064a238c4591699114e0f3820f25ad113e363859c838307040e64443889e2dca0e0c5d925be07040d8443d83c62aba1e8c5e10df21b241e8443b9016202457a44378e724b72116d365026e4ce411a85f50f8e066c2ec80fb045a01fc2d885250c4e18bc31a8795038a164a04ac10917ca02540488213031110be0ef8b7486834efc4198be48623066c3e38415014e359c99c834126c90c0617583cb11220c04438831088431c243ab43958326513c3df43058ba21542180c7c1111e2244441919b295d099e9bc862323c9096e12486c70f82099c180825b0729099e3e09443060a524c13340f1874e03c220fcdb91b410d0682e8340881f103c33b866a881f126425284a71f9d0fee7f284931fad0fd6024846487cf4d9c3258784878f18a498f432183220c840c543bf90f6216217cc2f902024e721cac2c528910dd628d83e6866b1ad402e42c98bae523212ac4130dca0b240f983a705c607c412a805c85c71dcc92742c98c5a1c3421042c1878e11c2023c3e90bb650dc02342af877e0924160887510c20abc135427d90b221ec98841fb87ea0dd20bfc6f9059244d207ac413086e165464e87f30e1605fa046cae50dfa2b5c0fd828f04fa110c07a943d02a20b8c8c88ae9263a083c37585e907f6023427c87c30b52103a171c28f088616a457584d5037a183a13ecad703f638cc05480f5051e09f48c88ae915ce1b141ca87f90d722a6a13ec28f232250f41788f53041e299c57b8af915de16cc55b80890d8a1c3a0fdc25f0dfe03d656b827d1356097c07a827d069201541ed828f022e020c36b81fb066a0b8c95b4335866a1f0c98e9131067a13e4207c5c315362a245578abb058609241e986cb28cd09f656b80f504fa103c20f8ae10886083c27d441f81ea097c207c419087a0a3c98e833d0ada2b8219ac4010d3109f60fd8ae909b6097e52e81cb14e507ee07a86f315d103d656b8ae701ea09f40fd825f066a1b143fc8f4d0b8217bc16a840e866b26ac20f425f84fa001c07a81fb06920f6c147808315d21b143fc913102ae161419a41fb8dae26ac2bf870481eb2b9c13e800704be1794229828f080e083c57485c30d8a1fe438385c1047e0f6416a8a51226210bc21d8a93152a0d8407a81fa88a709f4003825f0bca1c4420f86c50ff2170416a84ff0d0e114c0e58a508e2309f4003825f0bca0f6c898815715d21b143fc84ff08a60cd654d8a7315760b5409886f121ad097e13e8335051e083c57485c30d8a097c5778a670e222ada12fc5ef080e4fe401b828f09aa497c39e951104be0b54a7781f10de216a481986ab20be1cd482b43358dae1c1419a841f01da1b1452e85bd039629b4388c0890e1f1daca9e830390320c0a35cc2d50b831bc405185a920bd10ee0608a9c883f29f40e58a6484fb136c13e8a710396296caac8f9728ba136c5388adb15be00b41ee877d083e44c43f392e51c8e0b5455c85c1153204c405682cb20c509f695d827c866b29d40e58a5e84fb136c1ee913104fa00b43b992590b0e1c141d1865f014a1bbc05185a90f561ae427f843b06691c1653381cb14fd09f613e841e811b2a1456a8a5915a2023455545e995822a0455e8aa7011a295227dc70514b9103e539855d0bd2514c486919b09f6103a383c3cf07aa294a382ca89011a2aba37fc5cf1ea51bf65628ae5257e069c97d46f3a75a107a12fc5ef26ca10541af82f104bd161627f858488e350c444984708183170c362839501821632375c2dd256d1b5ea2b8aea8d6b102c10b837d02aa543a32cc65926591a1e526946914d5161622985850b1919ae8a984a11fc919661ae8658823f4a1408f4315849a102c18a46538ca62a6a24ec03d09391966344934d056d194e37c8aea8be70b2c3018a968b53022c0448a4e8abb1be454d44d195d22b144038ae688cf1e7423343b99696202c5b341338ca604ca096c12d02562f12128c19909a216a2117cb53100a2d520e3c0a71ace1a1c2fa83dd0f8a101c0cd93a3077205fc117937904a24a945599521038d14b61ed94b488ab2f7c4028be0879b0f343ff88051b4d0f366d187fb1b490eee6e083ba868b17d420a93f926ca4ce40cd87c707ba115471d905d06890ee61ef87c70efa26a41e686d70771134617c838103d60c3a211c38101620c3a0ebc3dd2261073621181b783ae07340db81e309a20bc4296880b0ffe2b32296caf710062b22268c1d7036e078c3098ae70ffe2baa21fc55d0f69087616d9348836f06dc33581e315d6078c10e81d710062b1210ec1e303ae06dc3b8866b0d6a2baa0ebc4fd039a078c0eb85f3087e17e4289802315ce079c04581df0d922b1452e821d0cb22b843788ae9209a13440e0852d215510fe0118a8883af07340db81e303ce074421f8ac483a3)))) (q (q (q (ReplayFast.packedGroup 6 0x7545ec41b781fe163a0d6c3f1175d061e1f78a42829f0dec0f2414d89ca1502080c1d503ce040209ec03917f504e601c8c02826f0b145d2410f82720be2080c03917ad039601c8b8e81431abc21040398072070c07280a107220402050c0e50142070c2fc85130b560c64051905501a23fba072c039082a17d40e180e50c1211d2086c1df16e5039601c81c301ca042c12e88cb008a0432072c0e5021d04360868544821f13cc01c40e5838600e405085f91b82144c2d5841504061dec84c8471074e029c6b382a105c607c41d586610c7616340c38544814300e407281c30bf2066c3e385f5082a4fe49b28137014214742d38391021e0a7431d814f251e546a072c1c3007217d420a813d0406039209ec8cb01e24a3a087c1c5072618ea086c1ef014d040631d81c481cb039401c810d004a04041f59365082a1f1c0cd825724e1039601c810d075604042fa8d03004a0fac01c84150bea1f1c0e185f926ca17440cd813d026e095c050814d0782169c12980e5042611742a287ad293a0994276410d9ace00e2080c03904c2070a050c5d10b621304182403980720284714826e8143070c01c8439022a11d201cc039014200940e183190b52042c23481e719ea042c0c5812505d6243c1b0819281f7042c33640cf8216175499185410efe23e2050c03903860c640f38d3e807311d466081c30bf2028401c942506321bc428980cf01f6079c62340fb8de2033c07d84fd22fa079c3658d5081f7079c69740cf8a0a45f40f380cf187e1b1462440cf8a0a45f4364850522fa079c3638d308073077c5b980a108ea101c72a8391007233b45a2403996ee17046e9890d233600e458c95090c3d00e68cd803916e902860e180fb03be0f8c1c884071caa070c05080250bf208840808b45027e46b49fd80cf0b424c2ca8d86c316ee06dc58d83cb16ea1f5447d9199021904060158b35027e033a062c6b3048623b425b40a183be070c2e080a1165a04042038e55072248fc5bb82211ba62434488919b10d6043c0d692c30ed2031410941ad835a16ec1e18b22835b0c745ba410f815206b2062c5d10bf246842cf853f018a116ca8d83d1251504060d98b4d078a13ec0e640cf8c7a04040c640a18bf2070c08783910442104472a85c1065e17442a480250322064c09e8137042607ac26284c12342167c06287751aca028406784ed0a2a1acc23640cf85b2033a062c025162638ac22b84e50a0206ec24e830b20f603147e2449d9fd60314848410f83860cbc01285e10ef60fac08786290822066c09b821303d61d8424e410f8386043c33645e18386178431386298c7a04040c546278386178420885c105d6049409b81eb2342167c58984570c4e243c0e6462786c615c45a445e1821e11742a24443878a13ea0e1c4430386189c19b85e08c4f110c0e182350c4d08b6078822c8387110c0d081c30bc3079c69a41c38886190431481c30c9615ac13b844327e209b41d28ffd0b2e054471485210056178499287870fd224348cd8e3f03ce34f2325c4430c520bd49f886268bf704fc1bf85fb020e0622234c37f2a99070e22180cb0c4d03c643680f1026e11a410940f1882218f40e180fd00ae167c0784641888618a40f386411c524fc40658d331896325c17a88851aa9190631384428c53110c2ec862727e209b4065951f074a06c404b839319f5189e2b582768bf746b409f85fa88e309bc21c444388e2077c0f38443169917060128b3889f70d8c0fd44f3804a0fac1884443880e38a42b58e55000d09be46e800683db079c59b41ad96e600fc58d410d88862cb2012c02525b2116401282ff0db600ac0f68783021a06b20f6c02505fe1b6c015841104da10e42b58470839b077c0f38b56804b00940f683d704de070413b811703c60732137c02509e507b6979802587ae0bfc0128c810055009601281d505fe09bc08493bf03da020c0768cc109f606ac3148bf5055a2e3227dcc5704dd006e1e9801a804b0e0c27d802511ba10ba012c1d5070617e42f4918b0b821df41648873287227cc11b86bf067a145c012461f83be2c8a2e0c38b235d16ee2dc85bb164516de35484d3171916763bb85b6893b468412992d088db161412141ad88224d0462781ac844f16742e041038bb2089c08141a98cea11b201ec61f15d5007624e803d003a06a22dbc78103e2029a2c6d0cf0a9a459a2c2c4350f79033e067949c898b094c94540ab815600ac0ea81e324ae045c2b58a748877189c31187aa87a31aec37641cd8ad62b820dbc5b916e9044e21d8ac9100a2b2a055c0ab005607545fe40ab8b0a06ac01581cd0226075401180ab0c262cf40db87ff03be2c420dbc1df07a102ae01184c5036e16dc6118be50156020c3098629183a3084352858c8227131466081b681570e0c61180ab02250f4657d8b11161a0ffc1e84629910a2e5405b8b98839b07540e6461185864c420e6c585035600ac0e680230c2618445c68bf903be2c0c9c38cc117ee113c5fa4611a77e175a2f4c1df161d175e0ef8b04858b175c60241cd8b0a06ac01594e1039a0b242fc80230c2217a496382c523ea020c15642c583c629a2156c249058a0ab401c45e983c629f22ebc6f91801128e0f18a7e86e70dcca8142f785ee1e7432080510e02128c02e86a70f6917063398d3a8b3b20144058d3c8b0b) (ReplayFast.packedGroup 6 0x14f40508225033e05e414241598026111400d413d827e1a72091ce290279044e0128d928033101c2ec83db23ea4b7c461801880bf004c0d2801a807b2bac012c05f0f8e004c0d68025007a066c2fa841500564d9499c88b1237e213c0f5802302b20e2c2ce8208807b06b401e81e70bf20cec0098025004610e41ef8123022506b60f3801300be00f40dd81ad039a006c0f18aa8839b017c01584cd087906b602f803d035906ee0ef81ec835b079c0ea8bb280bf079c0ef803d00be2d320d5c6b7175d06a616682d11729048e0d7836680bf079c01e805f0046004c00d92d680bf00f4091805f25ad048e01e843900260d9c00d920b022715ac0dd405f882a17d417f87c70026006c266805e821b0b441668c6881eb0b441668a8c81d30fcc0d6403d83c6545c01e83370026006c0e840718026006c03881d514d229ec1568885010647d418b407183aa29f201ec4090a5a004c00d8db4802700f400986e100e200f4338801383ce0754038801301d203d40919387176503d6074803d03aa01c400981db08aa00ac2ce826f071613341a0933881d301c4074810d022603d4620411380e2004c01586da821b03a43e3803d03aa01c400981db08aa08bc132802b0b3a104408991bf0716082414b40e9807a075403880130bf2096407481ab021a0b2405181df16a60ee458082cf011600ac05393390552144c817410d80e2004c2b940e9821a00f601e81e701d100f60d49387007903a603884ae807b00f407441a9835200f60e683990026075401e8bb6839b073440481d5007a300a0e6c03d03aa01c45eb41ab8a0a01c400985df0592332a0d4c071035103a6038801319c6200c6634071a9c201c407481d50356083c13e41ab80e206ac9c381d501d2538446e81df0dbd06aea7083cd01d303b4038d4e100e206ac0ea80e900260f74628802a81d3004c5de87ff178101c60d581d50026073407481e303de237403841cd83aa004c0158bb683570754a70801305c60b7419b81df055d01c60ef8a52807b004c6e0802a802700f43ff880b002601c469f403d8356200c01e8071002619c20d5c03d00e23692009c1cd0356004c01e80710bf216440ea92c70ffe128a0e6c1e30026077c01e807114c61ffc5334013807a01c417f85f903560f740e683190bb635ac8f3828111ba39548c584051c8e0884009831f0a2e09d47fe8203211e075409b4203807a01c411141cd835607540ef88dd007a01c436f41c7853619e20d5c03d00e20f3201ec071038e53840d5801f03c600f20d5c1c703560a4c06f82b305ea1ba40f381c70356037c35091e701062b3c13c80791ad61b3c36191db0ef20acc14982f507d21f14a7081990c0a17f403881cd27f6080c67a82eb1a7e1f0c6948c8f1882084e1e582c3068d07360c384172989007e00f8278838f01c4a7081cd100612ba0e2c1f908761ef20d5c07129c206a200fc01f0839061e1bf81550f7901c62fc8071030e06ac0e280f501d2095436d8513014653bc06c41c583aa079c30281ab030e01c42fc81c50246176c1f48d6b0362095c05c8bdf0cba552c78e82cb20e107160ef81e7030e2d3202bc19b07ca4fe41ce8057051506ae0c38071044d061e0388613030e07140e381aa838b061c19b8071021b0434402842e830f1024296840900e217e40c3844d24ae395410940ef85be03ba038d4e100e2079c0e28123095d07160f38452818b476c3b4829c80e301c41dd807106cd028616b91de80e317e417f8071054e07149d185f51ace029c20a8fa5251e4d9499c87870dee178c09280a906220fac11688cb04ba323c69a8d3d188234a43b5888c80e30e4c35782f901ae1e2c3848483043a16b416d879500e2480c05080c50a1d0be63ce87bc854f0754153425783aa079c5cf41db83b6202c12b41db99962024677411383b6044a171c593100a1ffc67942dd977e20145de42af967e20145a0426584ca202c4048c74845f08bc4058809170d0a9e5eb8809180509f60f192f704f90a761e291e7159e020c07982ae84fb078c53d426f83c6044a132cc47100a3122130c37d0f790976404841b084a32b4631827d1a21095e66688051995033e06788ca84a31a7c69f42038a42325c1fb8cf883cb1a7c64740518f3a1954028417f900205fa0e0c3e504a103063fc80c0837f1c6c2f941ab91ba0d120cec8790d25061e101927e822f0f140c34103822e040a09ec3db038104e60ce8314826706ac63d40ab85fe02aa080c4e1067103962ca82a6807700ec099401b83aa006a062c313048d00e68d38028803700e4080801b0632175a02ac9090415006e0ea80e503aa04f400d825703ca0404012839115161ab40fc86650cce04e41ed8055060e031209cc1e5003604045458257004a0e4435681f90cbe18943118769085a1e1c2da803902720f4c3e988fb233215ac0038613037e028c0ef825d1bd62dda12ec4d308de2c0a0dfc6130d5a14240df875305ba1c6209cc03904ae084a00dc1d50072300412e8139007204041a585b50a0a0b3c00d813718ae040209cc257027109760ea80390bad095e0f28101004a08841c883dd1caa44c420291ef0d66064c1ca824306624b12110c39107ba011c8f394351ad644c420284df0189079601c81e4842707542f4420383aa2cf20f7c1df15fd07962bb833c83872c242b58b068377)) (q (ReplayFast.packedGroup 6 0x343200dc0131b3e237400c400b8016006c05b805f0182515c98e80d30c1e167c28580cf022e1ff40878ba70ada2e8208bcc0f0ada2faa087c00b016e030402f860f0a16043c5f68885171d043e005801b016e0304a2b805f263a034c2cf860f0a16033c1638117021e02d208bc44304d2303a087c33d235215b45e440c1816e020e0098bfe80bf02dc00d800b021e042c04194572416112c089836900be2ec42218b9d06fe064a02fd4570226482c0608c1f172a110c4428bcd00be2fd2060d4570226482c1e78c0508864e6c48689151036137430e80c100be2e2a041c013021610641e792611756305c16388072416232c5c982e701060924363949505820c34729825a821f02dc00d800b004a515c089810f1749044e40387fd183d043e00d82c7001602dc0129457089610641e7810f09ba045c1b0811305ce02e416280bb1dae41dc1c6825b171d030609180c117ea22145ca40c1a7360304486861d1719048e5cc888517f1044e05a9195234e2f345e280c117a1043e44788912332466c71f8c0f2736302a02fc10b24660dfc02f40b783a6006a04bc211181d01c68d380968037002c3e682ff0a92006c03880b707b60c64a2b83072316183c1c88751038902de038801b263a034c307859f0a16033c05b40e997a615b45ec40b78aae34d2038c01b29c2006202fc10f02d2063200dc01b174a006c012805f1956515c18c800b195e1fe46528e3f11f615b48cc833d0d9a37aa02fcc8f00370094005801b00be0c648d18071172a302c16182490ed638dc5fa85290ada2f9a038d1a328ae0f6c00580d307224ae42ee83bd07da0b14602839f0ff224348a28f5b05d22e3a02fc01b004a002c1e78bdf28ae2f8c2f28071047e2f5200dc02500161f040cb80ad07fa006c1ed83190692515c041918b01a60afc1de830701720b7c02f8d0f05d60c9441e954118c1017e0498d930ed616fc02f8c6481271be43fc909c80bf0924a54401b804a002ca2b801b05ce06cc056805e803734ec8ca920b0bce0bfc69f87cd01820e7c3fc91d90549002e00d8093016e002c98e80d30c1e2fa42cf850b019e15b4606400b83a6002a05bc0930036002c20c82ff28ae479c5678d6b04e600f2055c0131b3d024e005803f8026225200dc01b195a002c00d80e9058e024c05585e503a6307437c88010fd6110c4888bcf10d60dfc8d380b5172e06ac01f40ab8016006c04994571b4d024e00981d31831006e005841907d2006c03c833328ae32bc0e98bad0bee20040698d6b077a552c09b913480f3004c654401b87d2176c0058419004a0ccc0e9801b0fc617941638d6b0d86552c03980d3077a02e4162838d20ed01ce37a817f09ee0ef4306401b801600940e983e9066610641638d6b28ae552c06983bd01721a1409b90768017002c6608073004a1364656801b001601cc01284d9232a0f6c3f18307017202ec03c8093183a2e5c0d58bcf1c8a1862049c0790d16024a039c00b004a01cc656801b00160094039834901060c641ed87c307fe02ac5fb8c1d181a16f427f8307179e0bac8d18b970d4a084a055c01b0016009403983db015a0c1c03c80939226344203cc6f91b4501ce17f802b863200aa005c01b001601c41498d3c80e346540d982e700731f8c05c80bb03ca197483b400b803600e469e87e305fe176c1f4942523ce2b3c00593ad21d201e401ecd6b0d9e476c32f83e90f8a066406f87730d42061c011400b80262b3c07991e70106176c2f287c313de2f746968c931a82065c20080ad0a3216f48ed8d6b04f209ec3b486c300e631141e582c304924f4413582ef05da216c42f883b10ca22fc45a81b90c2212f4299812f0df6002a01cc01b004a34f48f38acf01fa35ac139954b23b651741f487c50fc60bfc0cc80d30ee60ef401180b90cba0dfc01c80910366079483b4023a7c2254a00dc01b00460d2c6d38a4509b20092011c0130046004c00d83e9007a353c1999195012609e40ce8be3192e02b4173805f817202ec1289076807b0a4c31f80248037006c02f801b198200f2015d423005500f6a11803c80bf0d2c6d3403d86320bfc012802b84424612012c013004d008e6a694571aa9006e69f9457003334e4009c1e703be006c267801318ae06b2009c1ad02f2006ca7081e3004600ac1e78123080e02ac01e919523ea176400c864d0106167c0128a9b0f9a001c2dc80130afa24348cd87d30ed215c429f8457150a113c5694025804a2a9457b82ad152100f601e8a9b15ce030456b402383c61b8c3e692f500e2465418b80c1004a075453f401b834a006c02f81748037069400981790f9a006c01180072416465405b819f005615ac9788d7100261f3400d8023000e48dc0098113121a466ca848d8e8227044c6c785590182321a05bc1a502b206940bc81d50026006c8ca920b0f9a008c00380b70ad62fba05bc1d50026006c90580250376303c5d380b7246e302a0ddc0130f9a006c011856b000d06960bc8b4d0026006c90587cd00460694003417982f22dd40dd81e315d106ee009801b2416008c13b856b1b2105e60f181ad02f2297446e81d50026006c0119559038505e60d681790b224bca0d6cb4d03c62b14009801b2416008c13b81a58ad634d20cfc013099a006a0bcc0132846006a0b7c2cd18ed0286126840b0a7a05bc16b824d0816) (ReplayFast.packedGroup 6 0x2b1a060c0131a5902f60098a60816f004c5c940b58026316a058c013188902b60098b1e8143004c5b2409980262dea04bc01315c901de0098c1880c717242f593270a362a7c2a0800909ae0d52021c30d02fa2ac2001c0032a260b4c02180ad07b20e9c18782170816018c34d8097050e07fc11c827106ae1eb435980b1067a18dc8c2866880c70b4c10b837d0489010e16980032a26102c6e28703066a1b74a96400385a60c3c03b804303320f94001809902920282001c043016a108c1be82d3061e085c951806100c60d4ca72851101de000c30786688007000c19e40b588160f9412681990a7a0b4ca89830f03e2070495182010292195c6f7404385a6085c021827f076d010e187807705a6093405a8099050a010c04f40998d861b7404c80a0816b0b4ca89830f042e093424d9511254e0a340ff8663117902b61269525239d025e32b88bc812b2f843fc8bde811f173430340818102023a049c5cd0531023e209941c810307f466a407382aa04f2038c01300aa468c56e801880cf0c0c1cb406580260e8202fc013112d015600d800b070e042413b8be5073a024407f8188807f004c6ce403d80262dc2013c00b04ee1bfc0098d39001609dc37f800b04ee009c014c235007d009e00d800b04ee00fc065803d022a05440138055005202aa013c01b001609dc01393f1007d009e00982f50526009a02ac013083d011e2729200807b004c8d940238026356a00dc00b04ee1bfc009800b04ee008c1ce83e50036009c0fa86310122011a00dc3930026002c13b802300360e7412683e5035e00f4048802705ae18c4a9780d90e9a07e200dc13b159e479c2b280fd00360bf2011c393004500a600980548047002c13b80290046069c01281f504da0ec49f8951f07ca33ec17e82e1051101566548cdd1b1a09a468640478726002c13b803d81fe0642014c00b04ee0194011c0b9073a002c13b8081036d006e2ed84790531002e22c800b28b2006c01185cf0052385c01e4029998e008e00594590036515c0058549004600a416d83930d5e09143ae85848053008c005837f05b6085ca9340238036515c2e780231c2e034c307859f00524654456807100be019c02a87fd008d0156056805480cf023c049806680e3173c085814d1195017e69f8d3d19ea017c038402981f6006c011918500161524014405f8ff234ea014c3930051011e023805e80e3374c0a5890c80cf34fc2c4808f1a26019c168816e80cf0d8c0e9809680bf074c5e34055808e074c5e7404783a606a422140298cda1acc08380fd032200a40ae81eb091100a603380690c01008e07d801b008e14a430788ad10da46541bf800b08164504a2b85cf1082085c8d3802300520ccc12983a706ae015402f814f0f5a01cc04a80710ffa02b640081d3183902561028637011e024e0e98112811f074c610407380e201cc69e87f91a8615b469240739a4e15b46a240718c6e081202fc2370729015615a80550479011e00d837f0016461405a837f042e4f34359839480472104038401b8026337400594590026002c011801900361ff40e98da10026009c6e08bfe8037004c039801900460f3c0058025008e03c423991c500362f2c5c98363059a084402f81fb18121da460d810b2726167c68140478026023c0e98093008e341c6c48c5b059a110a023c013079e170c0238c3b18e6033c3b580fb18cd024e6e08082811f004c1e784cd01ae074c60d8bcb17e6170c067920b2a7d011e0099515008d01ce00585fb00ad017e1e784270452162c1804047859a1b2c045808f285500e61c982ba8057516c28740238026367c0058023008e009406f86a10179008e009800b0522009a00dc1d30031002e005801b18aa31e400d8c550016515c0118039051e183c8c58539017200aca708bb7015a024c66f40398036173c70b801b18aa002c01c803d83a62eda01ccc55198d00ae00d945718aa002c671402380363154005802319c2173c62a90dd09b20ed4015402380363154005802309b63382011c01b28ae173c62a800b00720f9441b80b7232602541f285cf03321f14a4d8d6b04e6008a01cc05f0bca006c62a800b012a515c2e78c55159e479c6b586c304e600f40d982e7007201cc0e98bbc816f0dfc05ad1a7016902565df81d31999017e00d945718aa002c5e081d3199d006e009800b003604cc1c58c23277e46ec65d8ca30b2a16cc02f8bab235a149404a92971916324c6148cbd0f123e4c1e486cb0bca1ff40ad87e880bf004c0e98c931982009a00dc01b1982009200dc05f00ae006c1c593bf17ca02548dd85950b664a5c05b801901821da49bb832881830f2416380c50ffa0304067d3ef0fa502de0098c231b3d006e005801a80bf017c054c3db2261017e0058057235a16548dd801a80af004c46f401b80263372005c00b034e004c6548013015202dc163801b00ae1ff402f40578026015c6d040c5802636244318c728153002c053c37f19d9015e00980b70036002c17f87c7045a49dc9b293390bea1054053812501524a3c37b8d6711961e1c02b8d8d00260b1c1f8876b018a092471b8611077e341a062c01318bd03060098d07110a30ea05bc0130016068469c401b8016069c0098ca90016069c009800b0036367c00585db07d2009414982b31ffa4fec00982b318be0314686405f8886))) (q (q (ReplayFast.packedGroup 6 0x493403487bd07220de41c2806f02a626ac08e40678f7e0e441bc838500ce01bea9886ff0152055a033c11d078e17241ba40658bd6052202fc06f0045015e009860f0a162b9c37f86d70692004c30784e707462ba43fc919515121b1ca988a7300ae0cbc13b81570262435a02bc0a9157500f60878106804b00941c1808d0865009601280570182002c0038be527e2032c21b402582b600f4060838300ca154403c805f0586092403b8e370ed2516c012406587ae4bbc052403d85720e2c05880c101f61c6c011808b014620b4032803d0142026427c84490a1e410201ed1d500f2017c05680f30079019641680b10116028c06080670046028404c806509f21124365904109964112033c0b10182008c033820f00f202b4079807681f7008c04580a30de203ec28b813d209902c658d80a503ba1544058406b8d2201ac2f59202827f03d45644117822e317209dc19302ee004a091c47d02e6048a05ec18b017904ce099816702f63e62099d0a102e23e32078c40f0976008a074c001203a07a426b922c81bf12e40998022803b007401140c18f9a00f438d802480ff01fc2bc405f80ce217402f40238046030469040d786f21e94062c67f0f790306a7080b50c1e2d0c10240b5a9c20092011c023067a17bc06981dd16b500be00f8648805708dc439401f803e0e4c3e6871b005600f42e693e31ea6183c05a875d0f7a10d4017874f048900be06087cd0e3600f401785cd1ea6136c6b583a3018903263518d28818b10e419e856d018a03a40ee8b06818b074c69a40b58f9a1c6c01e85cd0c16168430780b50d4e1a843a680738b9a4d4c8fd8773075216ba00fd4e1003e01ca060c7cd0e364c7401e40bd857a004a039d2a90f9a1c6c26d803c805700ac36c86cf017a01cc2e6802b0e9a1a8406484ef073501ce0eb807301be1a8400f800b0c2a10e2039c33b00561f7c1bf86cf0db2103409f807306b2087c064402b818a02d401586e526b20e9c1d283a927e6035a015c1d71ad603c48fd85cd018200ac3bc86af030e1f7a078c0c1018a00ac3bc83a7074a035e1be805d02aa4e9a015c0b50d5e1d4c6b5935315661f7c1bf802a818303046b585cd0b2a075c0b640c1816a35ac8fd90dd07521b042d0816d016a47ec1d480c0818b1dcc1cd85970fb1030636085a10c1502f60aa8260816b1f3438d803d0c1e1d0c6b587cd0e3600f428593ad0a1a06f405e85cd054202d43bc84610e8e00747a990f4817b054458b40b58e861f3438d93530079023e288808e805f1dec150834315e200bc30740ab8a5e00ea030c465052a118a01fd36500c24ce201ec03f016a02ac01e801301820a4c05e40c1802629140ee80c4813302640ee80d6807b00fc055803d0182330419d40c1998204ea01ec0ab007a00fa050c0c103ba028201ec0f10032077409d803c81e30f7417291d680ef03c40e58076816b00fc0af816f01561f7c0af801e81171a8c04580b482df538401f416d8fbe46b419d41698fbe08d419d412d82c2004a092c125025a34120b0c11d02ed056e00c81dd0079056600586470871022e04580870141045e12c811682a30964351808716b105360a6862a829f0584853414d891e012454f414b82963fe43918ffe82971c7439590008293208c305413d89f2140c6ba40b783c21f7c05b80128277308c01340f381161b2c8f1847e811f17ac04740439f521da4079832b1f3e14bc02141338266129c252848d1fb104ce1fd84ab092a4592097c18302da4312094c59709dd0496096812917e1040e0898c1c81ef35e437c8c9e81db07941288c9681b30e243de40cf8ade194205bd3f9020502b604c81cb01b1029605b81cb015901e606781cb0141019e16c807905b2019c26d80a51749019e03382d91959029616c8067195a0b7c17280ed07ba44c41d1802d0cbe1bbc31a80a50b9a161c7a987ab091503b616c81cb09b22cb206ec3a30daa00b432f83dd038e07ca033c2d905be019c61240cda02205f481d4067825e03343fc86c70f9a0b7c17282d901ba00dc2f78e332a62101c9fc928f0e72511403384d5283a3c0c188936704ce1e8c92686250852082c24b8419024a40ec8129047203e416c264830b10a62c9c44081d906dd019ea988b3318fa26ac09280671965037609780cd0ff20b6406e857f195d037616c812f019a1fe406e8caf0d8e03b4092813b174e2bf40338b9a81bb515c65740cd825e1b1c3e682df05ca0b6415f80f7026602e409e83db0692515c2e79131019a426c37884e7212a03747c340cd81760f4c36387cd0d0a033409b861b190a16fc3ea88fb2332374c7a98006819b0f4c363917b231a327c27380cd22fd04f60998ba50277072c59641338f9a17bc7199531080e4a3ca8f8739023604cc5c486f082671b1c82f90b303462cb207bc12f05ca0b6415f83d30d8e0e3c7a689ab0bda183c27b80f70ed21f440998cae81ef18dc07b8c98826723ec4819199102e1cec39f81370d2a533c6f5412f85b20b9465541258116021c595809d1665048e091818502fa3e22091cf9502f6427a08bc4a9010e2daa08acb190d8e2da2087c6a5171a1b1c5fb41078da62fd207fcb210da22d9a07ec00b0c1617ac13b408d85ca0092009c013011903ee0098d8681e3004c5c240ef8026160a06cc0131811035e0098d40819f004c5f940c58026) (ReplayFast.packedGroup 6 0x7e6598809883eb30e404c416f82de026203fc07f013107ce31c809880d701ac04c406780ce0262037c06f013101e603c80988043008404c406180c202620a6c14d013101ce039809881bb037404c41f1a6360262031c0630131034e069809883df159c04c41ed896a02620f3d353013107961af809880eb01d404c41e3869e02620efc3bd01310776294809883b7122404c41a7834e02620ebcf97013100de01b8098805b00b404c41d5849602620e9caf1013107467198098839b372c04c41c7935602620e2c3330131070e7a9809883833d3404c41bfa30a02620ded29f013106ee919809883734c7404c41b389aa02620d8c5eb0131065e2e4809882f717b404c413f8bde026209cc50b0131047e28380988227183c04c41058c16026205ac607013102562e780988123173404c408f8b960262036d3270131006e9f18098802b02642d1859b0c15000604c88370002020403680990036026c009821905fa005410b815704360f942e780b5045608cc3d792090372137c082813e81031bfc04c406d80da06ec04c85eb0002086410b801b07ca00542e782fd0a464d1c2b1406d8132020400a8001042e006c0ab821905a60b541f2824d232a004c091808f00da1acc90b8112811f0bec27492268103000410c83e5045608cc141920908a2137c036d3c10039000604c83e50b9e00048c94003800650147ce400382f605c485140018132183c04c801b05aa000c169808f07ca00542e7811f0d661434283868f0482004c04080010362024409c824b21ee14dc256806d0c422cc404a406d8132006c00a85cf033201b415b81570d7a06ca09cc09900360b5400182d30d6609041f285cf0362000434780810026023c00a81990272065c15b86bd012a06ce2f585b0832f43b495141398132006c009824f012b025421c411f85a60f94126919505f6144404c86ff0d5e196400e409583c2073c5e1809517c60d945d94093a8ae0262047c08f0272026404986892432006c00a84770702047c0d941398132023c04983ad24320d349d686830a2203c2047c099012618b41d69219069a173ca4d801b00264eb400182d5002a007434084c70226023c0ab41138aca040e09484388007026400d8003027248643f34095820602545f141038226065c081401d896e007205ac183016906ee41b8098837306e4240801c8373480c25b40b5830230ca04cc0b50131023607d912080af02a40dd808d0372015ca2b82e52a62055c16c81cf071e02ec09b812e83771bfc04641b981fa0232001d195000506de0e7813683670b4c9ba41af9a6220046c541ad866248720d5c0fb0046456a0d4c131021202c47e541a586f20f5c3c182f306e21efc11b8326804b1acc01241a386a24ed495b415ba196153c8b9415382f243840cf401b98aa006a04cc15b02a64b6a045c0990115068626b80490a7603820b9d01702e640ea04ec09d15cd067e0cf8117004645420cfcfe3020e3f520b4c67b02d106760ce8fcd022e45220cec023020e3f5a08ad3972219005e1fa853b0c46045400b921c832f2004610418d831a043c07d8fda831b3fc408b9168831306247e881491fe1062601180fb22b1061e0c38fdb020e3f420c3c023022e453208ac62508b6130a07fc0ff16361b2408a40c5818a455c0988fd4818b02c40118fee809b1e9402640978b2a165c06240878026021c04b83af030d021e04b8087006e061a04ec6f709aa194a043c097030e021c54483d922620b5404e408789b62ba402b8a5d15ce1b1c04394a50ff20152043c05714ba021c57384db15d21b1c1ea890310c250c454d82d9256d061e02b825e813b055c1a884070bde3d22041c4d70a75015602a8aea80e306fc3018ac880ab025c04e8012804f0b8405140198a1a142400c94e10d621f7c012c9f307261ef40c8924d0cf9006628694e100320154286850929c2020c012802680ab5384286807100aa4b6a038c50d0fbe1434038413f8a3e150a07ac13f01ea0b3c54141859ee603ec825417f9fee05247ea41799fee043c7f141758046045c07d907f109a420a005c00b04ed011602284e5254d054e02a8027277e00920a8c15302a101fe2e4851b248e01fc2d8416f8bd648b20b6c52b0a6222e4077416980b60cfc2a341678aba2b9a07ec5cf01f905660ec81cf160505562f58b610ac1054e0e981cb169905465eb81dd160903be24280ee804712840114149893e008a09ec503004504c62538022825315d40114117892a008a087c493004504262468022820f121c01140fb8956008a079c4a50045033e25481168187480406740c181860302076ca2501e1039632d83f4816f11ec98f40658872556400340518d1606aa014c0291ac2119c028879d287a3d4c30780650b8a01a446b92230f6a464498e83e681631264011402985e200a2041c1e1002500a63098a6f005202c2028c0510c2602dc0b48ebd0bb200640e981e10026056404140b780a2184c2f88169021229bc20a80b70031032e9a5851b0abd01462f8879d06be0bc406585990d6603b4303812900a20392076c79d0196166417b86b317761442065cbbb071204ea058c613003102b62bd8022814b10e486e800681431e5c1fc40998a9a152c860408ba17e153c89140798b960a1c12584f080ef078407640678d66019c03b84b701be141c274407781ce)) (q (ReplayFast.packedGroup 6 0x1f1418484f503ce135c93486650b6214d4008405180a6043c02840539bc6045c78c405181f6376a026c43902524bf2016c439005a001a01bc113006e003c6bb8d75100e34a201bcd77006e003c6ba87f91af100fe1b8840306e608c402640378056004c0288159005207940d9802b006e074401f81a280a3003c0288093017d01460d3800f01fa004c6ba80d300ae04641ed806f015202042188125080a077c02880f701724192017c54f040900ae1c8802f0056030c04b402f87220222015d18b005e0324015837708064ae41d3823106ad00be064802b00ea0e448c582df05b202c41c881910326039c061800b2316044c01781f30a72057445b8901018100ae8c580c3001600bc029802b0806029c1bb842b0326064407381430f5a079403381d3033e046c16c80b300a205d4055402b80a6030c00583910f5a074c0c9819101ce00ac16c8331024201640ae40538186044c005802f2806196c259839100a60b6404281f3017205ec0ef80c1840e084406040c9819212c408940c98d06030c4a8934280a31a1402887f90719030e1c88203016103060e48b728163044c01785110113064c033819080ff07640e78b0480bf06e400780ed00bd00860dc800f005e01b401080130352027402f80d5001e00bc42693fd0265017e0dc800f0d5e02c2013c00f0225007e060811c80331444007c019005e04e4009805f001e069c06d400f8272009c007801f1aee02245ba400f803204e406d819b00fe1d440074027804e01fc172802f02724b040094027803204e406d819b00fe1d4406187fd041a0324007c027001d032617080ce8187001406f817e8143551c1b5805c80ff538401781390026006408194e10d5e01fc06d813f0382070c0cd81390032007404681530432030c0078425019101fe06d813f038207bc00c80a101c601fc21f8755214a03640fb407f802a036c09f819b0272006401781bd02ca20442b4873900fe158c07580bc81c7036c09f80190f26238446b400f9eea36ec08781491ee2003c7b740df801e05e206dd4e101b600bc09c92ff0025036e0178139039e004a06ac0f1042e037a063c129000d028631785d3014102fe0d78d74805f06e4357802e81573df40838f7e805f00bc1c980978f7a1efc886820b003901a60c2861703fe153c05f8f9880730674078819100d2485a017c1b1038200840dc802f032a00e2017c1b9038600bc0558190805f1abc00e81b9028a4874852862f0c46025c1c5802e81570e2c0d880d3038205540fa818b0f4206b204ec4f70225025609e8ae680b719bc34b928900b501de03b816700a902460ec81e11699016639c81d0802f005c0c6801700b2061a042c1c10412041202cc01700b2045ca0180d1208d016600b8fdb030e063402c87b30f623fec07180850eb607a40708fa7009202ac7c74085832e038c0f1854b014901667e3818300b201547e38183002e061c0c68053027201645739403010a024457487f91ffd02167bb8f8f037649ca02cc017030e0634029813900b23fe47e38de9010a064c1098111253200ec0858ffb02f604fc0a88433046e3e9c16c830b026e072c59c4059802e06340c394030e8e014c047801b0176049c15480da80a7039409d403b8342039200bc017088e06245128683065a213409381c3012a023c24d4017802e00ec06a813500a601649a69109011e0214098917509ae0454071809d063602942a790d0813b19ec0428549036216c42aa90d1067e016c42993291182058c2c090af2532460a02cc053002e00ec06a8085144a2134006809d01c1014e01d91590d064ff48638a250a9204d49a6910100a6005c04780d5010a016409c817100c24e5c071833f00b619140b488530eb622048ae87b322720d6c8b0836d1002343a030c1b1014212fc355805c80b3016409a40178076035409a8085001e4564341832d210a005c02cc13122a9005e2888751018e446a007c6330362005c030800f001a487402c862308c214d40a640d59e763c2432d80d4826b00ec7e88ff10cb61a0c09a83b308c904d632d8de9010a2894426800d250202760b784d700d900ee04280fb1fa237a40798fe700763fec94c8f8f013a023c26b8115269a038c7d8821d0a9206c42d88555026a3e6a04ec665032a1194007800d0c66016404e403b81e63f9c6f480850076038c01ac035022a1a348868017243a00340304115811e135c08a403b81e63f9c6f480850eb600ec04784d7269a3ec410e8549036216c42aa82051f350876052831b0a9e3e6a01dcde9010a40747d3855b0a4e00ec7c786330362005e00b90e28437086c8bb80fb1fd9086e07981311fe9042610d8fe302123fba10dc131022e459a10cc197011e4802102c75b02d104ce585813283fb07f404641ab84820ac4123408d8356045c04641ab9f6e043c7dd417f835605fa0e4c20516ed03fe01e81c901fd085e0d4806d0c6506a6870846108c6188c1d980de833b06a40ce421381c201240c9409189c6024494c87d88423072c09b420ba532064a104c08f08c1081637c8b2c840706c4100c08f020902c605880f3040102c610181090162452a101c20322a506be0d788070ff234ca101c10722c908060878149229107fe84580fb1f0107f60c6872f0e4207ee8b581171fe502760d885348133027404c40fd81fa02620aac1550131) (ReplayFast.packedGroup 6 0x30002001c001930280030004006800b00590006000800f0016057c100800480030e4c0d3800b000207b40048012801b069c004c0030121001e07e8150800b002c0098019000a07c40d48038800b05040c84003871e002c0e094d5001600243de800526ba000c0f6924d0c0100160038123001600243de87bf000a034c015811d16160c8c22092c50485002635980038012002c06981cd000500260df800b0401001e005802b00590016005802b000a1e943de87b90d56001c009801703da00fc06b80cb0ebe1e12003c00b000a1e943de91ef0196002c01580d3000a00fc0b040058016019c008800d000a07b40918009018d001600380270009001e00580d31116028a002c88b00160044006806701a6001400486f1000e03fc0b94007800e16da004c00b01a600acaac801e800f001c00a8008800b002c008800d00ce034c00281ef000e1bc400a80cd007a04ac806817d2029005635180368023002c069802b03e6071c107812c801b019c0bb800b005611ec06980b7034a498a005c00b004e06c4033802b027e05ec00681b718ae014a006c1b10016019c09f80110056055c013800d071e04ba008c00b005604fc0548052801b002c09f81b100ce01fc00581df080a05ec8ee85a50b46075c1ed80a9288210c49f0937a801706c4006800b027e0542007c1dd00490036006813f2601003609f92fc801304ac01140038372008402f800121c206543df40018226003c0008019011e00340088003005e00640f9800f00020e4c0d98009036e0262008c00f00020e4c001802f002210e4094807100aa2b9c04687e30aba14e40044011801e00041c98003005e00a405d8077001307ec08780fb1fb900060078511000200ac001802f003a023c27181c30086021a000c39300320004001802f003a00540ed8033255100060078511005e000c00e800f09c613941c9838906fa00440468031087204a402a8ae701ea1f8c0fe80010012473c8ee936f003500c6046801d09ca138c028800f0362551c0748491048206ac14382ab27e607f407a805d015a116c018401186fa0e4c001802f003a138c0c6808f05460aa414f82d327e600ec008866508be079c01a800700824a14a2f8154808306c405781eb01f22042008c051003a4a04373813f014210e4008803480770a8401a8007042a078a01ac00f025200d2019c03300ae06c40264033827e015a00dc01d0032138c26b808f008a01443da86652532006c40a807906aa018c09f804c803738ac1f58491035601ca006c01b0175000e0018393008e0e3c01d800f006600bc996921f221a188c00687b525021dec020400380660c6c001404780660e3c1c9803b005e0d74007831b0a2205fc00781bd255222b4020c0c709a100ee1c9802f01e200cc01d804700820c6c87a835d221a01242758027012a01a2024c75315ce02542e3821b0a9e03ec8664047806600bc0788047243e0034a03812900c9011e019803b011e010e09480a4807700bc06a403595ce2ba43638a88805f0e4c01780338226080c00c4031821a350a017c23b0d5e0df411c838f0f6210e4512802f02ae04a402c402f871e10e4094813f005b08040094017805603740094005804605ac0a74003800604240628005002e45e40988ff6802f03ec0798fee800b28940d8806d016a023c8704003805a000c002817901f6045c8b64005802e05fc0028034802f37e407d8f428007000c016817f004600cc2a78041036215949a581d50612011c00b802f235600349a688d700623fdc7d9814b0c86016a018c0fb21f24164885864f04c600c2017c0330a9e00ba019d00501f64622017d34d005e03ec8858205230d00be801802f1f65000e016817f000a008c001929902e205e46fc80350f6900b6019846b033e00ec0019299009203840fc8129005900ee019846b033e001401181170a9a37e402081b10aca07e43d887ad01c2063c801803b1f2203a403e80428083019c21c4033804600cc0208fe3033e05c4024804b215243ac03080670872013c0ad40678056021a027cfe302e2013a030c0230aca013e3d6807d22e10106019800d244500ce019940300823f8c068904880834c1c07084d7280600149f38a2527aa05ba019c00f0a22067c04781c31449008e7458e89013a433c019811f0082434c02790cb0d06488c512800d1f3a06c4030922d00460384864404f813a433c019811f022e3e72020c09d219e00cc08f80fb1f3900ce7ce80bd0082434c04e90cf0066432c02790b9030217fa027c04121a602748678033003a13a486c90cb11ea0104869809d219e00cc00e81d50a4e013c46988bb030203ba027c09d0032433a020c09d219e003c2888f9d0302027486784b12196004c015804121b21eb486d85650a9610e2020c09d219e12cc0b690c880673e7407d8f9d023e02f401980d1203100ce0898067217a01ac9e08f9d01f6047c25680752192436c037855300823e747448e8b02be03f4a88809f254e01ec8339397009e065c019814706424362033cf9d01f63e7425690c900ce06d203ac4b121a612b48648f9d0f0e01d485e8181036901d69e0806b0b8a0412037c11f0026019e0c08f9c80b3004c954808b01ea01c41f2809b0505015e0cc84e5038a06ec1f080830201014e03f825e8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29846 : (runProg 6 (evenMask 217) (s29846,get4 s29846 0) p29846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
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
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h68 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3273,(R (R Z6880 u68 68) u128 128),(R u1 Z3 1)⟩,⟨(R u84 Z922 84),(R (R Z4559 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1569 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6036,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z244,Z3585,Z7129,Z244⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6276,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,Z3876,Z7592,Z489⟩,⟨Z1309,Z5062,Z1309,Z1309⟩,⟨(R u8 Z2048 8),Z5668,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2815,Z6538,Z2815,Z2815⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4251,(R Z7816 u128 128),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u84 Z1450 84),Z5182,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5803,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z2987 124),(R Z6740 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,(R Z6958 u128 128),(R u65 Z29 65)⟩,⟨(R u84 Z972 84),(R (R Z4630 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1624,Z5312,Z1624,Z1624⟩,⟨(R u49 Z2505 49),(R Z6098 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3642,Z7180,(R Z296 u72 72)⟩,⟨Z1178,Z4975,Z1178,Z1178⟩,⟨(R u44 Z1833 44),Z5553,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u124 Z2659 124),Z6408,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z510,Z4070,Z7654,Z510⟩,⟨Z1349,Z5098,Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6588,Z2844,Z2844⟩⟩,⟨⟨Z671,Z4378,Z671,Z671⟩,⟨(R u29 Z1477 29),Z5225,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),(R Z6796 u68 68),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z6993,(R u65 Z66 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4691,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5456 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6148,Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3735,Z7341,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1203,Z5000,Z1203,Z1203⟩,⟨(R u109 Z1906 109),Z5588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6452,Z2731,Z2731⟩⟩,⟨⟨Z545,Z4122,Z7725,Z545⟩,⟨Z1383,Z5125,Z1383,Z1383⟩,⟨(R Z2184 u108 108),Z5733,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2867,Z6668,Z2867,Z2867⟩⟩,⟨⟨(R Z772 u80 80),Z4447,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1499 93),Z5246,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z5962 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6829 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R Z7035 u128 128),(R u65 Z125 65)⟩,⟨Z1108,Z4916,Z1108,Z1108⟩,⟨Z1759,(R (R Z5484 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6202,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3827,Z7504,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u84 Z1240 84),(R (R Z5029 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1961,(R (R Z5630 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2775,(R Z6489 u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z566 16),Z4203,(R Z7762 u128 128),(R u16 Z566 16)⟩,⟨Z1413,Z5155,Z1413,Z1413⟩,⟨(R Z2237 u108 108),(R (R Z5767 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6705 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4519,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1532 93),Z5266,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R Z6000 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R Z6854 u68 68),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3280,Z6896,(R u1 Z12 1)⟩,⟨Z926,Z4568,Z926,Z926⟩,⟨(R u93 Z1583 93),Z5293,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6060,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z262 8),Z3595,(R Z7136 u128 128),(R u8 Z262 8)⟩,⟨Z1145,(R (R Z4958 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z6290 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z497,Z3880,Z7618,Z497⟩,⟨Z1321,Z5067,Z1321,Z1321⟩,⟨Z2068,Z5676,Z2068,Z2068⟩,⟨Z2822,Z6552,Z2822,Z2822⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4326,(R Z7842 u128 128),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5208,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2300 45),Z5810,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3018,(R Z6748 u68 68),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z6971,(R u65 Z34 65)⟩,⟨(R u84 Z1016 84),(R (R Z4635 u39 39) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1643,Z5426,Z1643,Z1643⟩,⟨(R u113 Z2509 113),Z6114,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3651,(R Z7264 u128 128),Z300⟩,⟨Z1184,Z4980,Z1184,Z1184⟩,⟨Z1837,(R (R Z5561 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z6420,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z518,Z4086,Z7662,Z518⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨(R u44 Z2147 44),(R (R Z5717 u39 39) u103 103),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2849,Z6610,Z2849,Z2849⟩⟩,⟨⟨Z715,(R (R Z4392 u39 39) u103 103),Z715,Z715⟩,⟨(R u93 Z1486 93),Z5229,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,(R Z6803 u68 68),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7008 u128 128),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4718,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,Z5462,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6156,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3763,(R Z7361 u128 128),(R u8 Z360 8)⟩,⟨Z1210,Z5008,Z1210,Z1210⟩,⟨Z1937,Z5603,Z1937,Z1937⟩,⟨Z2750,Z6460,Z2750,Z2750⟩⟩,⟨⟨Z550,Z4146,Z7733,Z550⟩,⟨Z1391,Z5138,Z1391,Z1391⟩,⟨Z2189,Z5739,Z2189,Z2189⟩,⟨Z2873,Z6678,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z778 16),Z4467,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1504 29),Z5251,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z5974 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6838 u68 68) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3539,Z7087,(R u65 Z129 65)⟩,⟨Z1118,Z4922,Z1118,Z1118⟩,⟨Z1763,Z5490,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6216,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,Z7531,(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5034 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1967,Z5643,Z1967,Z1967⟩,⟨Z2780,Z6500,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z570 16),Z4218,Z7782,(R u16 Z570 16)⟩,⟨Z1425,Z5163,Z1425,Z1425⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨Z2946,(R Z6713 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4526,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z5275,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),(R Z6012 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3234,(R Z6859 u68 68),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z6912,(R u65 Z21 65)⟩,⟨(R Z958 u20 20),Z4588,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1593 93),Z5299,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6072,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z281,Z3615,Z7149,Z281⟩,⟨Z1154,Z4965,Z1154,Z1154⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6370,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z3884,Z7637,Z501⟩,⟨Z1329,Z5072,Z1329,Z1329⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5685 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2835,(R Z6565 u128 128),Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4350,(R Z7848 u128 128),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5216,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2310 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3023 u60 60),(R (R Z6763 u68 68) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,Z6976,(R u1 Z38 1)⟩,⟨(R u84 Z1022 84),Z4651,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5434,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),Z6124,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3677,Z7285,Z343⟩,⟨Z1193,Z4984,Z1193,Z1193⟩,⟨Z1850,Z5567,Z1850,Z1850⟩,⟨(R u84 Z2673 84),Z6436,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z531,Z4094,Z7680,Z531⟩,⟨Z1362,Z5110,Z1362,Z1362⟩,⟨Z2156,Z5723,Z2156,Z2156⟩,⟨Z2854,Z6620,Z2854,Z2854⟩⟩,⟨⟨(R Z721 u80 80),Z4408,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1490 93),Z5234,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z5864,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3087 124),(R Z6813 u68 68),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,Z7013,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4907,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1734,Z5467,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3794,Z7383,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u8 Z1221 8),Z5014,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1947,Z5611,Z1947,Z1947⟩,⟨Z2763,Z6472,Z2763,Z2763⟩⟩,⟨⟨Z557,Z4170,(R Z7740 u128 128),Z557⟩,⟨Z1402,Z5143,Z1402,Z1402⟩,⟨Z2209,Z5748,Z2209,Z2209⟩,⟨Z2885,Z6683,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4483 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1508 29),Z5257,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R Z5984 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3180,(R Z6843 u68 68),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3564,Z7110,(R Z165 u20 20)⟩,⟨Z1124,Z4928,Z1124,Z1124⟩,⟨Z1789,Z5501,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6244,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z3856,Z7542,Z455⟩,⟨(R u29 Z1266 29),Z5047,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,Z5649,Z1974,Z1974⟩,⟨Z2784,Z6514,Z2784,Z2784⟩⟩,⟨⟨(R u44 Z574 44),Z4227,(R Z7795 u128 128),(R u44 Z574 44)⟩,⟨Z1440,(R (R Z5167 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u44 Z2247 44),(R (R Z5789 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z2972 u60 60),(R Z6722 u68 68),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5279,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z6020 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3259 u128 128),(R Z6869 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R Z6931 u128 128),(R u65 Z25 65)⟩,⟨(R u84 Z968 84),Z4619,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1606,Z5305,Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z6084,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z292,Z3632,Z7165,Z292⟩,⟨Z1169,Z4970,Z1169,Z1169⟩,⟨(R u44 Z1829 44),(R (R Z5543 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2651 u20 20),(R Z6398 u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z506,Z4054,Z7643,Z506⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5697,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),Z6578,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4366,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),Z5221,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3029 124),(R Z6771 u68 68),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,Z6984,(R u1 Z42 1)⟩,⟨(R u84 Z1030 84),Z4666,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6132,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3726,(R Z7319 u128 128),(R (R Z350 u72 72) u103 103)⟩,⟨Z1198,Z4993,Z1198,Z1198⟩,⟨(R (R Z1869 u68 68) u108 108),Z5577,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),(R Z6448 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z4106,Z7692,Z541⟩,⟨Z1370,(R (R Z5119 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2179,(R (R Z5727 u39 39) u103 103),Z2179,Z2179⟩,⟨Z2862,Z6654,Z2862,Z2862⟩⟩,⟨⟨Z750,Z4430,Z750,Z750⟩,⟨(R u93 Z1495 93),Z5241,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z5954 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6821 u68 68),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R Z7026 u128 128),(R u1 Z101 1)⟩,⟨Z1095,Z4911,Z1095,Z1095⟩,⟨Z1753,Z5475,Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6192,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3813,(R Z7396 u128 128),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u84 Z1232 84),Z5022,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1954,Z5621,Z1954,Z1954⟩,⟨Z2771,Z6478,Z2771,Z2771⟩⟩,⟨⟨Z562,Z4187,Z7754,Z562⟩,⟨Z1409,Z5148,Z1409,Z1409⟩,⟨Z2233,(R (R Z5762 u39 39) u103 103),Z2233,Z2233⟩,⟨(R Z2892 u128 128),Z6696,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4514,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1528 93),Z5261,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R Z5992 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3205 u128 128),(R Z6850 u68 68),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3575,(R Z7117 u128 128),(R u65 Z226 65)⟩,⟨Z1134,Z4932,Z1134,Z1134⟩,⟨Z1811,(R (R Z5513 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6256,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z483,Z3868,(R Z7556 u128 128),Z483⟩,⟨(R u93 Z1292 93),Z5056,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2043 8),Z5662,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2796,Z6528,Z2796,Z2796⟩⟩,⟨⟨Z579,Z4238,(R Z7807 u128 128),Z579⟩,⟨(R u124 Z1446 124),Z5172,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2255 44),(R (R Z5795 u39 39) u103 103),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z2983 124),(R Z6727 u68 68),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4540,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),Z5284,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R (R Z6026 u68 68) u128 128),Z2435,Z2435⟩,⟨Z3266,(R Z6874 u68 68),Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3274,(R (R Z6882 u68 68) u128 128),(R u1 Z5 1)⟩,⟨(R u84 Z923 84),(R (R Z4560 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6052,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z247,Z3589,Z7131,Z247⟩,⟨Z1142,Z4955,Z1142,Z1142⟩,⟨(R Z1817 u103 103),Z5523,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6280,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z491,Z3877,(R Z7596 u128 128),Z491⟩,⟨Z1310,Z5064,Z1310,Z1310⟩,⟨(R u8 Z2049 8),Z5670,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2817,Z6546,Z2817,Z2817⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4314,Z7834,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1451,Z5183,Z1451,Z1451⟩,⟨(R (R u44 Z2268 44) u60 60),Z5806,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z2988 124),(R Z6743 u68 68),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z6959,(R u65 Z30 65)⟩,⟨Z979,(R (R Z4631 u39 39) u103 103),Z979,Z979⟩,⟨(R u16 Z1625 16),Z5421,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2506 113),(R Z6100 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3644,(R Z7187 u128 128),(R Z297 u72 72)⟩,⟨Z1180,Z4977,Z1180,Z1180⟩,⟨Z1834,Z5554,Z1834,Z1834⟩,⟨(R u124 Z2662 124),Z6412,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z511,Z4075,Z7658,Z511⟩,⟨Z1353,Z5100,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5712,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2845,Z6592,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z682 16),Z4384,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1483 29),Z5226,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),(R Z6797 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z6995,(R u65 Z67 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4696,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6150,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3738,(R Z7342 u128 128),(R u8 Z356 8)⟩,⟨(R u8 Z1204 8),Z5002,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1920 u103 103),Z5593,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z6454,Z2734,Z2734⟩⟩,⟨⟨Z546,Z4130,(R Z7726 u128 128),Z546⟩,⟨Z1386,Z5128,Z1386,Z1386⟩,⟨(R Z2185 u108 108),Z5734,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2869,(R Z6670 u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z773 u80 80),Z4454,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R Z5964 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6830 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,Z7056,(R u65 Z126 65)⟩,⟨Z1114,Z4917,Z1114,Z1114⟩,⟨Z1760,(R (R Z5486 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6204,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3829,Z7514,Z406⟩,⟨Z1242,(R (R Z5030 u39 39) u103 103),Z1242,Z1242⟩,⟨Z1962,(R (R Z5631 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2776,(R Z6490 u128 128),Z2776,Z2776⟩⟩,⟨⟨Z567,Z4210,(R Z7767 u128 128),Z567⟩,⟨Z1414,Z5159,Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z5768,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2933 113),(R Z6706 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4522 u39 39) u103 103),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1533 93),Z5267,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),(R Z6006 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,(R (R Z6855 u68 68) u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3284,Z6897,(R u1 Z18 1)⟩,⟨Z934,Z4576,Z934,Z934⟩,⟨(R u93 Z1590 93),Z5294,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6062,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z263 8),Z3596,Z7146,(R u8 Z263 8)⟩,⟨Z1146,Z4961,Z1146,Z1146⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z6292 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,Z3881,(R Z7622 u128 128),Z498⟩,⟨Z1322,Z5068,Z1322,Z1322⟩,⟨Z2070,Z5679,Z2070,Z2070⟩,⟨Z2828,Z6556,Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4327,Z7844,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5210,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2301 45),Z5816,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3020 u60 60),(R Z6753 u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z6972,Z35⟩,⟨(R u84 Z1017 84),(R (R Z4642 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1653 u80 80),Z5427,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),Z6118,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3671,Z7267,(R u8 Z306 8)⟩,⟨Z1186,Z4981,Z1186,Z1186⟩,⟨(R u44 Z1838 44),(R (R Z5562 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6428,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z519,Z4087,(R Z7666 u128 128),Z519⟩,⟨Z1357,Z5106,Z1357,Z1357⟩,⟨(R u44 Z2150 44),Z5718,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2851,Z6612,Z2851,Z2851⟩⟩,⟨⟨(R Z718 u80 80),Z4402,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5853,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R (R Z6805 u68 68) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7010,(R u65 Z71 65)⟩,⟨Z1065,Z4730,Z1065,Z1065⟩,⟨Z1729,Z5463,Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z6164,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3767,(R Z7369 u128 128),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1211 8),Z5010,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1943,Z5604,Z1943,Z1943⟩,⟨Z2754,Z6462,Z2754,Z2754⟩⟩,⟨⟨Z551,Z4147,Z7735,Z551⟩,⟨Z1394,Z5139,Z1394,Z1394⟩,⟨(R u44 Z2197 44),Z5743,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2876,Z6680,Z2876,Z2876⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4474,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1505 29),Z5253,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z5978 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6839 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z7099,(R u65 Z130 65)⟩,⟨Z1119,Z4923,Z1119,Z1119⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨Z2575,Z6220,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z441 65),Z3850,(R Z7538 u128 128),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨Z2781,Z6502,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z571 16),Z4219,Z7783,(R u16 Z571 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5164,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2243 44),Z5779,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2965,(R Z6718 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4527,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,Z5276,Z1552,Z1552⟩,⟨(R u109 Z2409 109),(R Z6014 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3235,(R Z6860 u68 68),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6920,(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R (R Z4591 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1594 93),Z5301,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6080,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z282,Z3617,Z7150,Z282⟩,⟨Z1155,Z4966,Z1155,Z1155⟩,⟨(R u44 Z1826 44),Z5537,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2626,Z6372,Z2626,Z2626⟩⟩,⟨⟨Z502,Z3885,Z7638,Z502⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5686 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),(R Z6568 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4352,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5217,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2312 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3024 u60 60),(R Z6766 u68 68),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,Z6977,(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z4654,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5438,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z6126,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3707,(R Z7286 u128 128),(R Z347 u72 72)⟩,⟨Z1195,Z4986,Z1195,Z1195⟩,⟨Z1856,Z5571,Z1856,Z1856⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6440,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z534,Z4095,(R Z7681 u128 128),Z534⟩,⟨Z1365,Z5114,Z1365,Z1365⟩,⟨Z2161,Z5724,Z2161,Z2161⟩,⟨Z2855,Z6624,Z2855,Z2855⟩⟩,⟨⟨Z722,Z4414,Z722,Z722⟩,⟨(R u93 Z1491 93),Z5236,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z5865,Z2329,Z2329⟩,⟨(R u124 Z3093 124),(R (R Z6817 u68 68) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z7014,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4908,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6185,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3797,(R Z7387 u128 128),(R u8 Z365 8)⟩,⟨(R u84 Z1228 84),Z5017,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,Z5612,Z1948,Z1948⟩,⟨Z2764,Z6474,Z2764,Z2764⟩⟩,⟨⟨Z559,Z4172,Z7742,Z559⟩,⟨Z1406,Z5144,Z1406,Z1406⟩,⟨Z2229,Z5749,Z2229,Z2229⟩,⟨(R Z2887 u128 128),Z6684,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4498,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1509 29),Z5258,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R Z5986 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3181,(R Z6844 u68 68),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z194,Z3566,Z7112,Z194⟩,⟨Z1131,(R (R Z4929 u39 39) u103 103),Z1131,Z1131⟩,⟨Z1799,Z5502,Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z6246,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3857,Z7543,Z459⟩,⟨(R u93 Z1281 93),Z5049,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5652,Z1975,Z1975⟩,⟨Z2785,Z6516,Z2785,Z2785⟩⟩,⟨⟨(R u44 Z575 44),Z4231,(R Z7796 u128 128),(R u44 Z575 44)⟩,⟨(R u124 Z1443 124),(R (R Z5168 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2249 44),(R (R Z5791 u39 39) u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z2973 124),(R Z6723 u68 68),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5280,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R Z6022 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3260 u128 128),(R Z6870 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z6947,(R u65 Z26 65)⟩,⟨(R u84 Z969 84),(R (R Z4622 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1616 16),Z5306,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2494 49),Z6088,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z293,Z3633,(R Z7166 u128 128),Z293⟩,⟨Z1170,(R (R Z4971 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1830,Z5545,Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6400 u128 128),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z507,Z4055,Z7647,Z507⟩,⟨Z1345,(R (R Z5094 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z5698,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6580,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4367,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5222,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3030 124),(R Z6774 u68 68),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z6987,(R u1 Z43 1)⟩,⟨(R u84 Z1033 84),Z4670,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5449,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6134,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3729,Z7323,(R (R Z351 u72 72) u103 103)⟩,⟨Z1199,(R (R Z4994 u39 39) u103 103),Z1199,Z1199⟩,⟨(R (R Z1870 u68 68) u108 108),Z5579,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2714 113),Z6449,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z542,Z4114,Z7693,Z542⟩,⟨Z1375,Z5121,Z1375,Z1375⟩,⟨Z2180,(R (R Z5728 u39 39) u103 103),Z2180,Z2180⟩,⟨Z2864,Z6656,Z2864,Z2864⟩⟩,⟨⟨Z767,Z4434,Z767,Z767⟩,⟨(R u93 Z1496 93),Z5242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z5956 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6823 u68 68),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,Z7028,(R u1 Z102 1)⟩,⟨Z1101,Z4912,Z1101,Z1101⟩,⟨Z1755,Z5476,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6194,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3818,(R Z7397 u128 128),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u84 Z1234 84),Z5023,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1956,Z5623,Z1956,Z1956⟩,⟨Z2772,Z6480,Z2772,Z2772⟩⟩,⟨⟨Z563,Z4194,(R Z7758 u128 128),Z563⟩,⟨Z1410,(R (R Z5149 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2234,(R (R Z5763 u39 39) u103 103),Z2234,Z2234⟩,⟨(R u49 Z2895 49),(R Z6697 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z790 16),Z4515,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1529 93),Z5262,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z5994 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u128 128),(R Z6851 u68 68),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3577,Z7120,(R u65 Z227 65)⟩,⟨Z1135,Z4933,Z1135,Z1135⟩,⟨(R Z1812 u103 103),Z5516,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6260,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z485,Z3873,Z7559,Z485⟩,⟨(R u93 Z1293 93),Z5058,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,Z5665,Z2044,Z2044⟩,⟨Z2805,(R Z6532 u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u44 Z580 44),Z4246,Z7810,(R u44 Z580 44)⟩,⟨(R u84 Z1447 84),Z5173,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2257 44),Z5796,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z2984 124),(R (R Z6730 u68 68) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4546,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z6027 u68 68) u128 128),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3267,(R Z6875 u68 68),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3278,(R (R Z6883 u68 68) u128 128),(R u1 Z6 1)⟩,⟨(R u84 Z924 84),Z4563,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2455 16),Z6054,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u8 Z250 8),Z3591,Z7132,(R u8 Z250 8)⟩,⟨Z1143,Z4956,Z1143,Z1143⟩,⟨Z1818,(R (R Z5524 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6284,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z492,Z3878,Z7597,Z492⟩,⟨Z1311,(R (R Z5065 u39 39) u103 103),Z1311,Z1311⟩,⟨(R u8 Z2050 8),Z5674,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2818,Z6548,Z2818,Z2818⟩⟩,⟨⟨(R u44 Z585 44),Z4318,Z7835,(R u44 Z585 44)⟩,⟨(R u124 Z1452 124),Z5185,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2297 45),Z5807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,(R Z6744 u68 68),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z6966,(R u65 Z31 65)⟩,⟨Z980,(R (R Z4632 u39 39) u103 103),Z980,Z980⟩,⟨(R u16 Z1626 16),(R (R Z5423 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2507 113),Z6102,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z298,Z3647,Z7207,Z298⟩,⟨Z1181,Z4978,Z1181,Z1181⟩,⟨(R u44 Z1835 44),(R (R Z5559 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6416,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z512,Z4078,(R Z7659 u128 128),Z512⟩,⟨Z1354,Z5101,Z1354,Z1354⟩,⟨Z2133,Z5713,Z2133,Z2133⟩,⟨Z2846,Z6596,Z2846,Z2846⟩⟩,⟨⟨Z696,(R (R Z4390 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1484 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3035 124),(R Z6798 u68 68),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z6996,(R u65 Z68 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4704,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6153,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3739,Z7349,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1205,(R (R Z5004 u39 39) u103 103),Z1205,Z1205⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨Z2748,Z6456,Z2748,Z2748⟩⟩,⟨⟨Z547,Z4138,(R Z7729 u128 128),Z547⟩,⟨Z1389,(R (R Z5130 u39 39) u103 103),Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z5737,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2870,(R Z6672 u128 128),Z2870,Z2870⟩⟩,⟨⟨(R Z774 u80 80),Z4462,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),Z5249,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R Z5966 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6831 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7064,(R u65 Z127 65)⟩,⟨Z1116,Z4919,Z1116,Z1116⟩,⟨Z1761,(R (R Z5487 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6212,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,Z7523,(R u1 Z408 1)⟩,⟨(R u84 Z1245 84),(R (R Z5031 u39 39) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1963,Z5638,Z1963,Z1963⟩,⟨Z2777,(R Z6492 u128 128),Z2777,Z2777⟩⟩,⟨⟨Z568,Z4211,Z7770,Z568⟩,⟨Z1416,Z5160,Z1416,Z1416⟩,⟨(R Z2239 u108 108),Z5770,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6708 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4523 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1534 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),(R Z6008 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3216,(R Z6857 u68 68),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z6901,(R u65 Z19 65)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨(R u93 Z1591 93),Z5296,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6064,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z267,Z3613,Z7147,Z267⟩,⟨Z1147,Z4962,Z1147,Z1147⟩,⟨(R u44 Z1823 44),Z5531,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2615 113),Z6354,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z3882,Z7625,Z499⟩,⟨Z1323,Z5069,Z1323,Z1323⟩,⟨Z2073,(R (R Z5682 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2831,Z6560,Z2831,Z2831⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4343,(R Z7845 u128 128),(R (R Z614 u80 80) u108 108)⟩,⟨(R u84 Z1456 84),Z5213,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2303 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3021 u60 60),(R Z6756 u68 68),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,Z6973,(R u1 Z36 1)⟩,⟨(R u84 Z1019 84),(R (R Z4643 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1654 u128 128),Z5430,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),Z6120,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3672,(R Z7271 u128 128),(R u8 Z308 8)⟩,⟨Z1190,Z4982,Z1190,Z1190⟩,⟨Z1845,(R (R Z5564 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u124 Z2671 124),Z6430,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z522,(R (R Z4090 u39 39) u103 103),(R Z7677 u128 128),Z522⟩,⟨Z1359,(R (R Z5107 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u44 Z2151 44),Z5720,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2852,Z6614,Z2852,Z2852⟩⟩,⟨⟨(R Z719 u80 80),Z4404,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1488 93),Z5231,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5855,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3080 124),(R Z6808 u68 68),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7011,Z88⟩,⟨(R u93 Z1070 93),Z4904,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1730,Z5464,Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R Z6166 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3773,Z7371,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1215 8),Z5011,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1945,Z5606,Z1945,Z1945⟩,⟨Z2757,Z6464,Z2757,Z2757⟩⟩,⟨⟨Z555,(R (R Z4158 u39 39) u103 103),Z7736,Z555⟩,⟨Z1395,(R (R Z5140 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u44 Z2198 44),Z5745,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2878,Z6681,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z781 16),Z4476,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1506 29),Z5254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R Z5980 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z6840 u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3542,Z7102,(R Z139 u68 68)⟩,⟨Z1121,Z4924,Z1121,Z1121⟩,⟨(R Z1786 u39 39),Z5495,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z6228,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7540,(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),Z5038,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,Z5646,Z1971,Z1971⟩,⟨Z2782,Z6504,Z2782,Z2782⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4222 u39 39) u103 103),(R Z7786 u128 128),(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5165 u39 39) u103 103),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),Z5784,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z2969 u60 60),(R Z6719 u68 68),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4531,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R (R Z5277 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z6016 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,(R Z6861 u68 68),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z6921,(R u65 Z23 65)⟩,⟨(R Z960 u20 20),Z4595,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1595 93),Z5302,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2491 49),Z6081,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z290,Z3619,(R Z7151 u128 128),Z290⟩,⟨Z1158,Z4967,Z1158,Z1158⟩,⟨(R u44 Z1827 44),Z5538,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2628,Z6382,Z2628,Z2628⟩⟩,⟨⟨Z503,Z3886,Z7640,Z503⟩,⟨Z1336,Z5091,Z1336,Z1336⟩,⟨(R (R Z2081 u72 72) u103 103),Z5688,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z6570,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4354,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5218,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3026 124),(R Z6768 u68 68),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,Z6980,(R u1 Z40 1)⟩,⟨(R u84 Z1026 84),Z4658,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5439,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z6128,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3710,(R Z7291 u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1196,Z4987,Z1196,Z1196⟩,⟨(R (R Z1866 u68 68) u108 108),Z5572,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2681,Z6444,Z2681,Z2681⟩⟩,⟨⟨Z536,Z4099,(R Z7684 u128 128),Z536⟩,⟨Z1368,Z5115,Z1368,Z1368⟩,⟨Z2170,(R (R Z5725 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2858,(R Z6626 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨(R u93 Z1492 93),Z5238,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z5868,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6819 u68 68),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7015 u128 128),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4909,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1736,Z5469,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6186,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3799,Z7390,(R u8 Z366 8)⟩,⟨Z1229,Z5019,Z1229,Z1229⟩,⟨Z1950,Z5613,Z1950,Z1950⟩,⟨Z2768,Z6476,Z2768,Z2768⟩⟩,⟨⟨Z560,Z4174,Z7743,Z560⟩,⟨Z1407,Z5146,Z1407,Z1407⟩,⟨Z2230,Z5752,Z2230,Z2230⟩,⟨(R Z2888 u128 128),(R Z6688 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4506,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1510 29),Z5259,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),(R Z5988 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3182,(R (R Z6847 u68 68) u128 128),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3568,Z7113,(R u1 Z195 1)⟩,⟨Z1132,Z4930,Z1132,Z1132⟩,⟨Z1800,Z5504,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6248,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z3861,Z7544,Z478⟩,⟨(R u93 Z1286 93),Z5052,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R (R Z5655 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2786,Z6520,Z2786,Z2786⟩⟩,⟨⟨(R u16 Z576 16),Z4234,Z7803,(R u16 Z576 16)⟩,⟨(R u84 Z1444 84),(R (R Z5170 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2251 44),(R (R Z5792 u39 39) u103 103),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z2975 124),(R Z6725 u68 68),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4538,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5281,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R Z6024 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3261 u128 128),(R Z6872 u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z6951,(R u65 Z27 65)⟩,⟨(R u84 Z970 84),(R (R Z4623 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1617,Z5308,Z1617,Z1617⟩,⟨(R u49 Z2496 49),Z6092,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3639,(R Z7169 u128 128),(R Z294 u72 72)⟩,⟨Z1172,Z4972,Z1172,Z1172⟩,⟨Z1831,Z5547,Z1831,Z1831⟩,⟨(R (R Z2653 u20 20) u60 60),Z6402,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z508,Z4062,(R Z7651 u128 128),Z508⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5700,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6582,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4370,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5223,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3031 124),(R (R Z6778 u68 68) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z6991 u128 128),(R u1 Z44 1)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4671,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5454,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6136,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3732,(R Z7331 u128 128),(R Z352 u103 103)⟩,⟨Z1200,Z4995,Z1200,Z1200⟩,⟨(R u45 Z1879 45),Z5580,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),Z6450,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z543,Z4118,(R Z7696 u128 128),Z543⟩,⟨Z1376,Z5122,Z1376,Z1376⟩,⟨Z2182,(R (R Z5730 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2865,Z6660,Z2865,Z2865⟩⟩,⟨⟨Z768,(R (R Z4438 u39 39) u103 103),Z768,Z768⟩,⟨(R u93 Z1497 93),Z5243,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z5958 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z6824 u68 68),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,Z7029,(R u1 Z103 1)⟩,⟨Z1102,(R (R Z4913 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1756,Z5480,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6196,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3823,Z7493,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1236,Z5024,Z1236,Z1236⟩,⟨Z1957,(R (R Z5627 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2773,Z6484,Z2773,Z2773⟩⟩,⟨⟨Z564,Z4195,Z7760,Z564⟩,⟨Z1411,Z5151,Z1411,Z1411⟩,⟨Z2235,(R (R Z5764 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z6700 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4516,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1530 93),Z5263,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z5996 u68 68),Z2382,Z2382⟩,⟨(R Z3207 u128 128),(R Z6852 u68 68),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3581,Z7123,(R u65 Z232 65)⟩,⟨Z1137,Z4935,Z1137,Z1137⟩,⟨(R Z1813 u103 103),Z5520,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6272,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z486,Z3874,(R Z7577 u128 128),Z486⟩,⟨Z1304,Z5059,Z1304,Z1304⟩,⟨(R u8 Z2045 8),Z5666,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2809,Z6534,Z2809,Z2809⟩⟩,⟨⟨(R u44 Z581 44),Z4247,(R Z7811 u128 128),(R u44 Z581 44)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5178,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u44 Z2260 44),Z5797,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z2985 124),(R Z6738 u68 68),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4550,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2451 16),(R (R Z6028 u68 68) u128 128),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3268,(R Z6876 u68 68),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3279,Z6892,(R u1 Z11 1)⟩,⟨(R u84 Z925 84),Z4564,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6056,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z261 8),Z3594,Z7133,(R u8 Z261 8)⟩,⟨Z1144,Z4957,Z1144,Z1144⟩,⟨(R u44 Z1820 44),Z5525,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2612 113),Z6288,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z496,Z3879,(R Z7611 u128 128),Z496⟩,⟨Z1315,Z5066,Z1315,Z1315⟩,⟨Z2067,Z5675,Z2067,Z2067⟩,⟨Z2820,Z6550,Z2820,Z2820⟩⟩,⟨⟨Z594,Z4319,(R Z7841 u128 128),Z594⟩,⟨(R u84 Z1453 84),Z5188,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2299 45),Z5809,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R (R Z6747 u68 68) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z6970 u128 128),(R u65 Z32 65)⟩,⟨Z988,(R (R Z4634 u39 39) u103 103),Z988,Z988⟩,⟨Z1628,Z5425,Z1628,Z1628⟩,⟨(R u113 Z2508 113),Z6104,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3649,(R Z7247 u128 128),(R Z299 u72 72)⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨(R u44 Z1836 44),(R (R Z5560 u39 39) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 Z2665 124),Z6418,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z516,Z4079,Z7661,Z516⟩,⟨Z1355,Z5102,Z1355,Z1355⟩,⟨Z2136,Z5716,Z2136,Z2136⟩,⟨Z2847,(R Z6600 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z714,(R (R Z4391 u39 39) u103 103),Z714,Z714⟩,⟨(R u93 Z1485 93),Z5228,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R Z6801 u68 68),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7004,(R u65 Z69 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4714,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3756,Z7357,(R u8 Z359 8)⟩,⟨(R u8 Z1209 8),Z5007,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1936,(R (R Z5600 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2749,Z6458,Z2749,Z2749⟩⟩,⟨⟨Z548,Z4142,(R Z7731 u128 128),Z548⟩,⟨Z1390,Z5133,Z1390,Z1390⟩,⟨(R Z2188 u108 108),Z5738,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2872,Z6676,Z2872,Z2872⟩⟩,⟨⟨Z776,Z4466,Z776,Z776⟩,⟨(R u29 Z1502 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R Z5968 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6834 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,(R Z7067 u128 128),(R u65 Z128 65)⟩,⟨Z1117,Z4920,Z1117,Z1117⟩,⟨Z1762,Z5489,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6214,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R Z7530 u128 128),(R u65 Z434 65)⟩,⟨(R Z1251 u72 72),(R (R Z5032 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1966,Z5642,Z1966,Z1966⟩,⟨Z2778,Z6496,Z2778,Z2778⟩⟩,⟨⟨(R u44 Z569 44),Z4215,(R Z7775 u128 128),(R u44 Z569 44)⟩,⟨Z1419,Z5161,Z1419,Z1419⟩,⟨(R Z2240 u108 108),Z5774,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2942,(R Z6712 u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4524 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1535 93),Z5273,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z6010 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3233,(R Z6858 u68 68),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z6905,(R u65 Z20 65)⟩,⟨(R Z957 u20 20),Z4587,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1592 93),Z5297,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6068,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z272,Z3614,Z7148,Z272⟩,⟨Z1148,Z4964,Z1148,Z1148⟩,⟨Z1824,(R (R Z5534 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6362,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z3883,Z7635,Z500⟩,⟨Z1327,Z5071,Z1327,Z1327⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5683 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2834 u103 103),Z6564,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4347,Z7846,(R (R Z615 u68 68) u108 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5214 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2305 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3022 u60 60),(R Z6759 u68 68),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,Z6974,(R u1 Z37 1)⟩,⟨(R u84 Z1020 84),(R (R Z4647 u39 39) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5433,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z6122,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3675,Z7278,Z340⟩,⟨Z1191,(R (R Z4983 u39 39) u103 103),Z1191,Z1191⟩,⟨Z1847,(R (R Z5565 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6432,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z530,(R (R Z4091 u39 39) u103 103),Z7678,Z530⟩,⟨Z1360,Z5109,Z1360,Z1360⟩,⟨(R u44 Z2152 44),Z5721,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2853,Z6616,Z2853,Z2853⟩⟩,⟨⟨(R Z720 u80 80),Z4406,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1489 93),Z5233,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z5859,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3082 124),(R Z6809 u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z7012,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4906,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1733,(R (R Z5465 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2529 49),(R Z6168 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3793,(R Z7376 u128 128),(R u8 Z363 8)⟩,⟨(R u8 Z1217 8),(R (R Z5013 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1946,Z5607,Z1946,Z1946⟩,⟨Z2762,Z6470,Z2762,Z2762⟩⟩,⟨⟨Z556,(R (R Z4159 u39 39) u103 103),Z7737,Z556⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨(R u44 Z2199 44),Z5746,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2882,Z6682,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4478,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1507 29),Z5256,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),(R Z5982 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3169,(R Z6842 u68 68),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3563,Z7107,(R u8 Z159 8)⟩,⟨Z1122,Z4926,Z1122,Z1122⟩,⟨(R Z1788 u39 39),Z5499,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),(R Z6232 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3855,Z7541,(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),Z5041,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,Z5648,Z1973,Z1973⟩,⟨Z2783,Z6512,Z2783,Z2783⟩⟩,⟨⟨Z573,(R (R Z4223 u39 39) u103 103),Z7789,Z573⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5166 u39 39) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2246 44),Z5785,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z2970 u60 60),(R Z6721 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4533,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5278,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R Z6018 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3258 u128 128),(R (R Z6862 u68 68) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z6927,(R u65 Z24 65)⟩,⟨(R u84 Z967 84),Z4604,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1604,Z5303,Z1604,Z1604⟩,⟨(R u49 Z2492 49),Z6082,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z291,Z3620,(R Z7162 u128 128),Z291⟩,⟨Z1167,Z4968,Z1167,Z1167⟩,⟨Z1828,Z5541,Z1828,Z1828⟩,⟨(R (R Z2650 u20 20) u60 60),Z6386,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z504,Z4050,(R Z7642 u128 128),Z504⟩,⟨Z1341,Z5092,Z1341,Z1341⟩,⟨(R Z2082 u72 72),Z5694,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2838 u103 103),Z6572,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4362,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z5220,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3028 124),(R Z6770 u68 68),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,Z6983,(R u1 Z41 1)⟩,⟨(R u84 Z1028 84),Z4659,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6130,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3725,Z7312,(R (R Z349 u72 72) u103 103)⟩,⟨Z1197,Z4990,Z1197,Z1197⟩,⟨(R (R Z1868 u68 68) u108 108),Z5573,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R Z6446 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z539,Z4102,Z7688,Z539⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨Z2171,(R (R Z5726 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2859,(R Z6628 u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u16 Z729 16),Z4427,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1493 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5871,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6820 u68 68),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,Z7022,(R u1 Z100 1)⟩,⟨Z1091,Z4910,Z1091,Z1091⟩,⟨Z1749,Z5472,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6188,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3800,(R Z7391 u128 128),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1231,(R (R Z5021 u39 39) u103 103),Z1231,Z1231⟩,⟨Z1951,Z5619,Z1951,Z1951⟩,⟨Z2769,Z6477,Z2769,Z2769⟩⟩,⟨⟨Z561,Z4182,(R Z7747 u128 128),Z561⟩,⟨Z1408,Z5147,Z1408,Z1408⟩,⟨Z2232,Z5757,Z2232,Z2232⟩,⟨(R Z2891 u128 128),Z6692,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u16 Z787 16),Z4510,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1527 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R Z5990 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,(R Z6848 u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3574,Z7114,(R u65 Z221 65)⟩,⟨Z1133,Z4931,Z1133,Z1133⟩,⟨Z1801,Z5505,Z1801,Z1801⟩,⟨(R u49 Z2588 49),Z6252,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z482,Z3866,(R Z7545 u128 128),Z482⟩,⟨(R u93 Z1287 93),Z5053,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z5658,Z2030,Z2030⟩,⟨Z2787,Z6524,Z2787,Z2787⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4236,Z7806,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1445,(R (R Z5171 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u44 Z2253 44),(R (R Z5794 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z2976 124),(R Z6726 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z883,Z4539,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5283,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2433 u103 103),(R (R Z6025 u68 68) u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3263,(R (R Z6873 u68 68) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,Z6954,(R u65 Z28 65)⟩,⟨(R u84 Z971 84),(R (R Z4627 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u16 Z1623 16),Z5309,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2499 49),Z6096,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3641,Z7177,(R Z295 u72 72)⟩,⟨Z1177,Z4974,Z1177,Z1177⟩,⟨(R u44 Z1832 44),(R (R Z5551 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6404,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z509,Z4066,Z7652,Z509⟩,⟨Z1348,Z5097,Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z5701,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2842,Z6584,Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4374,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z5224,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),(R Z6795 u68 68),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,Z6992,(R u1 Z45 1)⟩,⟨(R u84 Z1037 84),Z4679,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6138,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3733,Z7334,(R u8 Z354 8)⟩,⟨Z1201,Z4997,Z1201,Z1201⟩,⟨(R u109 Z1905 109),Z5583,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6451,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z544,Z4119,(R Z7711 u128 128),Z544⟩,⟨Z1380,Z5123,Z1380,Z1380⟩,⟨(R Z2183 u108 108),(R (R Z5731 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2866,Z6664,Z2866,Z2866⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4439 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1498 93),Z5245,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z5960 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z6828 u68 68) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3530,(R Z7030 u128 128),(R u1 Z104 1)⟩,⟨Z1107,Z4914,Z1107,Z1107⟩,⟨Z1757,(R (R Z5483 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2553 113),Z6200,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3826,Z7501,(R u8 Z372 8)⟩,⟨(R u84 Z1238 84),Z5025,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1960,(R (R Z5628 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2774,Z6488,Z2774,Z2774⟩⟩,⟨⟨Z565,Z4198,Z7761,Z565⟩,⟨Z1412,Z5153,Z1412,Z1412⟩,⟨(R Z2236 u108 108),(R (R Z5766 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2927 113),Z6704,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4518,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1531 93),Z5264,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z5998 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),(R Z6853 u68 68),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3582,Z7128,(R u65 Z233 65)⟩,⟨Z1138,Z4936,Z1138,Z1138⟩,⟨(R Z1814 u103 103),Z5521,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6274,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,Z3875,(R Z7587 u128 128),Z488⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨(R u8 Z2046 8),Z5667,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2810 u39 39),Z6536,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z582 16),Z4250,(R Z7814 u128 128),(R u16 Z582 16)⟩,⟨(R u124 Z1449 124),Z5179,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5802,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z2986 124),(R Z6739 u68 68),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4551,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1568 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u44 Z2452 44),Z6030,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3272,(R (R Z6877 u68 68) u128 128),Z3272,Z3272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29846 ok29846)
