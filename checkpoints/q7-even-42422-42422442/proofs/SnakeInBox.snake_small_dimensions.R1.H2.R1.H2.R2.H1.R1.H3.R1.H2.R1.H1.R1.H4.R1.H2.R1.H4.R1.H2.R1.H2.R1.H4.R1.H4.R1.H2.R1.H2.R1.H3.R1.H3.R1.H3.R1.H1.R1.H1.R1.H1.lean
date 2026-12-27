import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s9797 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 1990887) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 99517413499013) (lf 140204444672183) (lf 99517413499013) (lf 99517413499013)) (node (lf 16711622837) (lf 3359035) (lf 16711622837) (lf 16711622837)) (node (lf 6510223433) (lf 139650862661696) (lf 6510223433) (lf 6510223433))) (node (node (lf 918828892453707908) (lf 15906726091) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91276186993368266130636814) (lf 1040507) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4094074925) (lf 3539291) (lf 4094074925) (lf 4094074925)) (lf 12617996332616565440534)) (node (node (lf 14295670933) (lf 8523735087) (lf 14295670933) (lf 14295670933)) (node (lf 12282405043) (lf 8523849825) (lf 12282405043) (lf 12282405043)) (node (lf 4228309023) (lf 139648580960286) (lf 4228309023) (lf 4228309023)) (lf 6510321749)) (node (node (lf 10478164998020038606860) (lf 139104933028053) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 93696104730989123407855638) (lf 3391773) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839069255) (lf 117658213859356) (lf 5839069255) (lf 5839069255)) (lf 8523620447))) (node (node (node (lf 1204359) (lf 16443613413) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 140204310421719) (lf 11745468587) (lf 11745468587)) (node (lf 16711688377) (lf 3408193) (lf 16711688377) (lf 16711688377)) (node (lf 14430150867) (lf 139651667968076) (lf 14430150867) (lf 14430150867))) (node (node (lf 3154370575) (lf 1941613) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715651726) (lf 2056427) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12953559221) (lf 3514795) (lf 12953559221) (lf 12953559221)) (lf 761931)) (node (node (lf 10671546503) (lf 16577896691) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 8523620417) (lf 1482805) (lf 1482805)) (node (lf 12953575599) (lf 1474612) (lf 12953575599) (lf 12953575599)) (lf 6241820701)) (node (node (lf 10551960982613777399822) (lf 136905641074869) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076626847213796245654) (lf 3522845) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772262603) (lf 139648580960286) (lf 15772262603) (lf 15772262603)) (lf 778271))) (node (node (node (lf 13221666949) (lf 15638257831) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 140204310192311) (lf 59926403964941) (lf 59926403964941)) (node (lf 1548443) (lf 3457357) (lf 1548443) (lf 1548443)) (node (lf 12544200348022960848916) (lf 139653010145376) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 95668115988618) (lf 139104127590605) (lf 95668115988618) (lf 95668115988618)) (node (lf 106114751783085) (lf 1139548161054572732) (lf 106114751783085) (lf 106114751783085)) (node (lf 16980091061) (lf 3482023) (lf 16980091061) (lf 16980091061)) (lf 1810643)) (node (node (lf 237595) (lf 2007157) (lf 237595) (lf 237595)) (node (lf 134702322573461) (lf 8120967233) (lf 134702322573461) (lf 134702322573461)) (node (lf 12819226783) (lf 1671244) (lf 12819226783) (lf 12819226783)) (lf 15101305037)) (node (node (lf 1843359) (lf 2023543) (lf 1843359) (lf 1843359)) (node (lf 66524816023607) (lf 3473695) (lf 66524816023607) (lf 66524816023607)) (node (lf 130306155323589) (lf 139649520484396) (lf 130306155323589) (lf 130306155323589)) (lf 17114587351))) (node (node (node (lf 1155085) (lf 16712016103) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 1121531563521933496) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224227824150015983770) (lf 3539285) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1098995421161226388) (lf 8707800029585975410702) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1220629) (lf 1067481769849749676) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1148555360443678942) (lf 3691421747) (lf 3691421747)) (node (lf 4362592311) (lf 3359103) (lf 4362592311) (lf 4362592311)) (lf 1827027)) (node (node (lf 1269907) (lf 136905641320661) (lf 1269907) (lf 1269907)) (node (lf 9002857885867424645268) (lf 3482023) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 11806208975238779568176) (lf 2031736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16980353229)) (node (node (lf 123158188507292) (lf 136905775538391) (lf 123158188507292) (lf 123158188507292)) (node (lf 16711622839) (lf 3506479) (lf 16711622839) (lf 16711622839)) (node (lf 7449747527) (lf 117660629778496) (lf 7449747527) (lf 7449747527)) (lf 123709958095056)))) (node (node (node (node (lf 1138821) (lf 1990891) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 136905775440087) (lf 12282355879) (lf 12282355879)) (node (lf 16711622837) (lf 3391803) (lf 16711622837) (lf 16711622837)) (node (lf 123709085556937) (lf 116561923440716) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1171471) (lf 15906726059) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 2072827) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4094074909) (lf 3318163) (lf 4094074909) (lf 4094074909)) (lf 12618104422856248672278)) (node (node (lf 1237015) (lf 140203773485231) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8523849793) (lf 12148170899) (lf 12148170899)) (node (lf 4228243487) (lf 1409068) (lf 4228243487) (lf 4228243487)) (lf 6510321741)) (node (node (lf 8117414155484147122316) (lf 139104933028021) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7010591510958326464662) (lf 3440925) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912455614661) (lf 139648446742556) (lf 114912455614661) (lf 114912455614661)) (lf 6510338079))) (node (node (node (lf 1204363) (lf 15906676933) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 140204310421687) (lf 15772016811) (lf 15772016811)) (node (lf 94905178124558540946620442) (lf 3506497) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16309199059) (lf 138552827412566) (lf 16309199059) (lf 16309199059))) (node (node (lf 96217938911371) (lf 59930162339885) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 114852565098911132447113276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12953559213) (lf 3539297) (lf 12953559213) (lf 12953559213)) (lf 680011)) (node (node (lf 14429905047) (lf 16443662547) (lf 14429905047) (lf 14429905047)) (node (lf 64325255864341) (lf 8389599329) (lf 64325255864341) (lf 64325255864341)) (node (lf 17114341567) (lf 1490998) (lf 17114341567) (lf 17114341567)) (lf 6241755165)) (node (node (lf 8191210140077751713934) (lf 139104664461525) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9076653869361651826838) (lf 3359007) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 44535388921925) (lf 105564659515436) (lf 44535388921925) (lf 44535388921925)) (lf 8523603999))) (node (node (node (lf 1646729) (lf 16577847527) (lf 1646729) (lf 1646729)) (node (lf 59926672416781) (lf 9372058511608756486326) (lf 59926672416781) (lf 59926672416781)) (node (lf 1564851) (lf 3359055) (lf 1564851) (lf 1564851)) (node (lf 12544308438262509879316) (lf 139654620758136) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 95668115988614) (lf 139104127590573) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953460911) (lf 1139548160517701820) (lf 12953460911) (lf 12953460911)) (node (lf 16980091053) (lf 3449251) (lf 16980091053) (lf 16980091053)) (lf 1810635)) (node (node (lf 253979) (lf 66528305913909) (lf 253979) (lf 253979)) (node (lf 6936804533563976614036) (lf 3260675) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114325167) (lf 1736788) (lf 17114325167) (lf 17114325167)) (lf 16980386013)) (node (node (lf 1581213) (lf 66528440148023) (lf 1581213) (lf 1581213)) (node (lf 66524816023605) (lf 3490079) (lf 66524816023605) (lf 66524816023605)) (node (lf 8117504253868195217548) (lf 105565196386356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114587295))) (node (node (node (lf 42334217805837) (lf 16712016101) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 136905708339384) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362575925) (lf 3424599) (lf 4362575925) (lf 4362575925)) (node (lf 1098999269653250196) (lf 129751902421006) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 46732801187861) (lf 1957999) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 1148555360443678910) (lf 3557187603) (lf 3557187603)) (node (lf 4362592303) (lf 3383707) (lf 4362592303) (lf 4362592303)) (lf 1827019)) (node (node (lf 1269899) (lf 136905641320629) (lf 1269899) (lf 1269899)) (node (lf 31339772796967) (lf 3547567) (lf 31339772796967) (lf 31339772796967)) (node (lf 869299194305118384) (lf 2064508) (lf 869299194305118384) (lf 869299194305118384)) (lf 16980353181)) (node (node (lf 29140078338053) (lf 136905775538359) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953526453) (lf 3424565) (lf 12953526453) (lf 12953526453)) (node (lf 12322920488879407054862) (lf 123158187999296) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1594336947366314084)))) (node (node (node (node (lf 1204357) (lf 133056612319460) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 136905775440055) (lf 15637733541) (lf 15637733541)) (node (lf 1581241) (lf 3506491) (lf 1581241) (lf 1581241)) (node (lf 15034097864) (lf 117661435084876) (lf 15034097864) (lf 15034097864))) (node (node (lf 25840603750411) (lf 16040943819) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221927) (lf 2089211) (lf 131403519221927) (lf 131403519221927)) (node (lf 4094009373) (lf 3375457) (lf 4094009373) (lf 4094009373)) (lf 1108007568553951430)) (node (node (lf 47832447049751) (lf 140203773452463) (lf 47832447049751) (lf 47832447049751)) (node (lf 16308936883) (lf 8523817057) (lf 16308936883) (lf 16308936883)) (node (lf 8523341855) (lf 138550008840236) (lf 8523341855) (lf 8523341855)) (lf 6510321693)) (node (node (lf 1302559) (lf 136905641205973) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 3473693) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1044949476249731208) (lf 105563719991326) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 778327))) (node (node (node (lf 80273610948740) (lf 15369543845) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941055131685) (lf 140204310323415) (lf 26941055131685) (lf 26941055131685)) (node (lf 1564861) (lf 3522881) (lf 1564861) (lf 1564861)) (node (lf 16309215443) (lf 139652339056726) (lf 16309215443) (lf 16309215443))) (node (node (lf 96217938911367) (lf 139104127639757) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 1139548161054703836) (lf 1450033) (lf 1450033)) (node (lf 16980123837) (lf 3309923) (lf 16980123837) (lf 16980123837)) (lf 104576584825608356753915930)) (node (node (lf 1237141) (lf 16443662515) (lf 1237141) (lf 1237141)) (node (lf 93089501971846011145191444) (lf 8389599297) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12819292335) (lf 1572928) (lf 12819292335) (lf 12819292335)) (lf 8389369885)) (node (node (lf 1302685) (lf 139104664461493) (lf 1302685) (lf 1302685)) (node (lf 35737953558581) (lf 3408159) (lf 35737953558581) (lf 35737953558581)) (node (lf 59928551710733) (lf 117659287601196) (lf 59928551710733) (lf 59928551710733)) (lf 15101321431))) (node (node (node (lf 1006739467) (lf 16040911047) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 136905708437736) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1564827) (lf 3457359) (lf 1564827) (lf 1564827)) (node (lf 1098999269653364932) (lf 139654889193596) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 12013707411) (lf 139104127393965) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 9335178535360133824700) (lf 12953460909) (lf 12953460909)) (node (lf 16980091037) (lf 3391869) (lf 16980091037) (lf 16980091037)) (lf 2056413)) (node (node (lf 1286299) (lf 68727329169461) (lf 1286299) (lf 1286299)) (node (lf 9002857885867424759972) (lf 3293443) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17114325151) (lf 1753174) (lf 17114325151) (lf 17114325151)) (lf 14832804045)) (node (node (lf 1843357) (lf 69826975031351) (lf 1843357) (lf 1843357)) (node (lf 136901614297269) (lf 3522847) (lf 136901614297269) (lf 136901614297269)) (node (lf 5436432455) (lf 139650057355316) (lf 5436432455) (lf 5436432455)) (lf 1843297))) (node (node (node (lf 918828891447050372) (lf 16712016073) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 136905574121656) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362575917) (lf 3359067) (lf 4362575917) (lf 4362575917)) (lf 1761367)) (node (node (lf 10182981059645083369476) (lf 69826438324271) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7717953587) (lf 1148555360443547838) (lf 7717953587) (lf 7717953587)) (node (lf 4362592287) (lf 1277980) (lf 4362592287) (lf 4362592287)) (lf 9224371956932425629850)) (node (node (lf 1286173) (lf 139104664576213) (lf 1286173) (lf 1286173)) (node (lf 93694038668630720082395158) (lf 3277077) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117111747322053) (lf 2080894) (lf 117111747322053) (lf 117111747322053)) (lf 6510338135)) (node (node (lf 12148121765) (lf 140204444672231) (lf 12148121765) (lf 12148121765)) (node (lf 12953526453) (lf 3359031) (lf 12953526453) (lf 12953526453)) (node (lf 1712209) (lf 136352327729216) (lf 1712209) (lf 1712209)) (lf 1892581)))) (node (node (node (node (lf 1138823) (lf 15906709733) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 136905775308983) (lf 3154485291) (lf 3154485291)) (node (lf 16711688377) (lf 3375425) (lf 16711688377) (lf 16711688377)) (node (lf 5839167571) (lf 138552156323916) (lf 5839167571) (lf 5839167571))) (node (node (lf 25840603750407) (lf 9224444023324234301610) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010555477762724118670) (lf 2056435) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8389107741) (lf 3408225) (lf 8389107741) (lf 8389107741)) (lf 999917328870719638)) (node (node (lf 10671546515) (lf 131407344877742) (lf 10671546515) (lf 10671546515)) (node (lf 1089971177462849682) (lf 8523817025) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12953575607) (lf 1425454) (lf 12953575607) (lf 12953575607)) (lf 8389369941)) (node (node (lf 10551960982613777399830) (lf 136905641205941) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653869361651925142) (lf 3490077) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 630859) (lf 138549069316126) (lf 630859) (lf 630859)) (lf 6376054815))) (node (node (node (lf 1409392645) (lf 16040927463) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 140204310323383) (lf 24741897609229) (lf 24741897609229)) (node (lf 1548467) (lf 3547567) (lf 1548467) (lf 1548467)) (node (lf 1089988771796639890) (lf 136354475212896) (lf 1089988771796639890) (lf 1089988771796639890))) (node (node (lf 95667109314694) (lf 139104127639725) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416622125) (lf 1139548161054703804) (lf 35737416622125) (lf 35737416622125)) (node (lf 12685058221) (lf 3285391) (lf 12685058221) (lf 12685058221)) (lf 1827037)) (node (node (lf 1515669) (lf 9224480056519836713138) (lf 1515669) (lf 1515669)) (node (lf 93091568025198314593337364) (lf 8389402689) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17114325175) (lf 1638472) (lf 17114325175) (lf 17114325175)) (lf 15101305045)) (node (node (lf 1581215) (lf 139104664330421) (lf 1581215) (lf 1581215)) (node (lf 66524279136309) (lf 3440927) (lf 66524279136309) (lf 66524279136309)) (node (lf 100344827939109294114947084) (lf 138550008840236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114603743))) (node (node (node (lf 7453250302387237781643) (lf 16040911015) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 136905708437688) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1466539) (lf 3424597) (lf 1466539) (lf 1466539)) (node (lf 1098999269653364884) (lf 101164465455116) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 14161207443) (lf 1135037413930598572) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 115457101795695841518534718) (lf 1466419) (lf 1466419)) (node (lf 1564735) (lf 3416479) (lf 1564735) (lf 1564735)) (lf 1810587)) (node (node (lf 1302683) (lf 139104933028083) (lf 1302683) (lf 1302683)) (node (lf 9002839869819446395028) (lf 3449251) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9371810785588483047582) (lf 1835104) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16980353237)) (node (node (lf 1843393) (lf 140204444672243) (lf 1843393) (lf 1843393)) (node (lf 16711622839) (lf 3457325) (lf 16711622839) (lf 16711622839)) (node (lf 7449747531) (lf 112163071557696) (lf 7449747531) (lf 7449747531)) (lf 1585320401457348688))) (node (node (node (lf 918828892453707914) (lf 16040960235) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026184060943) (lf 1024123) (lf 61026184060943) (lf 61026184060943)) (node (lf 8389140541) (lf 3391835) (lf 8389140541) (lf 8389140541)) (lf 12618104422856248672326)) (node (node (lf 12147925125) (lf 69826438291503) (lf 12147925125) (lf 12147925125)) (node (lf 3691405331) (lf 1148555359906676926) (lf 3691405331) (lf 3691405331)) (node (lf 4228309039) (lf 1294366) (lf 4228309039) (lf 4228309039)) (lf 1810525)) (node (node (lf 10478164998020038606868) (lf 139104933028069) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 93696104730989123407855654) (lf 3375389) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1026932878649892996) (lf 105563585773596) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 794719)) (node (node (lf 15369412773) (lf 140204444672215) (lf 15369412773) (lf 15369412773)) (node (lf 136902151184565) (lf 3424567) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510223437) (lf 138551351017536) (lf 6510223437) (lf 6510223437)) (lf 1925351)))))
set_option maxRecDepth 524288 in
private def p9797 : Prog := (q (q (ReplayFast.packedGroup 6 0x7fc11c432d8262074c196433785920dd218ac31503ed0be60e783a081d300c4074806685d7071419e416982a608da07ac22d02d1039607a80e480ff0b2403f42af82660aba113c08b044d028617c80a080830494030401d82060102005c1e103c60d02002c00b000a007209cc2eb00cd037e09c80de8663082407480e084f7075c13d408d80a200ec0468208863f075c1d682b0819b00ec06682088057094c01540478202011a0c7c135031d0abe119825f055d0c6605c80cf8282033a10cc0b90055037609682e48137026c06e40f784320a6a071c0f701c50c3609983bc860b03b419842f182660462015c12300560822132c14b05e108760918209061a09920aec21d02b90bee1708208826f04cc09b42e583ae0c12015c03b005505260ec82e4820b098414b40b3829202cc08242f1820e056a172c23104be0ab2159c1d905660ac41168231063d09ee13082ac811b0b7c171830105f60232132c03b066d0966132825904f1082609181c90076017a070c1410411033617182fb0199033e02281e701c20c64033402b861a033a004c00b001200aa13cc24304f5099e0a483a2828b07ac0a28066807b051401e40a5814a0bda12dc13902b1093e09482f0849304c4196418f83b606ac0c7821f003d042e0ec82b3045a063a04bc2f3021500be0178096836b06d41bd4095805e02520dac07f07210646139800f830e079c007418f849a092400f418d829202c40ad4127825e09b411982ae8063049c018414d831a09e412d824e81cb030414080e48187063c15440818502093203fc2c7071d0106134804101ad016614081b50561012613181b8808f099c03f80d680670124023402d80b2030c019400d805a003201fc081007e035a06dc191005f0534172402b805e036a006c02b0019093e062824e8763031412d832e81470b9c0a180a2846b0a3c11a431d863a0462198c39f02b10c3e12683bf003d09ee1228204846b0a2c1024227848605a2104c04503ce019a0f4c041033106a613d8285040905ae0d4816a82df04940b741a3824a068a0e5c131044d034609381e8806b034401a41b983b60cc20d1c1cb0411038e04180e2802b07bc0a782bc801f068c0334001802a003c0004197835e06e41348196844f098c15741e9839a01820b2c27f052d04de11a82b280d307a415e82b9026e08ec16c806882c709f41d840db82aa0c3a050c139015e021c0ac810b01b6028201ac035044d05760ae816482bf058c0af4247842a091a1dfc213048d00f60f580688003000401e43bd84ae0ac21ddc347069a085e057834282e3087c10b415f841605c40af430584c20ac2010c1d702620082104c01b00c105be0bf81c300360184182816e832b082c104819485530aa41dac225037905be0e1816e866304d415841ab83b60cc20c8c11d015e0ed20b5c1ab02d606421dcc153076f09fc0f882bc876b021c04b43b3810603621d7c1ef0677054c1d3433784aa033a199c1f10751023604680cc8147028c17982f8866304d418d416f82ce05ba196c26305610ca60e9813303de053c18d82bd074e08bc12443238266074c15841978082065a18cc2ff05dd0926109824885d30ba418c41a78312069a0bdc16702f50b6616c817a864306240ca4305860a0b92126c15503e60af2100c1ef057906c610081b0844f0934063416982d2089a18fc25704090c76045820486230d2c0228354861f07cc03542dd83de07e2000c2dd00010086151802080bf014402f406980a601a2155c29f05550186028806080cf014c03342b785420ada17ac30f05e90ba618782e8854f0c8c153430586620c4217dc33305f50b5619b82d485a70cdc169430386760c0a17ec33b05f907ee19681fa835b0c840d64303863a06b216ac31f0359042e182810a85a70c0c085400185a60002153c2d50001062e153818a85670a8c15942e783d20eba127c2a7049d0ae615282b8857b0a9415e406380aa018a113c2a9044d0ac615182b0855f0a8c15742ad85460ab2035c05700d50ad615182b48523053c148401f854a007a0d2c1890349011e023800c83ab0b9c0858329060900de0ea81bd006e063a180c33b0602042a18bc207062d06c6101824683370a1c06c4199833206c40cd43b184ee081218bc21f047103ae10f824681d30b8417640d981d2044c07540d781b2043c06b41b5836a06bc0a782bc85ef0a0402d414d86620bda071c14d01c50bfe19982fe8317062c12742bf8182046210bc2170409092e199831683ab0a9c12581bc804309bc158401f83e6055415f4003803e000c010417383aa05740b94291854a07c414882bc875f014c0a1802900d10eb6135825d04090eae10f824887530a940a582be8347068c16b82ee85670764159424985460ac4159824904120812197c2a504ee0af40dc824e80b7053c11b401780b6005a178c14902b50bae19782ea85b30b6417843a7854a0afa1d2c12b016a0412197c33b06490416082815a86270cec18942dd865e0b7218dc2a305650c56170832685b30b6418a42d785ae0c6a1d1c0b302b50c3617d833305c50aee083821d053508de15282ba822f087c11b40ab822e02aa170c33705c100ce044812f023100c602881cd00bd001e018800700650b6e16d830c874306240cb4335866e0cd21cfc307073b0cec17542f386520bca19cc33b0671) (q (ReplayFast.packedGroup 6 0x8e41018223028e0a4a052c0a501c9021617682ef01ea0b5c04240bf82fa057405440bb82fa05cc054404185c20bac19e80d100820d1205bc12901f501861aa804b809602ec1a380bf0256018405b816880c30184039833d03c2072c060c22902de0d0a030c061066502fe036833e8177012c1a880bf017605a205fc1f1034e02de13981aa80970d1c03682ff0096093c1bc82cf071609940e58049070a08a41b080db00aa0db2025c0d5017e012c16081db0572018611d82be8097035405f814302060534151813104c609240e58233009605940dc829d036e06fc114834102ae0b441038205010e088c08c80b700c20b240e0838880c3014c1bb838106be006c150812503aa018205fc103056a02fc06040d58186099415c823b01820354167812b042e028c1b7409385ce0bb4170809301450356061826501820ae411d812b0776028c1b540c186ca0b3c1b340bf84c60592042c1750745012e131813102060304143804b01aa021414c409f83e6015c04f4001817e0002061c2c103b201ea05ec18706a501b6037806d069902ee0ec824903c1027e0ec81050292007c12681630362030a03dc249058101b617882cb00da0d2403d82c480db0d1c165806d069102560bf81a280db01b419e813106860b1408581cb04820d4203dc155025d00960f582a10286021c09081a305be0e7419c8301028a00f405b80bd0176010c0738271056e08fc11e809f004900be07581fd022d00960438121005e025401e822b00f6009c01281d080b7083c077822d0462097413c805a841f089c077818b04d6091402d410582920b94130827b021e0434197822d02c6081411b820f0529022e07c8149020900d60a98149006a0acc087825704f2022c102425784ae0cba01ac1ff048a00d208ec11d05cd031e13180f9018d096617b828101f2096414b40558396098c081822f00aa0a5a16cc15305b206bc19d82bd048601520cac18903290b5613c833a8327061c0c9428d81720a3204ac01b012a068a057c0af061509d613f839083b7076c1bb411d873e047409d82d484cf09d4007412f825e098c0e582af045e0efa0ebc2c5069906560eb8195046903ee07d826685a30dc4164836a858b0b241ae42b586ca0b241b4407f83ea0ad403f82d1072500be0d1801b005d05fe0bf8314857f078c17441df867a068c1a1417b82fe05ea0a3c147057d070e095835480a3049402840a1823a02820e0c0db06c5059e0e181c1070504ae0b3812b0166077a0f0c35d058a0d620efc16700de0e940a581df026e05a20efc33f068e0d740f0835082f7077c0bd4107828204e207bc10701ed059e0b382ff869a0bc6168835882cf0b741a6813705920d441ae81f1071e0ee413f833f068e0a9c034c167005201a216ec34d05970b3c1ad42c185820b24167839484670534131823305060e82160c38105820dfa15ac381058a0df2119c2330395097e04482f0826704cc12f82b4843b03b410e42a782fe0d420edc2cf070d01ae0a8806a83570d6c165835882d30d74160835a826b052c1d2400583b60012082c27b020a08b40d440c783520a5a031c13305c901561578162806b058c0b4400585b2054c09a80550546012415381b90356095c12f834104f20c7417b8035018e001403142a7826a06e40a482b304ae0a9a16cc2af077a0c34153c27904fa05a213bc27704f108ce11983aa849f0de4164838c83f7048c03040b1816203f412741d1854e07ea0c1c1d103060b72120c22901b5026e17682ef05a60bfc04d41e183c205fc0b382e70052090416c411183e2043408883a705520c1211ac1f10312075c15182ad063609ac0868111060a0ed41d3418b83ae0eb415640ef83ae0ac4156810f046208b411a805b031609e2015c0b901de00aa15ac23305690e86081829685f3075c17c419f84e2067a067c271019d0c8608a811107810c660a983c084a7074c0fc419384a6064a0a7c14f07810afe09482be80d7003403541a7829604b40ec81a68157044c055430b8482028a047c11b011d036e00d80db03450bc60a882f0861304b4159419182820642025c0f90095071e0eb81c6831b04ac0c6408d824a0232050c30b01410c160f8815f05790be6096814b034f069c1d442f185460bc2047c13d060a0382028c051060e0c2418082e1011e010216ac0af02b10646022819080c7076c031428d84ea033a10ec0b9043908660c381928337010c0a2404b8096066a0e3c26107410606076831880b708d402d417181da0862054c181069d029e0548171014d03d614f81c705a9022e04580f4851309f41228168834f084c15e415f851a0a24102401183a607b40fc827b04c20be419081a70022057a1e1c13105610f060f781d3057a084c1d34193839200ec0c943bf856206bc0b182bc877b04cc18682af06360eae11782048427084c1d5831a80630a0400a40018062000406843a3830e07740d0413983c604e40fb42b983e209fc15c439183de0ae2181c14f074d056e0a5815a82d705ac1814093824a024c030415b825a056a1bdc12906f50e3e0aa83b686f703fc0ad42e985ce059c014817f05b1064e10482e903250dd605780a3810e00a4051427382960eda031c13500c509960ec8248820302e40778273019d035e080807d01ad07a613481e881cb053c07240b5825602d4132434183fa) (ReplayFast.packedGroup 6 0xb7c1ce8145007a010c01180070686002c1a383b301060074071400b80060d74057834c800f03e41de813303fe0a140058006801b000c1ae82c30699000e1a68001000a07bc0018355001a0d6401883b904ea09fc03a83b706960cf408a80ed001e004c1ad802106a6073c0c481a50552091a009c005076e04341dc834703de074c129831b026605f4009400d80060d541a68001000a002419e82cd06b60a4400c802a800700140f7834d0002002419e800d06b20b34079810103260d6c1a5835306520054181828f05160d0c007805b048609e41a8800303160eb4105801b0332013c1cb400f86860d3408e8346801b002419e800503de0004018834b03020cc41388353057a005c086834705ca011414f835a80030004014834c800300041ae802f069100060008359000a01dc1a6800f000a0d2403b834d001a07bc000835903a604c418c831b04de09b40a7834706a60d2c0c880f106aa07e40be8013023a0d0a009c00503de04dc117835102be01a2007c2cd06b50036002800d00ee0d32006c005069200341ad8001059a0d62006c1d3078500060028349005201d4196835b067a040c029834d023e0734161835d00620d2c01682ed05de0b5c17080d100660d5418881e7001a0a5c138805f00720bcc09e829f008e004c1a380d70686021c050800f05a6009c000400d866a0014196835b04a209a41558353030e03d40b68351030600341a74033800a0cb41ad8075067a0734014834d023e040c161835d00620d2c01682ed05c2017c01c83b904ea0edc1a3823b02260434069807d06ea0d0a017c00505860b1c1ad832d06b100b6014834d01c20d54166835907720b9c1a3402980ee0012010c21d069500760878213015500660c481d3054607b41908235032a06f4110811102be0c7c1c882150349004e009801782a60802009c277075d00360f2818702c20682004c075000b0d5c0fa80050026002416080e5001a012419b8372801b002416280050032004c00482b500da054416082a303ea03941b9807b04c6072c0d781b30206007415780c9011200b401f80c500d6003405380330132005a00ec01300120d7c002807f06ee0b040fa80e506e6072c114816f05a1006600e8065002607d416e807900310026010801d00260b7400c804904c6015408181650011008600e80130032099416e401d85fe004e00e8019005e00840098049067a02c413281cb01820d42010c019002600bc01481cb00420014030804b068e050c01a8127045e031c1ae835306960c44133403581fe0352017c1e1005301bc19f8013005204dc1538019005203f40c6834700e60bac0f181f7064a0e741734029803202dc00c801300e60bac0f180fd02b602b40a5802100c20d1c17382ef073a0d0c1a982d7064a061c05180c303ed004e0b48013003b01bc19f4013826a06ac0a5801900e609cc1aa837b03c6014c1758013003a0294014835b06a60d2c1888187010a0382014c34b0622041a009c1ab0296006403982eb06f602b4139835503c6014c1a3835b068600a414f82a701520b9c051817700260bd40d680bf017900a61a38143035601cc175827300ca07d419e805d062204e200cc0050691002e10880d8800b002c00281d6801701cc002802903c201bc19f833d01ba0d4c10482e1064e0b8c12582df00760bac029800b005e00d41a8834303860064150835c806b00d419e402f800a01bc005802f006b00a409681d90562094400281e1061203741a9821906aa0a0c07b4029800a05a200fc0ed013500660c3816b03ed001e07c81a9053500160148019000e0ee416c8005006a00261aa81dd068600bc19e40078082046c0148019000e02041a580b901da0e3c1aa81dd01020d2c0c782eb003e08ec1268271068e00241a882a70139001e19f81e300820d1c014800700320b9c1ce8325006e018c09b8167054e07da01bc34705ce0e74183813b02360eec1a18159014603b411d82f70695002600f830f044a093413e80eb01b60e3c0f98057054a076404f82ad006e0022020c007069900a616e800780de006405a8073000e0064144834304e60d540ee833d00520c24017c09506a100a619e82eb000e0d0c090833f003209cc1aa81dd06b60a7c047835300520d2c18880b90282038404b80e905da0cd4020810901220aac12880cb019e0a5a014c2590031001e039833f003209cc1aa833d000e04b406e8353066208641a5825100b1001e1a3833f003209cc1aa82eb067a0d0c043814302420d6c14f809706960bdc003823b005e00a4049839a812f014c04b405d868e0d0c19f82f70502001c11d802f0052024c1cc82bb0309006617f806f02960e9400c80730679006619f8019035500ae1a9802b0695006609680b3068e071402e81e305ce0bb41ce82e1064a08240fd801903be0d4c1a882f9037602ec0fb409b8236096a00ec15303d200741d88197041a0b5204ac1c50129023e12a8218808b038402280530236023c07680b9013502760fb813b064a0cac18982fd05b605ec06f809d02b1030e11d8179033e08da03fc373018601fa03dc07b00fd033609180cc81cb01fc0da404b833a012a064c05704bd01860648060813704fc04d40978172025c07040db803e0c3c10f827a80f3012403c40d5849206dc0d782650396098c1518297053a086c18b83a90682))) (q (ReplayFast.packedGroup 2 0x234028801e801700341ad800100060d74003834b069a03b4146835500120cf40f5813d0086013403381c705da0bec1a94007801a0d6c004833d00060d74000805301f2001c1a982e500c6022c087810d06860d440ef802505be0d1c1ce819b01c5001e07c8005001a0d6c0e98009067a000c1ae80010412) (q (ReplayFast.packedGroup 1 0xb1c1ac4001801a0d6c004833d00060d74150834d027a00040028007069603b41468355001600441a9817104a2003c1918342801f03b405c80cd0392) (ReplayFast.packedGroup 0 0x833f00e20012000c00500ee0d34001835d0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9797 : (runProg 5 (evenMask 217) (s9797,get4 s9797 0) p9797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  intro h8 h20 h44 h56 h64 h72 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u84 := (R (R (R (R (R Z4795 u8 8) u20 20) u56 56) u72 72) u120 120)
  have u39 := (R (R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103) u120 120)
  have good : Claims4 f s9797 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u113 Z2512 113),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z926,Z3032,Z926,Z926⟩,⟨(R u84 Z1454 84),Z3589,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u39 Z2035 39),(R (R Z5749 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩⟩,⟨⟨(R Z299 u72 72),(R u113 Z2713 113),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1169,(R u45 (R u29 Z3121 29) 45),Z1169,Z1169⟩,⟨(R u29 Z1505 29),Z3741,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2211 u44 44)⟩,⟨⟨(R u76 Z501 76),(R u39 Z2807 39),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1281 93),(R u64 Z3267 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u29 Z1565 29),(R (R Z4783 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 Z2330 45)⟩,⟨⟨(R Z695 u16 16),Z2984,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1383,Z3452,Z1383,Z1383⟩,⟨(R u39 Z1770 39),(R (R Z5179 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u45 Z2385 45)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u113 Z2553 113),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z3037,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u76 Z1458 76),Z3615,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2110 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨(R u39 Z320 39),Z2734,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1198,(R u109 (R u93 Z3151 93) 109),Z1198,Z1198⟩,⟨(R u93 Z1527 93),Z3763,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2299 45)⟩,⟨⟨(R u76 Z543 76),(R u113 Z2921 113),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1307,(R u64 Z3274 64),Z1307,Z1307⟩,⟨(R u93 Z1581 93),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2336 45)⟩,⟨⟨(R Z748 u16 16),Z2988,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1410,Z3458,Z1410,Z1410⟩,⟨(R u109 Z1905 109),(R (R Z5309 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2605 113),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z3044,Z1105,Z1105⟩,⟨(R u93 Z1487 93),Z3675,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2158 u44 44),(R (R Z5865 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z2777,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1229,(R Z3207 u128 128),Z1229,Z1229⟩,⟨(R u93 Z1533 93),Z3830,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2314 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z2946,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1343,(R u64 Z3283 64),Z1343,Z1343⟩,⟨(R u93 Z1593 93),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u109 Z2357 109)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z2999,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1420,Z3464,Z1420,Z1420⟩,⟨Z1962,(R (R Z5505 u56 56) u120 120),Z1962,Z1962⟩,(R u109 Z2420 109)⟩⟩,⟨⟨⟨Z247,(R u84 Z2663 84),Z247,Z247⟩,⟨Z1137,(R Z3102 u108 108),Z1137,Z1137⟩,⟨(R u93 Z1499 93),Z3715,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2186 u108 108),Z7147,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z459,(R Z2783 u120 120),Z459,Z459⟩,⟨(R u29 Z1255 29),(R Z3258 u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u29 Z1554 29),Z3880,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2318 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z2975,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1359,Z3335,Z1359,Z1359⟩,⟨(R Z1627 u16 16),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u109 Z2363 109)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3028,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u76 Z1449 76),Z3542,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u39 Z1983 39),(R (R Z5739 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z2482 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2515 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z3033,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u76 Z1455 76),Z3591,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2067,(R (R Z5798 u56 56) u120 120),Z2067,Z2067⟩⟩,⟨⟨Z300,(R u113 Z2714 113),Z300,Z300⟩,⟨Z1172,(R u109 (R u93 Z3141 93) 109),Z1172,Z1172⟩,⟨(R u29 Z1506 29),Z3756,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2212 u44 44)⟩,⟨⟨Z512,Z2828,Z512,Z512⟩,⟨(R u93 Z1286 93),(R u64 Z3268 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u29 Z1567 29),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2331 45)⟩,⟨⟨Z722,Z2985,Z722,Z722⟩,⟨Z1407,Z3454,Z1407,Z1407⟩,⟨Z1845,(R (R Z5189 u56 56) u120 120),Z1845,Z1845⟩,(R u45 Z2386 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2554 113),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z3038,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u29 Z1483 29),Z3618,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2115 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z340,Z2753,Z340,Z340⟩,⟨Z1200,Z3183,Z1200,Z1200⟩,⟨(R u93 Z1528 93),Z3764,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2306 45)⟩,⟨⟨(R u76 Z548 76),(R u113 Z2927 113),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1323,(R u64 Z3276 64),Z1323,Z1323⟩,⟨(R u93 Z1583 93),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u45 Z2338 45)⟩,⟨⟨Z776,Z2989,Z776,Z776⟩,⟨Z1411,Z3460,Z1411,Z1411⟩,⟨Z1925,(R (R Z5460 u56 56) u120 120),Z1925,Z1925⟩,(R u45 Z2398 45)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R u113 Z2612 113),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1111,Z3051,Z1111,Z1111⟩,⟨(R u93 Z1489 93),Z3680,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2159 u44 44),(R (R Z5870 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z2778,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1232 84),(R Z3208 u128 128),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u93 Z1535 93),Z3861,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2315 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z2962,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1354,Z3323,Z1354,Z1354⟩,⟨(R u93 Z1594 93),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 Z2358 109)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z3009,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1426,Z3465,Z1426,Z1426⟩,⟨Z1972,(R (R Z5604 u56 56) u120 120),Z1972,Z1972⟩,(R u109 Z2424 109)⟩⟩,⟨⟨⟨Z267,(R u84 Z2669 84),Z267,Z267⟩,⟨Z1149,(R (R Z3103 u108 108) u128 128),Z1149,Z1149⟩,⟨(R u29 Z1501 29),Z3719,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2188 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z478,Z2787,Z478,Z478⟩,⟨(R u29 Z1260 29),(R Z3259 u128 128),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u29 Z1555 29),Z3881,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2319 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z2976,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1362,Z3339,Z1362,Z1362⟩,⟨(R Z1654 u128 128),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u109 Z2365 109)⟩,⟨⟨Z900,Z3029,Z900,Z900⟩,⟨(R u84 Z1450 84),Z3566,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u39 Z2001 39),(R (R Z5743 u56 56) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),Z3034,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z3595,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5803 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩⟩,⟨⟨Z314,(R u113 Z2719 113),Z314,Z314⟩,⟨Z1181,(R u109 (R u93 Z3147 93) 109),Z1181,Z1181⟩,⟨(R u29 Z1508 29),Z3758,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2236 u108 108)⟩,⟨⟨Z531,Z2831,Z531,Z531⟩,⟨(R u93 Z1287 93),(R u64 Z3270 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u29 Z1569 29),(R (R Z4811 u8 8) u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u45 Z2333 45)⟩,⟨⟨Z724,Z2986,Z724,Z724⟩,⟨Z1408,Z3455,Z1408,Z1408⟩,⟨(R Z1870 u108 108),(R (R Z5264 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u113 Z2558 113),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1096,Z3042,Z1096,Z1096⟩,⟨(R u93 Z1484 93),Z3619,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2121 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z343,Z2768,Z343,Z343⟩,⟨Z1201,(R Z3205 u128 128),Z1201,Z1201⟩,⟨(R u93 Z1530 93),Z3773,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u45 Z2312 45)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R u113 Z2928 113),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1328,(R u64 Z3277 64),Z1328,Z1328⟩,⟨(R u93 Z1590 93),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2339 45)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z2990,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1414,Z3462,Z1414,Z1414⟩,⟨Z1934,(R (R Z5495 u56 56) u120 120),Z1934,Z1934⟩,(R u109 Z2409 109)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u113 Z2613 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,(R (R Z3099 u108 108) u128 128),Z1116,Z1116⟩,⟨(R u93 Z1491 93),Z3684,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2183 u108 108),(R (R Z5871 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z2780,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1238 84),Z3209,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u93 Z1536 93),Z3874,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2316 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z2965,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1355,Z3325,Z1355,Z1355⟩,⟨(R u93 Z1595 93),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u109 Z2360 109)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z3018,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1443,Z3467,Z1443,Z1443⟩,⟨(R u39 Z1978 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2435⟩⟩,⟨⟨⟨(R Z296 u72 72),(R u84 Z2674 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1154,(R (R Z3104 u108 108) u128 128),Z1154,Z1154⟩,⟨(R u29 Z1502 29),Z3733,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2189⟩,⟨⟨(R Z483 u12 12),Z2802,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1261 29),(R Z3260 u128 128),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2328 109)⟩,⟨⟨Z671,Z2978,Z671,Z671⟩,⟨Z1381,Z3417,Z1381,Z1381⟩,⟨Z1749,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),Z1749,Z1749⟩,(R u45 Z2383 45)⟩,⟨⟨(R u84 Z920 84),Z3030,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u76 Z1451 76),Z3572,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2030,(R (R Z5747 u56 56) u120 120),Z2030,Z2030⟩,(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2549 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z3035,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u84 Z1457 84),Z3614,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2084 45),(R (R Z5812 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z317,Z2731,Z317,Z317⟩,⟨Z1195,(R u109 (R u93 Z3150 93) 109),Z1195,Z1195⟩,⟨(R u29 Z1510 29),Z3759,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z2237 u108 108)⟩,⟨⟨(R u76 Z539 76),(R (R Z2836 u103 103) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1304 u81 81),(R u64 Z3271 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2335 45)⟩,⟨⟨(R Z747 u16 16),Z2987,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1409,Z3456,Z1409,Z1409⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5308 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u45 Z2395 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2602 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,Z3043,Z1101,Z1101⟩,⟨(R u93 Z1485 93),Z3620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2133 u97 97),(R (R Z5863 u56 56) u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z2769,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1203,(R Z3206 u128 128),Z1203,Z1203⟩,⟨(R u93 Z1531 93),Z3823,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2313 109)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z2942,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1330,(R u64 Z3280 64),Z1330,Z1330⟩,⟨(R u93 Z1592 93),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u109 Z2356 109)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z2991,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1417,Z3463,Z1417,Z1417⟩,⟨Z1948,(R (R Z5504 u56 56) u120 120),Z1948,Z1948⟩,(R u109 Z2411 109)⟩⟩,⟨⟨⟨Z244,(R u113 Z2614 113),Z244,Z244⟩,⟨Z1119,(R (R Z3101 u108 108) u128 128),Z1119,Z1119⟩,⟨(R u93 Z1493 93),Z3710,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2185 u108 108),(R (R Z6985 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2782 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z3237,Z1254,Z1254⟩,⟨Z1553,Z3875,Z1553,Z1553⟩,(R u109 Z2317 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z2973,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1357,Z3333,Z1357,Z1357⟩,⟨Z1604,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),Z1604,Z1604⟩,(R u109 Z2361 109)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z3026,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u84 Z1448 84),Z3531,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u39 Z1980 39),(R (R Z5721 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R u113 Z2708 113),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1158,(R u45 (R u29 Z3115 29) 45),Z1158,Z1158⟩,⟨(R u29 Z1504 29),Z3735,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2210 u44 44)⟩,⟨⟨(R u76 Z499 76),Z2805,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1266 29),(R Z3261 u128 128),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2329⟩,⟨⟨(R Z694 u16 16),Z2983,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1382,Z3451,Z1382,Z1382⟩,⟨(R Z1761 u97 97),(R (R Z5144 u56 56) u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u45 (R u39 Z2384 39) 45)⟩,⟨⟨(R u84 Z924 84),Z3031,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1452,Z3575,Z1452,Z1452⟩,⟨(R u39 Z2032 39),(R (R Z5748 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u113 Z2511 113)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9797 ok9797)
